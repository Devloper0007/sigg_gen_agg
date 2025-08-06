use anyhow::{anyhow, Result};
use hex::{decode as hex_decode, encode as hex_encode, FromHex};
use num_bigint::{BigInt, BigUint, RandBigInt, ToBigInt};
use num_traits::{Zero, One};
use rand::thread_rng;
use secp256k1::{
    Secp256k1, SecretKey, PublicKey, Message,
    ecdsa::{RecoverableSignature, RecoveryId},
};
use tiny_keccak::{Hasher, Keccak};

/// Secp256k1 group order (big-endian)
const CURVE_ORDER: [u8; 32] = [
    0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,
    0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFE,
    0xBA,0xAE,0xDC,0xE6,0xAF,0x48,0xA0,0x3B,
    0xBF,0xD2,0x5E,0x8C,0xD0,0x36,0x41,0x41,
];

/// Compute Ethereum "personal_sign" hash
fn eth_personal_hash(message: &[u8]) -> [u8; 32] {
    let prefix = format!("\x19Ethereum Signed Message:\n{}", message.len());
    let mut hasher = Keccak::v256();
    hasher.update(prefix.as_bytes());
    hasher.update(message);
    let mut out = [0u8; 32];
    hasher.finalize(&mut out);
    out
}

/// Generate partial recoverable-ECDSA signatures via Shamir DKG
fn generate_partial_signatures(
    secret_hex: &str,
    message_hex: &str,
    threshold: usize,
    shares: usize,
) -> Result<Vec<(u32, Vec<u8>)>> {
    if shares <= threshold {
        return Err(anyhow!("shares ({}) must exceed threshold ({})", shares, threshold));
    }
    let sk = hex_decode(secret_hex)?;
    let msg = hex_decode(message_hex)?;
    if sk.len() != 32 || msg.len() != 32 {
        return Err(anyhow!("secret and message must be 32-byte hex"));
    }

    let n = BigUint::from_bytes_be(&CURVE_ORDER);
    let mut rng = thread_rng();
    // Polynomial coefficients
    let mut coeffs = Vec::with_capacity(threshold + 1);
    coeffs.push(BigUint::from_bytes_be(&sk));
    for _ in 0..threshold {
        coeffs.push(rng.gen_biguint_below(&n));
    }
    // Nonce k
    let k = rng.gen_biguint_below(&(&n - BigUint::one())) + BigUint::one();
    let mut k_be = k.to_bytes_be();
    if k_be.len() < 32 {
        let mut pad = vec![0u8; 32 - k_be.len()]; pad.extend_from_slice(&k_be); k_be = pad;
    }
    let secp = Secp256k1::new();
    let ksk = SecretKey::from_slice(&k_be)?;
    let rpk = PublicKey::from_secret_key(&secp, &ksk).serialize(); // compressed
    let rx = BigUint::from_bytes_be(&rpk[1..33]) % &n;
    let recid = match rpk[0] {
        0x02 => RecoveryId::from_i32(0)?,
        0x03 => RecoveryId::from_i32(1)?,
        b    => return Err(anyhow!("invalid R prefix {:#x}", b)),
    };
    let k_inv = k.modpow(&(&n - BigUint::from(2u8)), &n);
    let h = BigUint::from_bytes_be(&msg);

    let mut out = Vec::with_capacity(shares);
    for i in 1..=shares {
        let xi = BigUint::from(i as u32);
        let mut pow = BigUint::one();
        let mut share = BigUint::zero();
        for c in &coeffs {
            share = (&share + c * &pow) % &n;
            pow = (&pow * &xi) % &n;
        }
        let si = (&k_inv * (&h + (&rx * &share) % &n)) % &n;
        let mut sb = si.to_bytes_be();
        if sb.len() < 32 { let mut p=vec![0u8;32-sb.len()]; p.extend_from_slice(&sb); sb=p; }
        let mut rb = rx.to_bytes_be();
        if rb.len() < 32 { let mut p=vec![0u8;32-rb.len()]; p.extend_from_slice(&rb); rb=p; }
        let mut sig = Vec::with_capacity(65);
        sig.extend_from_slice(&rb);
        sig.extend_from_slice(&sb);
        sig.push(recid.to_i32() as u8);
        out.push((i as u32, sig));
    }
    Ok(out)
}

struct Aggregator { threshold: usize }
impl Aggregator {
    /// Modular inverse via extended Euclid
    fn modinv(a: &BigUint, m: &BigUint) -> Option<BigUint> {
        let (mut old_r, mut r) = (a.to_bigint().unwrap(), m.to_bigint().unwrap());
        let (mut old_s, mut s) = (BigInt::one(), BigInt::zero());
        while !r.is_zero() {
            let q = &old_r / &r;
            let tmp_r = &old_r - &q * &r;
            old_r = r;
            r = tmp_r;
            let tmp_s = &old_s - &q * &s;
            old_s = s;
            s = tmp_s;
        }
        if old_r != BigInt::one() { return None; }
        let mut inv = old_s % m.to_bigint().unwrap();
        if inv < BigInt::zero() { inv += m.to_bigint().unwrap(); }
        Some(inv.to_biguint().unwrap())
    }
    /// Lagrange interpolation at x=0
    fn lagrange_at_zero(&self, shares: &[(u32, Vec<u8>)]) -> Result<[u8;32]> {
        let n = BigUint::from_bytes_be(&CURVE_ORDER);
        if shares.len() < self.threshold + 1 {
            return Err(anyhow!("need {} shares, got {}", self.threshold+1, shares.len()));
        }
        let mut acc = BigUint::zero();
        for &(xi, ref sb) in shares {
            let xi_b = BigUint::from(xi);
            let mut num = BigUint::one();
            let mut den = BigUint::one();
            for &(xj, _) in shares {
                if xj == xi { continue; }
                let xj_b = BigUint::from(xj);
                num = (&num * (&n - &xj_b)) % &n;
                let diff = if xi_b >= xj_b { &xi_b - &xj_b } else { &xi_b + &n - &xj_b };
                den = (&den * diff) % &n;
            }
            let inv = Self::modinv(&den, &n).ok_or_else(|| anyhow!("den not invertible"))?;
            let yi = BigUint::from_bytes_be(sb);
            acc = (&acc + yi * ((&num * inv) % &n)) % &n;
        }
        let out_bytes = acc.to_bytes_be();
        if out_bytes.len() > 32 { return Err(anyhow!("overflow")); }
        let mut buf = [0u8;32];
        buf[32 - out_bytes.len()..].copy_from_slice(&out_bytes);
        Ok(buf)
    }
    /// Aggregate recoverable shares
    fn aggregate(&self, sigs: Vec<RecoverableSignature>) -> Result<RecoverableSignature> {
        if sigs.len() < self.threshold + 1 {
            return Err(anyhow!("not enough shares"));
        }
        let (rid0, comp0) = sigs[0].serialize_compact();
        let shares: Vec<(u32, Vec<u8>)> = sigs.into_iter().enumerate()
            .map(|(i,s)| { let (_r,c) = s.serialize_compact(); ((i+1) as u32, c[32..64].to_vec()) })
            .collect();
        let s_agg = self.lagrange_at_zero(&shares)?;
        let n = BigUint::from_bytes_be(&CURVE_ORDER);
        let half = &n >> 1;
        let sval = BigUint::from_bytes_be(&s_agg);
        let (sfinal, rid_final) = if sval > half {
            let flip = (&n - sval).to_bytes_be();
            let mut buf=[0u8;32]; buf[32 - flip.len()..].copy_from_slice(&flip);
            (buf, RecoveryId::from_i32(rid0.to_i32() ^ 1)?)
        } else {(s_agg, rid0)};
        let mut compact=[0u8;64]; compact[0..32].copy_from_slice(&comp0[0..32]); compact[32..64].copy_from_slice(&sfinal);
        Ok(RecoverableSignature::from_compact(&compact, rid_final)?)
    }
}

fn main() -> Result<()> {
    // Static parameters
    let threshold = 2;
    let shares = 5;
    let secret_hex = "415c01d63918df986d1d537f9b5974f383cac3b4fe9edc44f58f09bdfc5f672a";
    let message = "hellojj, tfjfjfjhreshold!";

    // Hash the raw message
    let digest = eth_personal_hash(message.as_bytes());
    let message_hex = hex_encode(digest);

    // Generate partial signatures
    let partials = generate_partial_signatures(secret_hex, &message_hex, threshold, shares)?;
    println!("Generated partial signatures:");
    for (i, sig) in &partials {
        println!("  Share {}: 0x{}", i, hex_encode(sig));
    }

    // Use first threshold+1 shares to aggregate
    let used = &partials[..(threshold + 1)];
    let secp = Secp256k1::new();
    let mut recs = Vec::new();
    for (_, sig) in used {
        let recid = RecoveryId::from_i32(sig[64] as i32)?;
        let rsig = RecoverableSignature::from_compact(&sig[0..64], recid)?;
        recs.push(rsig);
    }

    // Aggregate signatures
    let full = Aggregator { threshold }.aggregate(recs)?;
    let (rid, comp) = full.serialize_compact();
    let mut agg = comp.to_vec(); agg.push(rid.to_i32() as u8);
    println!("Aggregated recoverable signature: 0x{}", hex_encode(&agg));

    // Recover public key and ETH address
    let secp = Secp256k1::new();
    let msg = Message::from_slice(&digest)?;
    let pubkey = secp.recover_ecdsa(&msg, &full)?;
    let pubser = pubkey.serialize_uncompressed();
    let mut hasher = Keccak::v256(); hasher.update(&pubser[1..]);
    let mut hash=[0u8;32]; hasher.finalize(&mut hash);
    println!("Recovered ETH address: 0x{}", hex_encode(&hash[12..]));

    Ok(())
}
