use anyhow::{anyhow, Result};
use hex::{decode as hex_decode, encode as hex_encode};
use num_bigint::{BigInt, BigUint, RandBigInt, ToBigInt};
use num_traits::{One, Zero};
use rand::thread_rng;

use secp256k1::{
    Message, PublicKey, Secp256k1, SecretKey,
    ecdsa::{RecoverableSignature, RecoveryId},
};
use sha2::{Digest, Sha256};
use ripemd::Ripemd160;
use bech32::{ToBase32, Variant, u5};
use bs58;
use base64::{engine::general_purpose, Engine as _};

/// Secp256k1 group order (big-endian)
const CURVE_ORDER: [u8; 32] = [
    0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,
    0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFE,
    0xBA,0xAE,0xDC,0xE6,0xAF,0x48,0xA0,0x3B,
    0xBF,0xD2,0x5E,0x8C,0xD0,0x36,0x41,0x41,
];

/// Bitcoin "signmessage" hash: sha256d("\x18Bitcoin Signed Message:\n" + varint(len) + msg)
fn btc_message_hash(message: &[u8]) -> [u8; 32] {
    fn varint(v: u64) -> Vec<u8> {
        if v < 253 {
            vec![v as u8]
        } else if v <= 0xFFFF {
            vec![253u8, (v & 0xff) as u8, ((v >> 8) & 0xff) as u8]
        } else if v <= 0xFFFF_FFFF {
            let mut out = vec![254u8, 0, 0, 0, 0];
            for i in 0..4 { out[1 + i] = ((v >> (8*i)) & 0xff) as u8; }
            out
        } else {
            let mut out = vec![255u8, 0, 0, 0, 0, 0, 0, 0, 0];
            for i in 0..8 { out[1 + i] = ((v >> (8*i)) & 0xff) as u8; }
            out
        }
    }
    let mut data = Vec::with_capacity(24 + message.len());
    data.extend_from_slice(b"\x18Bitcoin Signed Message:\n");
    data.extend_from_slice(&varint(message.len() as u64));
    data.extend_from_slice(message);
    let first = Sha256::digest(&data);
    let second = Sha256::digest(&first);
    let mut out = [0u8; 32];
    out.copy_from_slice(&second);
    out
}

/// HASH160 = RIPEMD160(SHA256(data))
fn hash160(data: &[u8]) -> [u8; 20] {
    let sha = Sha256::digest(data);
    let rip = Ripemd160::digest(&sha);
    let mut out = [0u8; 20];
    out.copy_from_slice(&rip);
    out
}

fn p2wpkh_from_pubkey(pubkey_compressed: &[u8], mainnet: bool) -> anyhow::Result<String> {
    let prog = hash160(pubkey_compressed);             // 20-byte witness program
    let hrp = if mainnet { "bc" } else { "tb" };
    encode_segwit(hrp, 0, &prog)                       // v=0 -> Bech32 (not Bech32m)
}


/// Base58Check encode with single-version byte
fn base58check(prefix: u8, payload: &[u8]) -> String {
    let mut data = Vec::with_capacity(1 + payload.len());
    data.push(prefix);
    data.extend_from_slice(payload);
    let c1 = Sha256::digest(&data);
    let c2 = Sha256::digest(&c1);
    let mut with_chk = data;
    with_chk.extend_from_slice(&c2[0..4]);
    bs58::encode(with_chk).into_string()
}

/// Bech32/Bech32m segwit encoder
fn encode_segwit(hrp: &str, version: u8, program: &[u8]) -> Result<String> {
    if version > 16 { return Err(anyhow!("invalid witness version")); }
    if !(2..=40).contains(&program.len()) { return Err(anyhow!("invalid program length")); }
    let mut data = Vec::<u5>::with_capacity(1 + program.len());
    data.push(u5::try_from_u8(version).unwrap());
    data.extend_from_slice(&program.to_base32());
    let variant = if version == 0 { Variant::Bech32 } else { Variant::Bech32m };
    Ok(bech32::encode(hrp, data, variant)?)
}

/// BIP340/341 tagged hash
fn tagged_hash(tag: &str, msg: &[u8]) -> [u8; 32] {
    let tag_hash = Sha256::digest(tag.as_bytes());
    let mut hasher = Sha256::new();
    hasher.update(&tag_hash);
    hasher.update(&tag_hash);
    hasher.update(msg);
    let out = hasher.finalize();
    let mut r = [0u8; 32];
    r.copy_from_slice(&out);
    r
}

/// P2SH-P2WPKH (3...) from compressed pubkey
fn p2sh_p2wpkh_from_pubkey(pubkey_compressed: &[u8], mainnet: bool) -> String {
    // redeemScript = 0x00 0x14 <HASH160(pubkey)>
    let h160 = hash160(pubkey_compressed);
    let mut redeem = Vec::with_capacity(22);
    redeem.push(0x00);
    redeem.push(0x14);
    redeem.extend_from_slice(&h160);
    let script_hash = hash160(&redeem);
    let prefix = if mainnet { 0x05 } else { 0xC4 };
    base58check(prefix, &script_hash)
}

// /// P2TR (bech32m) single-key: Q = P_even + H_TapTweak(xonly(P)) * G
// fn p2tr_from_pubkey(secp: &Secp256k1<secp256k1::All>, pubkey: &PublicKey, mainnet: bool) -> Result<String> {
//     let mut p_even = *pubkey;
//     // Ensure even-Y internal key per BIP340
//     if pubkey.serialize()[0] == 0x03 {
//         // Negate to make y even (x stays same)
//         p_even.negate_assign(secp);
//     }
//     let xonly = &p_even.serialize()[1..33]; // x-only of even-Y P
//     let tweak = tagged_hash("TapTweak", xonly);
//     let tweak_sk = SecretKey::from_slice(&tweak).map_err(|_| anyhow!("taproot tweak out of range"))?;
//     let tweak_pk = PublicKey::from_secret_key(secp, &tweak_sk);
//     let q = PublicKey::combine(&[p_even, tweak_pk]).map_err(|_| anyhow!("pubkey combine failed"))?;
//     let program = &q.serialize()[1..33]; // x-only
//     let hrp = if mainnet { "bc" } else { "tb" };
//     encode_segwit(hrp, 1, program)
// }

/// Normalize s -> low-s; flip recid if we flip s
fn normalize_low_s(sig: &RecoverableSignature) -> (RecoverableSignature, RecoveryId) {
    let (rid, compact) = sig.serialize_compact();
    const N_BYTES: [u8; 32] = CURVE_ORDER;
    let n = BigUint::from_bytes_be(&N_BYTES);
    let half = &n >> 1;
    let s = BigUint::from_bytes_be(&compact[32..64]);
    if s > half {
        let s_fix = (&n - s).to_bytes_be();
        let mut c = [0u8; 64];
        c[..32].copy_from_slice(&compact[..32]);
        let mut s_pad = [0u8; 32];
        let off = 32 - s_fix.len();
        s_pad[off..].copy_from_slice(&s_fix);
        c[32..].copy_from_slice(&s_pad);
        let rid_fix = RecoveryId::from_i32(rid.to_i32() ^ 1).unwrap();
        (RecoverableSignature::from_compact(&c, rid_fix).unwrap(), rid_fix)
    } else {
        (*sig, rid)
    }
}

/// Generate partial recoverable-ECDSA signatures via toy Shamir on sk
fn generate_partial_signatures(
    secret_hex: &str,
    message_digest_hex: &str,
    threshold: usize,
    shares: usize,
) -> Result<Vec<(u32, Vec<u8>)>> {
    if shares <= threshold {
        return Err(anyhow!("shares ({}) must exceed threshold ({})", shares, threshold));
    }
    let sk = hex_decode(secret_hex)?;
    let msg = hex_decode(message_digest_hex)?;
    if sk.len() != 32 || msg.len() != 32 {
        return Err(anyhow!("secret and message must be 32-byte hex"));
    }

    let n = BigUint::from_bytes_be(&CURVE_ORDER);
    let mut rng = thread_rng();

    // f(x) = sk + a1*x + ... + at*x^t  (degree = threshold)
    let mut coeffs = Vec::with_capacity(threshold + 1);
    coeffs.push(BigUint::from_bytes_be(&sk));
    for _ in 0..threshold {
        coeffs.push(rng.gen_biguint_below(&n));
    }

    // Nonce k (single; demo only)
    let k = rng.gen_biguint_below(&(&n - BigUint::one())) + BigUint::one();
    let mut k_be = k.to_bytes_be();
    if k_be.len() < 32 {
        let mut pad = vec![0u8; 32 - k_be.len()];
        pad.extend_from_slice(&k_be);
        k_be = pad;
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
        // share_i = f(i)
        let xi = BigUint::from(i as u32);
        let mut pow = BigUint::one();
        let mut share = BigUint::zero();
        for c in &coeffs {
            share = (&share + c * &pow) % &n;
            pow = (&pow * &xi) % &n;
        }
        // s_i = k^{-1} (h + r * share_i)  mod n
        let si = (&k_inv * (&h + (&rx * &share) % &n)) % &n;

        // Build fake recoverable (r||s_i||v) for transport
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

    /// Lagrange interpolation at x=0 over s_i values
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
                num = (&num * (&n - &xj_b)) % &n; // (0 - xj)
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

    /// Aggregate (r,s_i,v) into (r,s,v) recoverable signature
    fn aggregate(&self, sigs: Vec<RecoverableSignature>) -> Result<RecoverableSignature> {
        if sigs.len() < self.threshold + 1 {
            return Err(anyhow!("not enough shares"));
        }
        let (rid0, comp0) = sigs[0].serialize_compact();

        // x indices 1..k in arrival order
        let shares: Vec<(u32, Vec<u8>)> = sigs.into_iter().enumerate()
            .map(|(i,s)| { let (_r,c) = s.serialize_compact(); ((i+1) as u32, c[32..64].to_vec()) })
            .collect();

        let s_agg = self.lagrange_at_zero(&shares)?;
        // Low-s normalize and flip recovery id if we flip s
        let n = BigUint::from_bytes_be(&CURVE_ORDER);
        let half = &n >> 1;
        let sval = BigUint::from_bytes_be(&s_agg);
        let (sfinal, rid_final) = if sval > half {
            let flip = (&n - sval).to_bytes_be();
            let mut buf=[0u8;32]; buf[32 - flip.len()..].copy_from_slice(&flip);
            (buf, RecoveryId::from_i32(rid0.to_i32() ^ 1)?)
        } else { (s_agg, rid0) };

        let mut compact=[0u8;64];
        compact[0..32].copy_from_slice(&comp0[0..32]); // r
        compact[32..64].copy_from_slice(&sfinal);       // s
        Ok(RecoverableSignature::from_compact(&compact, rid_final)?)
    }
}

fn main() -> Result<()> {
    // ===== Params =====
    let mainnet = false; // false for testnet
    let threshold = 2;
    let shares = 5;
    let secret_hex = "467310c090905d61d28ade21e6a514c1d3e64346ca8b16f188b9d7762c1ec3e4";
    let message = "hello from bitcoin message signing (demo threshold)";

    // 1) Hash message per Bitcoin signmessage
    let digest = btc_message_hash(message.as_bytes());
    let digest_hex = hex_encode(digest);

    // 2) Generate partial signatures (toy scheme)
    let partials = generate_partial_signatures(secret_hex, &digest_hex, threshold, shares)?;
    println!("Generated partial signatures (r||s_i||v):");
    for (i, sig) in &partials {
        println!("  Share {}: 0x{}", i, hex_encode(sig));
    }

    // 3) Use first threshold+1 shares to aggregate -> (r,s,v)
    let used = &partials[..(threshold + 1)];
    let mut recs = Vec::new();
    for (_, sig) in used {
        let recid = RecoveryId::from_i32(sig[64] as i32)?;
        let rsig = RecoverableSignature::from_compact(&sig[0..64], recid)?;
        recs.push(rsig);
    }
    let full = Aggregator { threshold }.aggregate(recs)?;
    let (rid, comp) = full.serialize_compact();
    let mut agg = comp.to_vec(); agg.push(rid.to_i32() as u8);
    println!("Aggregated recoverable sig (hex r||s||v): 0x{}", hex_encode(&agg));

    // 4) Recover pubkey from signature + derive BTC addresses
    let secp = Secp256k1::new();
    let msg = Message::from_slice(&digest)?;
    // ensure low-s (policy), though aggregate() already normalized
    let (sig_norm, rid_norm) = normalize_low_s(&full);
    let pubkey = secp.recover_ecdsa(&msg, &sig_norm)?;
    let pubkey_compressed = pubkey.serialize();
    println!("Recovered compressed pubkey: 0x{}", hex_encode(&pubkey_compressed));

    // P2SH-P2WPKH
    let p2sh_p2wpkh = p2sh_p2wpkh_from_pubkey(&pubkey_compressed, mainnet);
    println!("P2SH-P2WPKH address: {}", p2sh_p2wpkh);

    let p2wpkh = p2wpkh_from_pubkey(&pubkey_compressed, mainnet)?;
    println!("P2WPKH (bech32): {}", p2wpkh);
    // P2TR (Taproot)
    // let p2tr = p2tr_from_pubkey(&secp, &pubkey, mainnet)?;
    // println!("P2TR (bech32m) address: {}", p2tr);

    // 5) Also print Core-style base64 signmessage blob (27 + recid + compressed_flag)
    let (_rid_tmp, compact) = sig_norm.serialize_compact();
    let header = 27 + (rid_norm.to_i32() as u8) + 4; // compressed
    let mut core_style = Vec::with_capacity(65);
    core_style.push(header);
    core_style.extend_from_slice(&compact);
    let core_b64 = general_purpose::STANDARD.encode(&core_style);
    println!("Bitcoin signmessage (base64): {}", core_b64);

    // Sanity: compare with pubkey from sk
    let sk = SecretKey::from_slice(&hex_decode(secret_hex)?)?;
    let pk_from_sk = PublicKey::from_secret_key(&secp, &sk);
    assert_eq!(pk_from_sk.serialize(), pubkey_compressed, "recovered pubkey != actual");

    Ok(())
}
