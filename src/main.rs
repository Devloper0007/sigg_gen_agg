use anyhow::{Result, anyhow};
use hex::{decode as hex_decode, encode as hex_encode};
use num_bigint::{BigInt, BigUint, RandBigInt, ToBigInt};
use num_traits::{One, Zero};
use rand::thread_rng;

use base64::{Engine as _, engine::general_purpose};
use bech32::{FromBase32, ToBase32, Variant, u5};
use bs58;
use ripemd::Ripemd160;
use secp256k1::{
    Message, PublicKey, Secp256k1, SecretKey,
    ecdsa::{RecoverableSignature, RecoveryId},
};
use sha2::{Digest, Sha256};

/// Secp256k1 group order (big-endian)
const CURVE_ORDER: [u8; 32] = [
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41,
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
            for i in 0..4 {
                out[1 + i] = ((v >> (8 * i)) & 0xff) as u8;
            }
            out
        } else {
            let mut out = vec![255u8, 0, 0, 0, 0, 0, 0, 0, 0];
            for i in 0..8 {
                out[1 + i] = ((v >> (8 * i)) & 0xff) as u8;
            }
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
    let prog = hash160(pubkey_compressed); // 20-byte witness program
    let hrp = if mainnet { "bc" } else { "tb" };
    encode_segwit(hrp, 0, &prog) // v=0 -> Bech32 (not Bech32m)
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
    if version > 16 {
        return Err(anyhow!("invalid witness version"));
    }
    if !(2..=40).contains(&program.len()) {
        return Err(anyhow!("invalid program length"));
    }
    let mut data = Vec::<u5>::with_capacity(1 + program.len());
    data.push(u5::try_from_u8(version).unwrap());
    data.extend_from_slice(&program.to_base32());
    let variant = if version == 0 {
        Variant::Bech32
    } else {
        Variant::Bech32m
    };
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
        (
            RecoverableSignature::from_compact(&c, rid_fix).unwrap(),
            rid_fix,
        )
    } else {
        (*sig, rid)
    }
}

/// Generate partial recoverable-ECDSA signatures via toy Shamir on sk
// fn generate_partial_signatures(
//     secret_hex: &str,
//     message_digest_hex: &str,
//     threshold: usize,
//     shares: usize,
// ) -> Result<Vec<(u32, Vec<u8>)>> {
//     if shares <= threshold {
//         return Err(anyhow!("shares ({}) must exceed threshold ({})", shares, threshold));
//     }
//     let sk = hex_decode(secret_hex)?;
//     let msg = hex_decode(message_digest_hex)?;
//     if sk.len() != 32 || msg.len() != 32 {
//         return Err(anyhow!("secret and message must be 32-byte hex"));
//     }

//     let n = BigUint::from_bytes_be(&CURVE_ORDER);
//     let mut rng = thread_rng();

//     // f(x) = sk + a1*x + ... + at*x^t  (degree = threshold)
//     let mut coeffs = Vec::with_capacity(threshold + 1);
//     coeffs.push(BigUint::from_bytes_be(&sk));
//     for _ in 0..threshold {
//         coeffs.push(rng.gen_biguint_below(&n));
//     }

//     // Nonce k (single; demo only)
//     let k = rng.gen_biguint_below(&(&n - BigUint::one())) + BigUint::one();
//     let mut k_be = k.to_bytes_be();
//     if k_be.len() < 32 {
//         let mut pad = vec![0u8; 32 - k_be.len()];
//         pad.extend_from_slice(&k_be);
//         k_be = pad;
//     }

//     let secp = Secp256k1::new();
//     let ksk = SecretKey::from_slice(&k_be)?;
//     let rpk = PublicKey::from_secret_key(&secp, &ksk).serialize(); // compressed
//     let rx = BigUint::from_bytes_be(&rpk[1..33]) % &n;
//     let recid = match rpk[0] {
//         0x02 => RecoveryId::from_i32(0)?,
//         0x03 => RecoveryId::from_i32(1)?,
//         b    => return Err(anyhow!("invalid R prefix {:#x}", b)),
//     };
//     let k_inv = k.modpow(&(&n - BigUint::from(2u8)), &n);
//     let h = BigUint::from_bytes_be(&msg);

//     let mut out = Vec::with_capacity(shares);
//     for i in 1..=shares {
//         // share_i = f(i)
//         let xi = BigUint::from(i as u32);
//         let mut pow = BigUint::one();
//         let mut share = BigUint::zero();
//         for c in &coeffs {
//             share = (&share + c * &pow) % &n;
//             pow = (&pow * &xi) % &n;
//         }
//         // s_i = k^{-1} (h + r * share_i)  mod n
//         let si = (&k_inv * (&h + (&rx * &share) % &n)) % &n;

//         // Build fake recoverable (r||s_i||v) for transport
//         let mut sb = si.to_bytes_be();
//         if sb.len() < 32 { let mut p=vec![0u8;32-sb.len()]; p.extend_from_slice(&sb); sb=p; }
//         let mut rb = rx.to_bytes_be();
//         if rb.len() < 32 { let mut p=vec![0u8;32-rb.len()]; p.extend_from_slice(&rb); rb=p; }
//         let mut sig = Vec::with_capacity(65);
//         sig.extend_from_slice(&rb);
//         sig.extend_from_slice(&sb);
//         sig.push(recid.to_i32() as u8);
//         out.push((i as u32, sig));
//     }
//     Ok(out)
// }

/// Generate partial recoverable-ECDSA signatures via toy Shamir on sk
fn generate_partial_signatures(
    secret_hex: &str,
    message_digest_hex: &str,
    threshold: usize,
    shares: usize,
) -> Result<Vec<(u32, Vec<u8>)>> {
    if shares <= threshold {
        return Err(anyhow!(
            "shares ({}) must exceed threshold ({})",
            shares,
            threshold
        ));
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
        b => return Err(anyhow!("invalid R prefix {:#x}", b)),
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

        // Build (r||s_i||v) for transport
        let mut sb = si.to_bytes_be();
        if sb.len() < 32 {
            let mut p = vec![0u8; 32 - sb.len()];
            p.extend_from_slice(&sb);
            sb = p;
        }
        let mut rb = rx.to_bytes_be();
        if rb.len() < 32 {
            let mut p = vec![0u8; 32 - rb.len()];
            p.extend_from_slice(&rb);
            rb = p;
        }
        let v_byte = recid.to_i32() as u8;

        let mut sig = Vec::with_capacity(65);
        sig.extend_from_slice(&rb);
        sig.extend_from_slice(&sb);
        sig.push(v_byte);

        // ---- RAW BYTE LOGS ----
        println!("share {:>2}: r bytes ({}): {:?}", i, rb.len(), &rb);
        println!("share {:>2}: s bytes ({}): {:?}", i, sb.len(), &sb);
        println!("share {:>2}: v byte:       {}", i, v_byte);
        println!("share {:>2}: sig bytes ({}): {:?}", i, sig.len(), &sig);
        // -----------------------

        out.push((i as u32, sig));
    }
    Ok(out)
}

fn le4(v: u32) -> [u8; 4] {
    v.to_le_bytes()
}
fn le8(v: u64) -> [u8; 8] {
    v.to_le_bytes()
}

struct Aggregator {
    threshold: usize,
}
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
        if old_r != BigInt::one() {
            return None;
        }
        let mut inv = old_s % m.to_bigint().unwrap();
        if inv < BigInt::zero() {
            inv += m.to_bigint().unwrap();
        }
        Some(inv.to_biguint().unwrap())
    }

    /// Lagrange interpolation at x=0 over s_i values
    fn lagrange_at_zero(&self, shares: &[(u32, Vec<u8>)]) -> Result<[u8; 32]> {
        let n = BigUint::from_bytes_be(&CURVE_ORDER);
        if shares.len() < self.threshold + 1 {
            return Err(anyhow!(
                "need {} shares, got {}",
                self.threshold + 1,
                shares.len()
            ));
        }
        let mut acc = BigUint::zero();
        for &(xi, ref sb) in shares {
            let xi_b = BigUint::from(xi);
            let mut num = BigUint::one();
            let mut den = BigUint::one();
            for &(xj, _) in shares {
                if xj == xi {
                    continue;
                }
                let xj_b = BigUint::from(xj);
                num = (&num * (&n - &xj_b)) % &n; // (0 - xj)
                let diff = if xi_b >= xj_b {
                    &xi_b - &xj_b
                } else {
                    &xi_b + &n - &xj_b
                };
                den = (&den * diff) % &n;
            }
            let inv = Self::modinv(&den, &n).ok_or_else(|| anyhow!("den not invertible"))?;
            let yi = BigUint::from_bytes_be(sb);
            acc = (&acc + yi * ((&num * inv) % &n)) % &n;
        }
        let out_bytes = acc.to_bytes_be();
        if out_bytes.len() > 32 {
            return Err(anyhow!("overflow"));
        }
        let mut buf = [0u8; 32];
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
        let shares: Vec<(u32, Vec<u8>)> = sigs
            .into_iter()
            .enumerate()
            .map(|(i, s)| {
                let (_r, c) = s.serialize_compact();
                ((i + 1) as u32, c[32..64].to_vec())
            })
            .collect();

        let s_agg = self.lagrange_at_zero(&shares)?;
        // Low-s normalize and flip recovery id if we flip s
        let n = BigUint::from_bytes_be(&CURVE_ORDER);
        let half = &n >> 1;
        let sval = BigUint::from_bytes_be(&s_agg);
        let (sfinal, rid_final) = if sval > half {
            let flip = (&n - sval).to_bytes_be();
            let mut buf = [0u8; 32];
            buf[32 - flip.len()..].copy_from_slice(&flip);
            (buf, RecoveryId::from_i32(rid0.to_i32() ^ 1)?)
        } else {
            (s_agg, rid0)
        };

        let mut compact = [0u8; 64];
        compact[0..32].copy_from_slice(&comp0[0..32]); // r
        compact[32..64].copy_from_slice(&sfinal); // s
        Ok(RecoverableSignature::from_compact(&compact, rid_final)?)
    }
}

// Build a P2WPKH scriptPubKey from a bech32 address (recipient)
fn spk_from_bech32_p2wpkh(addr: &str, mainnet: bool) -> Result<Vec<u8>> {
    let prog20 = parse_bech32_p2wpkh(addr, mainnet)?;
    Ok(script_pubkey_p2wpkh(&prog20))
}

fn script_pubkey_p2wpkh(prog20: &[u8; 20]) -> Vec<u8> {
    let mut s = Vec::with_capacity(22);
    s.push(0x00); // OP_0
    s.push(0x14); // PUSH 20
    s.extend_from_slice(prog20);
    s
}

fn parse_bech32_p2wpkh(addr: &str, mainnet: bool) -> Result<[u8; 20]> {
    let expected_hrp = if mainnet { "bc" } else { "tb" };
    let (hrp, data, var) = bech32::decode(addr)?;
    if hrp != expected_hrp {
        return Err(anyhow!("wrong HRP: {}", hrp));
    }
    if var != Variant::Bech32 {
        return Err(anyhow!("expect Bech32 (v0), got Bech32m"));
    }
    let (witver_u5, prog_base32) = data
        .split_first()
        .ok_or_else(|| anyhow!("bech32 data empty"))?;
    let witver = witver_u5.to_u8();
    if witver != 0 {
        return Err(anyhow!("only v0 allowed here"));
    }
    let prog: Vec<u8> = Vec::<u8>::from_base32(&prog_base32)?;
    if prog.len() != 20 {
        return Err(anyhow!(
            "expect 20-byte program for P2WPKH, got {}",
            prog.len()
        ));
    }
    let mut out = [0u8; 20];
    out.copy_from_slice(&prog);
    Ok(out)
}

fn varint(mut v:u64)->Vec<u8>{
    if v<253 { vec![v as u8] }
    else if v<=0xFFFF { vec![253u8, (v&0xff) as u8, ((v>>8)&0xff) as u8] }
    else if v<=0xFFFF_FFFF {
        let mut out=vec![254u8,0,0,0,0]; for i in 0..4 { out[1+i]=((v>>(8*i))&0xff) as u8; } out
    } else {
        let mut out=vec![255u8,0,0,0,0,0,0,0,0]; for i in 0..8 { out[1+i]=((v>>(8*i))&0xff) as u8; } out
    }
}

fn hex_rev32(txid_hex: &str) -> Result<[u8; 32]> {
    let mut b = hex_decode(txid_hex)?;
    if b.len() != 32 {
        return Err(anyhow!("txid must be 32 bytes"));
    }
    b.reverse();
    let mut out = [0u8; 32];
    out.copy_from_slice(&b);
    Ok(out)
}

// scriptCode for BIP143 P2WPKH: 0x1976a914{20-byte HASH160(pubkey)}88ac
fn script_code_p2wpkh_from_pubkey(pubkey33: &[u8]) -> Vec<u8> {
    let h = hash160(pubkey33);
    let mut sc = Vec::with_capacity(1 + 25);
    sc.push(0x19); // length 25
    sc.extend_from_slice(&[0x76, 0xa9, 0x14]); // OP_DUP OP_HASH160 PUSH20
    sc.extend_from_slice(&h);
    sc.extend_from_slice(&[0x88, 0xac]); // OP_EQUALVERIFY OP_CHECKSIG
    sc
}

// BIP143 digest for a single P2WPKH input (SIGHASH_ALL)
#[allow(clippy::too_many_arguments)]
fn bip143_sighash_all_p2wpkh(
    version: i32,
    locktime: u32,
    prev_txid_le: &[u8; 32],
    vout: u32,
    prev_value: u64,
    pubkey33: &[u8],
    outputs: &[(u64, Vec<u8>)], // (value, scriptPubKey)
    sequence: u32,
) -> [u8; 32] {
    // hashPrevouts
    let mut hpv = Vec::with_capacity(36);
    hpv.extend_from_slice(prev_txid_le);
    hpv.extend_from_slice(&le4(vout));
    let hash_prevouts = dsha256(&hpv);

    // hashSequence
    let hash_sequence = dsha256(&le4(sequence));

    // hashOutputs
    let mut hout = Vec::new();
    for (val, spk) in outputs {
        hout.extend_from_slice(&le8(*val));
        hout.extend_from_slice(&varint(spk.len() as u64));
        hout.extend_from_slice(spk);
    }
    let hash_outputs = dsha256(&hout);

    // scriptCode for P2WPKH from pubkey
    let script_code = script_code_p2wpkh_from_pubkey(pubkey33);

    // preimage
    let mut pre = Vec::new();
    pre.extend_from_slice(&version.to_le_bytes());
    pre.extend_from_slice(&hash_prevouts);
    pre.extend_from_slice(&hash_sequence);
    pre.extend_from_slice(prev_txid_le);
    pre.extend_from_slice(&le4(vout));
    pre.extend_from_slice(&script_code);
    pre.extend_from_slice(&le8(prev_value));
    pre.extend_from_slice(&le4(sequence));
    fn dsha256(data: &[u8]) -> [u8; 32] {
        let h1 = Sha256::digest(data);
        let h2 = Sha256::digest(&h1);
        let mut out = [0u8; 32];
        out.copy_from_slice(&h2);
        out
    }

    pre.extend_from_slice(&hash_outputs);
    pre.extend_from_slice(&locktime.to_le_bytes());
    pre.extend_from_slice(&1u32.to_le_bytes()); // SIGHASH_ALL

    dsha256(&pre)
}

fn dsha256(data: &[u8]) -> [u8; 32] {
    let h1 = Sha256::digest(data);
    let h2 = Sha256::digest(&h1);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h2);
    out
}

// Serialize legacy (no segwit marker+flag and no witness) for txid
fn serialize_tx_legacy_one_in(
    version:i32,
    locktime:u32,
    prev_txid_le:&[u8;32],
    vout:u32,
    sequence:u32,
    outputs:&[(u64, Vec<u8>)],
)->Vec<u8>{
    let mut tx=Vec::new();
    tx.extend_from_slice(&version.to_le_bytes());

    // inputs
    tx.extend_from_slice(&varint(1));
    tx.extend_from_slice(prev_txid_le);
    tx.extend_from_slice(&le4(vout));
    tx.extend_from_slice(&varint(0)); // empty scriptSig
    tx.extend_from_slice(&le4(sequence));

    // outputs
    tx.extend_from_slice(&varint(outputs.len() as u64));
    for (val, spk) in outputs {
        tx.extend_from_slice(&le8(*val));
        tx.extend_from_slice(&varint(spk.len() as u64));
        tx.extend_from_slice(spk);
    }

    // locktime
    tx.extend_from_slice(&locktime.to_le_bytes());
    tx
}

// Serialize tx (segwit): version | 00 01 | vin | vout | witness | locktime
fn serialize_tx_segwit_one_in(
    version:i32,
    locktime:u32,
    prev_txid_le:&[u8;32],
    vout:u32,
    sequence:u32,
    outputs:&[(u64, Vec<u8>)],
    witness_sig:&[u8], // DER + sighash byte
    pubkey33:&[u8],
)->Vec<u8>{
    let mut tx=Vec::new();
    tx.extend_from_slice(&version.to_le_bytes());
    tx.push(0x00); tx.push(0x01); // marker+flag

    // inputs
    tx.extend_from_slice(&varint(1));
    tx.extend_from_slice(prev_txid_le);
    tx.extend_from_slice(&le4(vout));
    tx.extend_from_slice(&varint(0)); // scriptSig length 0 (P2WPKH)
    tx.extend_from_slice(&le4(sequence));

    // outputs
    tx.extend_from_slice(&varint(outputs.len() as u64));
    for (val, spk) in outputs {
        tx.extend_from_slice(&le8(*val));
        tx.extend_from_slice(&varint(spk.len() as u64));
        tx.extend_from_slice(spk);
    }

    // witness for input 0: stack items: <sig+hashtype> <pubkey33>
    tx.extend_from_slice(&varint(2)); // two items
    tx.extend_from_slice(&varint(witness_sig.len() as u64));
    tx.extend_from_slice(witness_sig);
    tx.extend_from_slice(&varint(pubkey33.len() as u64));
    tx.extend_from_slice(pubkey33);

    // locktime
    tx.extend_from_slice(&locktime.to_le_bytes());
    tx
}



fn der_encode_rs(r32: &[u8; 32], s32: &[u8; 32]) -> Vec<u8> {
    fn enc_int(mut v: Vec<u8>) -> Vec<u8> {
        // strip leading zeros
        while v.len() > 1 && v[0] == 0 {
            v.remove(0);
        }
        if v[0] & 0x80 != 0 {
            // add leading zero if MSB set
            let mut t = Vec::with_capacity(v.len() + 1);
            t.push(0x00);
            t.extend_from_slice(&v);
            return t;
        }
        v
    }
    let mut r = enc_int(r32.to_vec());
    let mut s = enc_int(s32.to_vec());
    let mut out = Vec::with_capacity(6 + r.len() + s.len());
    out.push(0x30); // SEQUENCE
    out.push((4 + r.len() + s.len()) as u8);
    out.push(0x02);
    out.push(r.len() as u8);
    out.extend_from_slice(&r);
    out.push(0x02);
    out.push(s.len() as u8);
    out.extend_from_slice(&s);
    out
}

fn main() -> Result<()> {
    // ===== Params =====
    let mainnet = false; // false for testnet
    let threshold = 2;
    let shares = 5;
    let secret_hex = "8fe541ac13a36df0ab3c4056d87eada097fa2ab5e97c66a95166bc920ba94e09";
    // let message = "hello";

    // UTXO you own (from your testnet address derived from this key)
    let prev_txid_hex = "04fa66ae927cd7687fb2d08a26cec41495fb6562830f7d01f85f57e9f4d3403a"; // example
    let vout: u32 = 0; // set actual
    let prev_value: u64 = 2000; // sats (set actual UTXO value)
    let fee: u64 = 200; // sats
    let amount_to_send: u64 = 1000; // sats
    let recipient_addr = "tb1q6tamfjpxqxlq69v3ddw73fczvety79xzw56lvz"; // P2WPKH destination

    if amount_to_send + fee > prev_value {
        return Err(anyhow!("insufficient funds"));
    }
    let change = prev_value - amount_to_send - fee;

    // Derive sender pubkey (only to make the scriptCode + change output). We DO NOT use sk to sign.
    let secp = Secp256k1::new();
    let sk = SecretKey::from_slice(&hex_decode(secret_hex)?)?;
    let pubkey = PublicKey::from_secret_key(&secp, &sk);
    let pubkey33 = pubkey.serialize();

    // Build outputs
    let recipient_spk = spk_from_bech32_p2wpkh(recipient_addr, mainnet)?;
    // change back to our P2WPKH
    let sender_prog20 = hash160(&pubkey33);
    let change_spk = script_pubkey_p2wpkh(&sender_prog20);
    let mut outputs: Vec<(u64, Vec<u8>)> = vec![(amount_to_send, recipient_spk)];
    if change > 0 {
        outputs.push((change, change_spk));
    }

    // ---- BIP143 SIGHASH digest for input 0 ----
    let prev_txid_le = hex_rev32(prev_txid_hex)?;
    let sequence: u32 = 0xFFFF_FFFF;
    let version: i32 = 2;
    let locktime: u32 = 0;

    let sighash = bip143_sighash_all_p2wpkh(
        version,
        locktime,
        &prev_txid_le,
        vout,
        prev_value,
        &pubkey33,
        &outputs,
        sequence,
    );
    let sighash_hex = hex_encode(sighash);

    // 1) Hash message per Bitcoin signmessage
    // let digest = btc_message_hash(message.as_bytes());
    // let digest_hex = hex_encode(digest);

    // 2) Generate partial signatures (toy scheme)
    let partials = generate_partial_signatures(secret_hex, &sighash_hex, threshold, shares)?;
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
    let mut agg = comp.to_vec();
    agg.push(rid.to_i32() as u8);
    println!(
        "Aggregated recoverable sig (hex r||s||v): 0x{}",
        hex_encode(&agg)
    );

    // 4) Recover pubkey from signature + derive BTC addresses
    let secp = Secp256k1::new();
    let msg = Message::from_slice(&sighash)?;
    // ensure low-s (policy), though aggregate() already normalized
    let (sig_norm, rid_norm) = normalize_low_s(&full);
    let pubkey = secp.recover_ecdsa(&msg, &sig_norm)?;
    let pubkey_compressed = pubkey.serialize();
    println!(
        "Recovered compressed pubkey: 0x{}",
        hex_encode(&pubkey_compressed)
    );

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

    let mut r32 = [0u8; 32];
    let mut s32 = [0u8; 32];
    r32.copy_from_slice(&comp[0..32]);
    s32.copy_from_slice(&comp[32..64]);
    let mut der = der_encode_rs(&r32, &s32);
    der.push(0x01); // SIGHASH_ALL

    // ---- Build transaction bytes (segwit) ----
    let tx_witness = der; // already has sighash byte
    let tx_bytes = serialize_tx_segwit_one_in(
        version,
        locktime,
        &prev_txid_le,
        vout,
        sequence,
        &outputs,
        &tx_witness,
        &pubkey33,
    );
    let raw_hex = hex_encode(&tx_bytes);
    println!("\nRaw TX (segwit): {}", raw_hex);

    // Compute txid (legacy serialization without witness)
    let legacy_bytes =
        serialize_tx_legacy_one_in(version, locktime, &prev_txid_le, vout, sequence, &outputs);
    let txid_le = dsha256(&legacy_bytes);



    let mut txid_be = txid_le;
    txid_be.reverse();
    println!("TXID: {}", hex_encode(txid_be));


     // Compute wtxid (double-SHA256 over segwit serialization)
     let mut w = dsha256(&tx_bytes); w.reverse();
     println!("wTXID: {}", hex_encode(w));

     
    let header = 27 + (rid_norm.to_i32() as u8) + 4; // compressed
    let mut core_style = Vec::with_capacity(65);
    core_style.push(header);
    core_style.extend_from_slice(&compact);
    let core_b64 = general_purpose::STANDARD.encode(&core_style);
    println!("Bitcoin signmessage (base64): {}", core_b64);

    // Sanity: compare with pubkey from sk
    let sk = SecretKey::from_slice(&hex_decode(secret_hex)?)?;
    let pk_from_sk = PublicKey::from_secret_key(&secp, &sk);
    assert_eq!(
        pk_from_sk.serialize(),
        pubkey_compressed,
        "recovered pubkey != actual"
    );

    Ok(())
}
