use std::time::{Duration, Instant};

use anyhow::{Result, anyhow};
use hex::{decode as hex_decode, encode as hex_encode};
use num_bigint::{BigInt, BigUint, RandBigInt, ToBigInt};
use num_traits::{One, Zero};
use rand::thread_rng;
use reqwest::{self, Client};
use serde::Deserialize;

use bech32::{FromBase32, ToBase32, Variant, u5};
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

/// HASH160 = RIPEMD160(SHA256(data))
fn hash160(data: &[u8]) -> [u8; 20] {
    let sha = Sha256::digest(data);
    let rip = Ripemd160::digest(&sha);
    let mut out = [0u8; 20];
    out.copy_from_slice(&rip);
    out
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

fn p2wpkh_from_pubkey(pubkey_compressed: &[u8], mainnet: bool) -> anyhow::Result<String> {
    let prog = hash160(pubkey_compressed); // 20-byte witness program
    let hrp = if mainnet { "bc" } else { "tb" };
    encode_segwit(hrp, 0, &prog) // v=0 -> Bech32 (not Bech32m)
}

fn script_pubkey_p2pkh_legacy(h160: &[u8;20]) -> Vec<u8> {
    let mut s = Vec::with_capacity(25);
    s.extend_from_slice(&[0x76, 0xa9, 0x14]); // OP_DUP OP_HASH160 PUSH20
    s.extend_from_slice(h160);
    s.extend_from_slice(&[0x88, 0xac]);       // OP_EQUALVERIFY OP_CHECKSIG
    s
}

fn b58check(addr: &str) -> Result<(u8, Vec<u8>)> {
    let raw = bs58::decode(addr).into_vec()?;
    if raw.len() < 5 { return Err(anyhow!("base58 too short")); }
    let (data, chk) = raw.split_at(raw.len()-4);
    let calc = dsha256(data);
    if &chk[..] != &calc[..4] { return Err(anyhow!("bad base58 checksum")); }
    if data.len() != 21 { return Err(anyhow!("unexpected base58 payload len {}", data.len())); }
    Ok((data[0], data[1..].to_vec()))
}

fn parse_base58_p2pkh(addr: &str, mainnet: bool) -> Result<[u8;20]> {
    let (ver, payload) = b58check(addr)?;
    let expect = if mainnet { 0x00 } else { 0x6f };
    if ver != expect { return Err(anyhow!(format!("wrong p2pkh version: {:#x}", ver))); }
    if payload.len() != 20 { return Err(anyhow!("p2pkh payload must be 20 bytes")); }
    let mut out = [0u8;20]; out.copy_from_slice(&payload); Ok(out)
}

fn spk_from_address(addr: &str, mainnet: bool) -> Result<Vec<u8>> {
    // Bech32 v0 P2WPKH (tb1... / bc1...)
    let bech_hrp = if mainnet { "bc1" } else { "tb1" };
    if addr.to_lowercase().starts_with(bech_hrp) {
        let prog20 = parse_bech32_p2wpkh(addr, mainnet)?;
        return Ok(script_pubkey_p2wpkh(&prog20));
    }
    // Base58 P2PKH (testnet m/n..., mainnet 1...)
    if (!mainnet && (addr.starts_with('m') || addr.starts_with('n')))
        || (mainnet && addr.starts_with('1')) {
        let h160 = parse_base58_p2pkh(addr, mainnet)?;
        return Ok(script_pubkey_p2pkh_legacy(&h160));
    }
    Err(anyhow!("unsupported address format for this demo"))
}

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

        out.push((i as u32, sig));
    }
    Ok(out)
}

fn le4(v: u32) -> [u8; 4] { v.to_le_bytes() }
fn le8(v: u64) -> [u8; 8] { v.to_le_bytes() }

#[derive(Debug, Deserialize, Clone)]
struct Utxo {
    txid: String,
    vout: u32,
    status: UtxoStatus,
    value: u64,
}

#[derive(Debug, Deserialize, Clone)]
struct UtxoStatus {
    confirmed: bool,
}

/// Fetch UTXOs for a given address from a Bitcoin API
async fn fetch_utxos(address: &str, mainnet: bool) -> Result<Vec<Utxo>> {
    let base_url = if mainnet {
        "https://blockstream.info/api"
    } else {
        "https://blockstream.info/testnet/api"
    };
    let url = format!("{}/address/{}/utxo", base_url, address);
    println!("Fetching UTXOs from: {}", url);

    let client = reqwest::Client::new();

    let start = Instant::now();
    let response = client
        .get(&url)
        .header("User-Agent", "sigg_gen_agg/0.1.0")
        .send()
        .await?;

    let ttfb = start.elapsed();
    println!("UTXO request TTFB: {} ms", ttfb.as_millis());

    if !response.status().is_success() {
        println!(
            "UTXO request failed. status={} total={} ms",
            response.status(),
            start.elapsed().as_millis()
        );
        return Err(anyhow!("Failed to fetch UTXOs: {}", response.status()));
    }

    // reading & deserializing the body
    let utxos: Vec<Utxo> = response.json().await?;
    let total = start.elapsed();
    let body_ms = total.saturating_sub(ttfb).as_millis();

    println!(
        "UTXO timings — TTFB: {} ms | Body+JSON: {} ms | TOTAL: {} ms",
        ttfb.as_millis(),
        body_ms,
        total.as_millis()
    );

    println!("Found {} UTXOs for address {}", utxos.len(), address);
    Ok(utxos)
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

// -------- Address & script helpers --------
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

fn dsha256(data: &[u8]) -> [u8; 32] {
    let h1 = Sha256::digest(data);
    let h2 = Sha256::digest(&h1);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h2);
    out
}

// -------- Multi-input tx serialization --------
fn serialize_tx_legacy_multi_in(
    version: i32,
    locktime: u32,
    inputs: &[( [u8;32], u32, u32 )], // (prev_txid_le, vout, sequence)
    outputs:&[(u64, Vec<u8>)],
) -> Vec<u8> {
    let mut tx = Vec::new();
    tx.extend_from_slice(&version.to_le_bytes());

    tx.extend_from_slice(&varint(inputs.len() as u64));
    for (txid_le, vout, sequence) in inputs {
        tx.extend_from_slice(txid_le);
        tx.extend_from_slice(&le4(*vout));
        tx.extend_from_slice(&varint(0)); // empty scriptSig (P2WPKH)
        tx.extend_from_slice(&le4(*sequence));
    }

    tx.extend_from_slice(&varint(outputs.len() as u64));
    for (val, spk) in outputs {
        tx.extend_from_slice(&le8(*val));
        tx.extend_from_slice(&varint(spk.len() as u64));
        tx.extend_from_slice(spk);
    }

    tx.extend_from_slice(&locktime.to_le_bytes());
    tx
}

// segwit serialization with per-input witness [sig+hashtype, pubkey33]
fn serialize_tx_segwit_multi_in(
    version: i32,
    locktime: u32,
    inputs: &[( [u8;32], u32, u32 )], // (prev_txid_le, vout, sequence)
    outputs:&[(u64, Vec<u8>)],
    witnesses:&[(Vec<u8>, Vec<u8>)], // one per input: (sig+hashtype, pubkey33)
) -> Vec<u8> {
    assert_eq!(inputs.len(), witnesses.len(), "witness count must match inputs");

    let mut tx = Vec::new();
    tx.extend_from_slice(&version.to_le_bytes());
    tx.push(0x00); tx.push(0x01); // segwit marker+flag

    tx.extend_from_slice(&varint(inputs.len() as u64));
    for (txid_le, vout, sequence) in inputs {
        tx.extend_from_slice(txid_le);
        tx.extend_from_slice(&le4(*vout));
        tx.extend_from_slice(&varint(0)); // scriptSig len (P2WPKH)
        tx.extend_from_slice(&le4(*sequence));
    }

    tx.extend_from_slice(&varint(outputs.len() as u64));
    for (val, spk) in outputs {
        tx.extend_from_slice(&le8(*val));
        tx.extend_from_slice(&varint(spk.len() as u64));
        tx.extend_from_slice(spk);
    }

    // witness stacks
    for (sig_hashtype, pubkey33) in witnesses {
        tx.extend_from_slice(&varint(2)); // 2 stack items
        tx.extend_from_slice(&varint(sig_hashtype.len() as u64));
        tx.extend_from_slice(sig_hashtype);
        tx.extend_from_slice(&varint(pubkey33.len() as u64));
        tx.extend_from_slice(pubkey33);
    }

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
    let r = enc_int(r32.to_vec());
    let s = enc_int(s32.to_vec());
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

// /// Broadcast transaction to Bitcoin network
async fn broadcast_transaction(raw_tx_hex: &str, mainnet: bool) -> Result<()> {
    let base_url = if mainnet {
        "https://blockstream.info/api"
    } else {
        "https://blockstream.info/testnet/api"
    };
    let url = format!("{}/tx", base_url);
    println!("Broadcasting transaction to: {}", url);

    let client = reqwest::Client::new();
    let response = client.post(&url)
        .header("Content-Type", "text/plain")
        .header("User-Agent", "sigg_gen_agg/0.1.0")
        .body(raw_tx_hex.to_string())
        .send()
        .await?;

    if response.status().is_success() {
        let txid = response.text().await?;
        println!("✅ Transaction broadcasted successfully!");
        println!("TXID: {}", txid);
    } else {
        let error_text = response.text().await?;
        println!("❌ Failed to broadcast transaction: {}", error_text);
        return Err(anyhow!("Broadcast failed: {}", error_text));
    }
    Ok(())
}

/// Broadcast transaction via your local endpoint
// async fn broadcast_transaction(raw_tx_hex: &str, _mainnet: bool) -> Result<()> {
//     // Switched from Blockstream to your local broadcaster.
//     let url = "http://172.16.15.63:7322/api/v1/tx/broadcast";
//     println!("Broadcasting transaction to: {}", url);

//     let client = Client::builder()
//         .timeout(Duration::from_secs(20))
//         .build()?;

//     let response = client
//         .post(url)
//         .header("Content-Type", "text/plain")
//         .header("User-Agent", "sigg_gen_agg/0.1.0")
//         .body(raw_tx_hex.to_string())
//         .send()
//         .await?;

//     let status = response.status();
//     let body = response.text().await?;

//     if status.is_success() {
//         let txid = body.trim();
//         println!("✅ Transaction broadcasted successfully!");
//         println!("TXID: {}", txid);
//         Ok(())
//     } else {
//         println!("❌ Failed to broadcast transaction: {}", body);
//         Err(anyhow!("Broadcast failed: {} ({})", body, status))
//     }
// }


// -------- Fee model & coin selection --------
fn estimate_vbytes_p2wpkh(n_in: usize, n_out: usize) -> usize {
    // Approximation sufficient for selection:
    // ~10 (overhead) + 68*vIn + 31*vOut
    10 + 68 * n_in + 31 * n_out
}

fn dust_limit_p2wpkh() -> u64 {
    // Keeping 546 for simplicity/consistency.
    546
}

fn select_coins_p2wpkh(
    utxos: &[Utxo],
    send_value: u64,
    fee_rate_sat_vb: u64, // sat/vB
) -> Result<(Vec<Utxo>, u64, bool /* change output */)> {
    let mut candidates: Vec<Utxo> = utxos
        .iter()
        .cloned()
        .filter(|u| u.status.confirmed)
        .collect();
    // Smallest-first helps minimize change (swap to largest-first if preferred).
    candidates.sort_by_key(|u| u.value);

    let dust = dust_limit_p2wpkh();

    let mut picked = Vec::<Utxo>::new();
    let mut total: u64 = 0;

    for u in candidates {
        picked.push(u.clone());
        total = total.saturating_add(u.value);

        // Assume change first (2 outputs)
        let mut n_out = 2usize;
        let n_in = picked.len();
        let mut vbytes = estimate_vbytes_p2wpkh(n_in, n_out) as u64;
        let mut fee = vbytes * fee_rate_sat_vb;
        let mut change = total.saturating_sub(send_value).saturating_sub(fee);

        let have_change: bool;
        if change < dust {
            // Fold tiny change into fee (1 output)
            n_out = 1;
            vbytes = estimate_vbytes_p2wpkh(n_in, n_out) as u64;
            fee = vbytes * fee_rate_sat_vb;
            change = total.saturating_sub(send_value).saturating_sub(fee);
            have_change = false;
        } else {
            have_change = true;
        }

        if total >= send_value + fee {
            return Ok((picked, change.max(0), have_change));
        }
    }

    Err(anyhow!(
        "Insufficient funds after fee-aware selection (need {} + fee)",
        send_value
    ))
}

// -------- BIP143 SIGHASH_ALL (multi-input; per-input digest) --------
struct InRef<'a> {
    prev_txid_le: [u8; 32],
    vout: u32,
    prev_value: u64,
    pubkey33: &'a [u8],
    sequence: u32,
}

fn bip143_sighash_all_p2wpkh_multi_for_input(
    version: i32,
    locktime: u32,
    inputs: &[InRef],
    outputs: &[(u64, Vec<u8>)],
    input_index: usize,
) -> [u8; 32] {
    fn dsha256_local(data: &[u8]) -> [u8; 32] {
        let h1 = Sha256::digest(data);
        let h2 = Sha256::digest(&h1);
        let mut out = [0u8; 32];
        out.copy_from_slice(&h2);
        out
    }

    // hashPrevouts
    let mut hpv = Vec::with_capacity(36 * inputs.len());
    for inp in inputs {
        hpv.extend_from_slice(&inp.prev_txid_le);
        hpv.extend_from_slice(&le4(inp.vout));
    }
    let hash_prevouts = dsha256_local(&hpv);

    // hashSequence
    let mut hseq = Vec::with_capacity(4 * inputs.len());
    for inp in inputs {
        hseq.extend_from_slice(&le4(inp.sequence));
    }
    let hash_sequence = dsha256_local(&hseq);

    // hashOutputs
    let mut hout = Vec::new();
    for (val, spk) in outputs {
        hout.extend_from_slice(&le8(*val));
        hout.extend_from_slice(&varint(spk.len() as u64));
        hout.extend_from_slice(spk);
    }
    let hash_outputs = dsha256_local(&hout);

    // scriptCode for this input
    let sc = script_code_p2wpkh_from_pubkey(inputs[input_index].pubkey33);

    // preimage
    let mut pre = Vec::new();
    pre.extend_from_slice(&version.to_le_bytes());
    pre.extend_from_slice(&hash_prevouts);
    pre.extend_from_slice(&hash_sequence);
    pre.extend_from_slice(&inputs[input_index].prev_txid_le);
    pre.extend_from_slice(&le4(inputs[input_index].vout));
    pre.extend_from_slice(&sc);
    pre.extend_from_slice(&le8(inputs[input_index].prev_value));
    pre.extend_from_slice(&le4(inputs[input_index].sequence));
    pre.extend_from_slice(&hash_outputs);
    pre.extend_from_slice(&locktime.to_le_bytes());
    pre.extend_from_slice(&1u32.to_le_bytes()); // SIGHASH_ALL

    dsha256_local(&pre)
}

#[tokio::main]
async fn main() -> Result<()> {
    // ===== Params =====
    let mainnet = false; // false for testnet
    let threshold = 2;
    let shares = 5;
    let secret_hex = "8fe541ac13a36df0ab3c4056d87eada097fa2ab5e97c66a95166bc920ba94e09";
    let a = 7 ;
    let b =7;
    let s = a + b;
    // Targets
    let amount_to_send: u64 = 600; // sats (0.7 BTC example)
    let fee_rate_sat_vb: u64 = 3;        // e.g., 20 sat/vB; adjust to mempool

    // Derive sender pubkey and address from private key
    let secp = Secp256k1::new();
    let sk = SecretKey::from_slice(&hex_decode(secret_hex)?)?;
    let pubkey = PublicKey::from_secret_key(&secp, &sk);
    let pubkey33 = pubkey.serialize();

    // Derive P2WPKH address from pubkey
    let sender_address = p2wpkh_from_pubkey(&pubkey33, mainnet)?;
    println!("Sender P2WPKH address: {}", sender_address);

    // Fetch UTXOs for the sender address
    let utxos = fetch_utxos(&sender_address, mainnet).await?;

    // Show all available UTXOs
    println!("\nAvailable UTXOs:");
    for (i, utxo) in utxos.iter().enumerate() {
        if utxo.status.confirmed {
            println!("  {}: txid={}, vout={}, value={} sats", i, utxo.txid, utxo.vout, utxo.value);
        }
    }

    // ---- Fee-aware multi-input selection ----
    let (selected, change, have_change) = select_coins_p2wpkh(&utxos, amount_to_send, fee_rate_sat_vb)?;
    println!("\nSelected {} UTXOs (fee-aware).", selected.len());
    for (i, u) in selected.iter().enumerate() {
        println!("  {}: txid={}, vout={}, value={} sats", i, u.txid, u.vout, u.value);
    }

    // Build outputs: recipient + optional change back to our P2WPKH
    let recipient_addr = "mvDG5Ywb1Z4B6pFsxLK4WpboMBqUpNFQnD";
    let recipient_spk = spk_from_address(recipient_addr, mainnet)?;
    let sender_prog20 = hash160(&pubkey33);
    let change_spk = script_pubkey_p2wpkh(&sender_prog20);

    let mut outputs: Vec<(u64, Vec<u8>)> = vec![(amount_to_send, recipient_spk)];
    if have_change {
        if change < dust_limit_p2wpkh() {
            println!("(Guard) change {} is dust; folding into fee.", change);
        } else {
            outputs.push((change, change_spk));
        }
    }

    // Common tx fields
    let version: i32 = 2;
    let locktime: u32 = 0;
    let sequence: u32 = 0xFFFF_FFFF;

    // Prepare multi-input references/serialization tuples
    let mut inputs_ref = Vec::<InRef>::new();
    let mut inputs_ser = Vec::<([u8;32], u32, u32)>::new();
    for u in &selected {
        let txid_le = hex_rev32(&u.txid)?;
        inputs_ref.push(InRef {
            prev_txid_le: txid_le,
            vout: u.vout,
            prev_value: u.value,
            pubkey33: &pubkey33,
            sequence,
        });
        inputs_ser.push((txid_le, u.vout, sequence));
    }

    // For EACH input, compute sighash, do toy partial-sign -> aggregate -> DER+hashtype
    let mut witnesses = Vec::<(Vec<u8>, Vec<u8>)>::new();
    for idx in 0..selected.len() {
        let sighash = bip143_sighash_all_p2wpkh_multi_for_input(
            version, locktime, &inputs_ref, &outputs, idx
        );
        let sighash_hex = hex_encode(sighash);

        let partials = generate_partial_signatures(secret_hex, &sighash_hex, threshold, shares)?;
        let used = &partials[..(threshold + 1)];
        let mut recs = Vec::new();
        for (_, sig) in used {
            let recid = RecoveryId::from_i32(sig[64] as i32)?;
            let rsig = RecoverableSignature::from_compact(&sig[0..64], recid)?;
            recs.push(rsig);
        }
        let full = Aggregator { threshold }.aggregate(recs)?;
        let (_rid, comp) = full.serialize_compact();

        // Low-s already enforced in aggregate(); re-encode DER
        let mut r32 = [0u8; 32];
        let mut s32 = [0u8; 32];
        r32.copy_from_slice(&comp[0..32]);
        s32.copy_from_slice(&comp[32..64]);
        let mut der = der_encode_rs(&r32, &s32);
        der.push(0x01); // SIGHASH_ALL

        witnesses.push((der, pubkey33.to_vec()));
    }

    // Serialize final tx
    let tx_bytes = serialize_tx_segwit_multi_in(version, locktime, &inputs_ser, &outputs, &witnesses);
    // let raw_hex = "02000000010e493fd70a7921d1f1e3ad451856424a828082b618b805387c6c7be020fe622c010000006a473044022024653eac434488002cc06bbfb7f10fe18991e35f9fe4302dbea6d2353dc0ab1c0220608551a177b052076eb3eada327f642bb2b39994689cff11d324547878cf3e690121028e7eecc542c0fd18e8d4f8f0448ef07cacfacdf94e6b705ffcc2d012516c0b81feffffff028f030000000000001976a914ab4e23bc7ef869747318a2fa2c289f571381f96388ac44a30200000000001976a914ccc38cbb4fa4b68a50c0223f1f9d5c94ffb3f92588ac00000000";
    let raw_hex = hex_encode(&tx_bytes);

    println!("\nRaw TX (segwit, multi-input): {}", raw_hex);

    // txid = dsha256(legac y-serialized)
    let legacy = serialize_tx_legacy_multi_in(version, locktime, &inputs_ser, &outputs);
    let mut txid_be = dsha256(&legacy);
    txid_be.reverse();
    println!("TXID: {}", hex_encode(txid_be));

    // wtxid = dsha256(segwit-serialized)
    let mut wtxid_be = dsha256(&tx_bytes);
    wtxid_be.reverse();
    println!("wTXID: {}", hex_encode(wtxid_be));

    // Broadcast
    broadcast_transaction(&raw_hex, mainnet).await?;
    Ok(())
}


