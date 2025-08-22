use anyhow::{Result, anyhow};
use bitcoin::secp256k1::{Keypair, Message, Secp256k1, XOnlyPublicKey as SecpXOnly};
use bitcoin::{
    Amount, Network, OutPoint, ScriptBuf, Sequence, Transaction, TxIn, TxOut, Txid,
    absolute::LockTime,
    address::Address,
    consensus::Encodable,
    network::NetworkKind,
    opcodes,
    script::Builder,
    sighash::{Prevouts, SighashCache, TapSighashType},
    taproot::{ControlBlock, LeafVersion, TapLeafHash, TaprootBuilder, TaprootSpendInfo},
    transaction::Version,
};
use rand::{RngCore, thread_rng};
use std::str::FromStr;

fn wif_to_keypair(wif: &str) -> Result<Keypair> {
    let pk = bitcoin::PrivateKey::from_wif(wif)?;
    // In 0.32, PrivateKey.network is NetworkKind
    if pk.network != NetworkKind::Test {
        return Err(anyhow!("use TESTNET WIFs"));
    }
    let secp = Secp256k1::new();
    Ok(Keypair::from_secret_key(&secp, &pk.inner))
}

fn xonly_bytes(kp: &Keypair) -> [u8; 32] {
    let (x, _par) = SecpXOnly::from_keypair(kp);
    x.serialize()
}

fn main() -> Result<()> {
    // ===== EDIT THESE =====
    const USER_WIF: &str = "cScjg3oChv5iK4xuxUc8n4nGMQBTouNtmbhsQF7qjFcahyLjGZ13";
    const NETW_WIF: &str = "cSQR4rCmfeUrwFu6apsMXY3T9jeYYmB16AKZ1dz5zoGRpdocB1P3";

    // UTXO you funded to the printed tb1p... address
    const PREV_TXID_HEX: &str = "a93574f08840dd8437539dcb17cc222c51531a0712478d95d520584df3f5ab35";
    const VOUT: u32 = 2;
    const IN_VALUE_SATS: u64 = 4000;

    // Destination + amounts
    const RECIPIENT: &str = "tb1q2nd0utgnrseanclhq2tr7hqhqtuc389mmjm2fs";
    const SEND_VALUE_SATS: u64 = 3800;
    // ======================

    if SEND_VALUE_SATS >= IN_VALUE_SATS {
        return Err(anyhow!("fee must be > 0"));
    }

    let secp = Secp256k1::new();

    // 1) Two keypairs (user + “network”)
    let user_kp = wif_to_keypair(USER_WIF)?;
    let netw_kp = wif_to_keypair(NETW_WIF)?;

    let ux = xonly_bytes(&user_kp);
    let nx = xonly_bytes(&netw_kp);

    // 2) Tapscript 2-of-2: [U] CHECKSIG [N] CHECKSIGADD 2 EQUAL
    let tapscript: ScriptBuf = Builder::new()
        .push_slice(&ux)
        .push_opcode(opcodes::all::OP_CHECKSIG)
        .push_slice(&nx)
        .push_opcode(opcodes::all::OP_CHECKSIGADD)
        .push_int(2)
        .push_opcode(opcodes::all::OP_EQUAL)
        .into_script();

    // 3) Finalize Taproot with script path only.
    // Use user's full pubkey (converted) as internal key (arbitrary here).
    let user_full = bitcoin::secp256k1::PublicKey::from_keypair(&user_kp);
    let internal = bitcoin::key::XOnlyPublicKey::from(user_full);

    let spend_info: TaprootSpendInfo = TaprootBuilder::new()
        .add_leaf(0, tapscript.clone())
        .expect("add leaf")
        .finalize(&secp, internal)
        .expect("finalize");

    let output_key = spend_info.output_key();
    let addr = Address::p2tr_tweaked(output_key, Network::Testnet);
    println!("Fund this Taproot address first: {}", addr); // <-- address printed here

    // 4) Build spending tx (1-in, 1-out for demo)
    let prev = OutPoint {
        txid: Txid::from_str(PREV_TXID_HEX)?,
        vout: VOUT,
    };

    let recipient_addr = Address::from_str(RECIPIENT)?.require_network(Network::Testnet)?; // fix NetworkUnchecked
    let out = TxOut {
        value: Amount::from_sat(SEND_VALUE_SATS),
        script_pubkey: recipient_addr.script_pubkey(),
    };

    let mut tx = Transaction {
        version: Version(2),
        lock_time: LockTime::ZERO,
        input: vec![TxIn {
            previous_output: prev,
            script_sig: ScriptBuf::new(),
            sequence: Sequence::MAX,
            witness: bitcoin::Witness::new(),
        }],
        output: vec![out],
    };

    // 5) BIP341 Tapscript sighash
    let prev_txout = TxOut {
        value: Amount::from_sat(IN_VALUE_SATS),
        script_pubkey: addr.script_pubkey(),
    };
    let leaf_hash = TapLeafHash::from_script(&tapscript, LeafVersion::TapScript);

    let mut cache = SighashCache::new(&tx);
    let sighash = cache.taproot_script_spend_signature_hash(
        0,
        &Prevouts::All(&[prev_txout]),
        leaf_hash,
        TapSighashType::Default,
    )?;
    let msg = Message::from_digest_slice(sighash.as_ref())?;

    // 6) Sign with BOTH keys (Schnorr). 0.29.x wants a 32B aux rand, not an RNG handle.
    let mut aux_user = [0u8; 32];
    let mut aux_netw = [0u8; 32];
    thread_rng().fill_bytes(&mut aux_user);
    thread_rng().fill_bytes(&mut aux_netw);

    let sig_user = secp.sign_schnorr_with_aux_rand(&msg, &user_kp, &aux_user);
    let sig_netw = secp.sign_schnorr_with_aux_rand(&msg, &netw_kp, &aux_netw);

    // 7) Control block for this leaf
    let cb: ControlBlock = spend_info
        .control_block(&(tapscript.clone(), LeafVersion::TapScript))
        .ok_or_else(|| anyhow!("control block not found for tapscript"))?;

    // 8) Witness: [sig_user, sig_netw, tapscript, control_block]
    tx.input[0].witness.push(sig_netw.as_ref().to_vec());
    tx.input[0].witness.push(sig_user.as_ref().to_vec());
    tx.input[0].witness.push(tapscript.into_bytes());
    tx.input[0].witness.push(cb.serialize());

    // 9) Serialize + IDs
    let mut raw = Vec::new();
    tx.consensus_encode(&mut raw)?;
    println!("Raw TX: {}", hex::encode(&raw));
    println!("TXID : {}", tx.compute_txid());
    println!("wTXID: {}", tx.compute_wtxid());

    Ok(())
}
