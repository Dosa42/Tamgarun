/*
UAGL ─ uaglbr.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Embedded UAGL Braille Latin source loader — a faithful port of the
//! `_UAGLBR_*` constants and `_uaglbr_canonical_json`,
//! `_uaglbr_validate_digest`, `_uaglbr_unpack_bitmap`, `decode_uaglbr_bytes`,
//! `_canonical_uagl_source_name`, and `load_uagl_source`.
//!
//! `decode_uaglbr_bytes` validates an *untrusted* container end to end, so
//! the metadata is parsed generically (`serde_json::Value`) rather than
//! directly into a fixed-shape struct: several of the original's checks
//! (the canonical-JSON byte comparison, the int/bool type checks) only
//! make sense — and only match Python's `json.loads` type distinctions —
//! if a field can still be observed as "the wrong JSON type" at the point
//! it's examined, exactly as the Python `dict` produced by `json.loads`
//! would allow.

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use once_cell::sync::Lazy;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::Path;

const UAGLBR_MAGIC: &[u8] = b"UAGL-BRAILLE-LATIN/1\n";

/// Whether `data` starts with the `.uaglbr` container magic. Exposed so
/// `assemble_uagl_bytes` (the Rust equivalent of the Python
/// `assemble_uagl` overload that accepts `bytes`) can branch the same way
/// the original's `isinstance(uagl_src, bytes)` arm does.
pub fn has_uaglbr_magic(data: &[u8]) -> bool {
    data.starts_with(UAGLBR_MAGIC)
}
const UAGLBR_FORMAT: &str = "UAGL-BRAILLE-LATIN";
const UAGLBR_VERSION: i64 = 1;
const UAGLBR_SCHEMA: &[&str] = &[
    "bitmap_b64",
    "char_count",
    "encoding",
    "format",
    "payload_sha256",
    "payload_size",
    "source_sha256",
    "source_size",
    "target_count",
    "version",
];

const LOWER_PATTERNS: &[(char, u32)] = &[
    ('a', 0x01), ('b', 0x03), ('c', 0x09), ('d', 0x19), ('e', 0x11),
    ('f', 0x0B), ('g', 0x1B), ('h', 0x13), ('i', 0x0A), ('j', 0x1A),
    ('k', 0x05), ('l', 0x07), ('m', 0x0D), ('n', 0x1D), ('o', 0x15),
    ('p', 0x0F), ('q', 0x1F), ('r', 0x17), ('s', 0x0E), ('t', 0x1E),
    ('u', 0x25), ('v', 0x27), ('w', 0x3A), ('x', 0x2D), ('y', 0x3D),
    ('z', 0x35),
];

const DIGIT_TO_LETTER: &[(char, char)] = &[
    ('1', 'a'), ('2', 'b'), ('3', 'c'), ('4', 'd'), ('5', 'e'),
    ('6', 'f'), ('7', 'g'), ('8', 'h'), ('9', 'i'), ('0', 'j'),
];

static ENCODE_MAP: Lazy<HashMap<char, char>> = Lazy::new(|| {
    let mut m = HashMap::new();
    for &(letter, pattern) in LOWER_PATTERNS {
        m.insert(letter, char::from_u32(0x2800 + pattern).unwrap());
        m.insert(
            letter.to_ascii_uppercase(),
            char::from_u32(0x2800 + pattern + 0x40).unwrap(),
        );
    }
    for &(digit, letter) in DIGIT_TO_LETTER {
        let pattern = LOWER_PATTERNS.iter().find(|&&(l, _)| l == letter).unwrap().1;
        m.insert(digit, char::from_u32(0x2800 + pattern + 0x80).unwrap());
    }
    m
});

static DECODE_MAP: Lazy<HashMap<char, char>> =
    Lazy::new(|| ENCODE_MAP.iter().map(|(&src, &enc)| (enc, src)).collect());

fn sha256_hex(data: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher
        .finalize()
        .iter()
        .map(|b| format!("{:02x}", b))
        .collect()
}

fn canonical_json_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if (c as u32) > 0x7E => {
                let cp = c as u32;
                if cp > 0xFFFF {
                    let cp2 = cp - 0x10000;
                    let hi = 0xD800 + (cp2 >> 10);
                    let lo = 0xDC00 + (cp2 & 0x3FF);
                    out.push_str(&format!("\\u{:04x}\\u{:04x}", hi, lo));
                } else {
                    out.push_str(&format!("\\u{:04x}", cp));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn canonical_json_number(n: &serde_json::Number) -> String {
    if let Some(i) = n.as_i64() {
        return i.to_string();
    }
    if let Some(u) = n.as_u64() {
        return u.to_string();
    }
    if let Some(f) = n.as_f64() {
        return format!("{}", f);
    }
    n.to_string()
}

/// Re-serialize a generic JSON value exactly the way Python's
/// `json.dumps(doc, ensure_ascii=True, sort_keys=True, separators=(",",":"))`
/// would. `serde_json::Map` (the `Value::Object` backing store) is a
/// `BTreeMap` by default (no `preserve_order` feature enabled in this
/// crate), so iterating it already yields keys in sorted order — matching
/// `sort_keys=True` for free.
fn canonical_json_value(v: &serde_json::Value) -> String {
    match v {
        serde_json::Value::Null => "null".to_string(),
        serde_json::Value::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        serde_json::Value::Number(n) => canonical_json_number(n),
        serde_json::Value::String(s) => canonical_json_string(s),
        serde_json::Value::Array(arr) => {
            let items: Vec<String> = arr.iter().map(canonical_json_value).collect();
            format!("[{}]", items.join(","))
        }
        serde_json::Value::Object(map) => {
            let items: Vec<String> = map
                .iter()
                .map(|(k, v)| format!("{}:{}", canonical_json_string(k), canonical_json_value(v)))
                .collect();
            format!("{{{}}}", items.join(","))
        }
    }
}

/// Parse the way Python's permissive `int(s, 16)` would for a digest
/// format check: optional surrounding whitespace, optional sign, optional
/// `0x`/`0X` prefix, then one or more hex digits and nothing else.
fn python_int_base16_parses(s: &str) -> bool {
    let t = s.trim();
    let t = t.strip_prefix('-').or_else(|| t.strip_prefix('+')).unwrap_or(t);
    let t = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")).unwrap_or(t);
    !t.is_empty() && t.chars().all(|c| c.is_ascii_hexdigit())
}

fn validate_digest(metadata: &serde_json::Value, key: &str) -> Result<(), String> {
    let value = metadata.get(key).and_then(|v| v.as_str());
    let value = match value {
        Some(v) if v.chars().count() == 64 => v,
        _ => return Err(format!("invalid UAGL Braille {}", key)),
    };
    if !python_int_base16_parses(value) {
        return Err(format!("invalid UAGL Braille {}", key));
    }
    if value != value.to_lowercase() {
        return Err(format!("non-canonical UAGL Braille {}", key));
    }
    Ok(())
}

fn unpack_bitmap(bitmap: &[u8], char_count: i64) -> Result<Vec<bool>, String> {
    let expected = (char_count + 7) / 8;
    if bitmap.len() as i64 != expected {
        return Err(format!(
            "UAGL Braille bitmap length mismatch: expected {}, got {}",
            expected,
            bitmap.len()
        ));
    }
    if char_count != 0 && char_count % 8 != 0 {
        let used = (1u32 << (char_count % 8)) - 1;
        let last = *bitmap.last().unwrap() as u32;
        if last & (!used & 0xFF) != 0 {
            return Err("UAGL Braille bitmap tail bits are non-zero".to_string());
        }
    }
    Ok((0..char_count)
        .map(|index| {
            let byte = bitmap[(index / 8) as usize] as u32;
            (byte & (1 << (index % 8))) != 0
        })
        .collect())
}

fn nonneg_int(metadata: &serde_json::Value, key: &str) -> Result<i64, String> {
    match metadata.get(key).and_then(|v| v.as_i64()) {
        Some(n) if n >= 0 => Ok(n),
        _ => Err(format!("invalid UAGL Braille {}", key)),
    }
}

/// Strictly restore canonical UAGL source bytes from one .uaglbr container.
pub fn decode_uaglbr_bytes(container: &[u8]) -> Result<Vec<u8>, String> {
    if !container.starts_with(UAGLBR_MAGIC) {
        return Err("invalid UAGL Braille container magic".to_string());
    }
    let remainder = &container[UAGLBR_MAGIC.len()..];
    let split_at = remainder
        .iter()
        .position(|&b| b == b'\n')
        .ok_or_else(|| "UAGL Braille metadata line is missing".to_string())?;
    let metadata_line = &remainder[..split_at];
    let payload = &remainder[split_at + 1..];

    let metadata_str = std::str::from_utf8(metadata_line)
        .ok()
        .filter(|s| s.is_ascii())
        .ok_or_else(|| "invalid UAGL Braille metadata".to_string())?;
    let metadata: serde_json::Value =
        serde_json::from_str(metadata_str).map_err(|_| "invalid UAGL Braille metadata".to_string())?;
    let obj = metadata
        .as_object()
        .ok_or_else(|| "UAGL Braille metadata must be an object".to_string())?;

    let mut keys: Vec<&str> = obj.keys().map(|k| k.as_str()).collect();
    keys.sort_unstable();
    let mut schema_sorted: Vec<&str> = UAGLBR_SCHEMA.to_vec();
    schema_sorted.sort_unstable();
    if keys != schema_sorted {
        return Err("UAGL Braille metadata schema mismatch".to_string());
    }

    if metadata.get("format").and_then(|v| v.as_str()) != Some(UAGLBR_FORMAT)
        || metadata.get("version").and_then(|v| v.as_f64()) != Some(UAGLBR_VERSION as f64)
    {
        return Err("unsupported UAGL Braille format or version".to_string());
    }
    if metadata.get("encoding").and_then(|v| v.as_str()) != Some("utf-8") {
        return Err("unsupported UAGL Braille source encoding".to_string());
    }
    if metadata_line != canonical_json_value(&metadata).as_bytes() {
        return Err("UAGL Braille metadata is not canonical".to_string());
    }

    let char_count = nonneg_int(&metadata, "char_count")?;
    let payload_size = nonneg_int(&metadata, "payload_size")?;
    let source_size = nonneg_int(&metadata, "source_size")?;
    let target_count = nonneg_int(&metadata, "target_count")?;
    if target_count > char_count {
        return Err("UAGL Braille target count exceeds character count".to_string());
    }
    validate_digest(&metadata, "payload_sha256")?;
    validate_digest(&metadata, "source_sha256")?;
    let payload_sha256 = metadata.get("payload_sha256").and_then(|v| v.as_str()).unwrap();
    let source_sha256 = metadata.get("source_sha256").and_then(|v| v.as_str()).unwrap();

    if metadata.get("bitmap_b64").and_then(|v| v.as_str()).is_none() {
        return Err("invalid UAGL Braille bitmap base64".to_string());
    }
    let bitmap_b64 = metadata.get("bitmap_b64").and_then(|v| v.as_str()).unwrap();

    if payload.len() as i64 != payload_size {
        return Err("UAGL Braille payload size mismatch".to_string());
    }
    if sha256_hex(payload) != payload_sha256 {
        return Err("UAGL Braille payload SHA-256 mismatch".to_string());
    }
    let payload_text =
        std::str::from_utf8(payload).map_err(|_| "UAGL Braille payload is not valid UTF-8".to_string())?;
    if payload_text.chars().count() as i64 != char_count {
        return Err("UAGL Braille character count mismatch".to_string());
    }

    let bitmap = B64
        .decode(bitmap_b64)
        .map_err(|_| "invalid UAGL Braille bitmap base64".to_string())?;
    if B64.encode(&bitmap) != bitmap_b64 {
        return Err("UAGL Braille bitmap base64 is not canonical".to_string());
    }
    let flags = unpack_bitmap(&bitmap, payload_text.chars().count() as i64)?;
    if flags.iter().filter(|&&b| b).count() as i64 != target_count {
        return Err("UAGL Braille target count mismatch".to_string());
    }

    let mut restored = String::new();
    for (index, (ch, marked)) in payload_text.chars().zip(flags.iter()).enumerate() {
        if !marked {
            restored.push(ch);
            continue;
        }
        match DECODE_MAP.get(&ch) {
            Some(&source_char) => restored.push(source_char),
            None => return Err(format!("invalid UAGL Braille cell at marked position {}", index)),
        }
    }
    let source = restored.into_bytes();
    if source.len() as i64 != source_size {
        return Err("UAGL Braille restored source size mismatch".to_string());
    }
    if sha256_hex(&source) != source_sha256 {
        return Err("UAGL Braille restored source SHA-256 mismatch".to_string());
    }
    Ok(source)
}

fn canonical_uagl_source_name(path: &Path, was_uaglbr: bool) -> String {
    let name = path
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default();
    if !was_uaglbr {
        return name;
    }
    let name = name.strip_suffix(".uaglbr").unwrap_or(&name).to_string();
    if name.ends_with(".uagl") {
        name
    } else {
        format!("{}.uagl", name)
    }
}

/// Load raw .uagl or auto-detect and decode canonical .uaglbr bytes.
/// Returns (source_text, canonical_name, was_uaglbr).
pub fn load_uagl_source(src_path: &str) -> Result<(String, String, bool), String> {
    let path = Path::new(src_path);
    let raw = std::fs::read(path).map_err(|e| e.to_string())?;
    let has_magic = raw.starts_with(UAGLBR_MAGIC);
    let file_name = path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
    if file_name.ends_with(".uaglbr") && !has_magic {
        return Err("invalid UAGL Braille container magic".to_string());
    }
    let was_uaglbr = has_magic;
    let source_bytes = if was_uaglbr {
        decode_uaglbr_bytes(&raw)?
    } else {
        raw
    };
    let source_text = if was_uaglbr {
        String::from_utf8(source_bytes).map_err(|e| e.to_string())?
    } else {
        String::from_utf8_lossy(&source_bytes).to_string()
    };
    Ok((source_text, canonical_uagl_source_name(path, was_uaglbr), was_uaglbr))
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ uaglbr.rs ◇
║  kapsam ─ 14000 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9c4aedabf7f02bafadc90b945c1cc402239ad167e47ca0d67603291058154bda74008676e35a66d717e8348bd211c8e8c04c34bf221d301d331afa26d53db90f
║
║  49893ffaab6e9ada74cdb91c2f8ca9e02e4d5f8282db657ffc36ee06b0cd75c95e1c4303ab795f783abc6057848afab98e57b773736c3df5bb6e8751b83d43fd
║  ca9ad465d6c76f27ec24f7f71f7998f8ac7d528decb7346f73fc23e36dc903c99610d5113e928ec373c378eac6e0f2e28464f07d2b2ccf4ec4f19171c29fbb39
║  08a1e6df4602f9beff2987d75bdc2b2cb500d75b3110bbeb90c3f4183310b15e9cbb21556ba07fccf3e160316aa7acba1b3ab7d2487ef67d85958f7686028d84
║  426ea1ec5567f3952098c632282abf99f87ee9e4bdf98fbdb819ead9f8bf68770fcbfc32877c8a027ddc283495419575b88af264fa3fbbf2ae413eefc3ceb7c6
║  a774852d64ea610d0a9b811c4a0a0f2bc4ba869daaecd811fb2cfd69084393ceccbf4817f585adec9bc91708b517a034c89e70a33b70509f37bd58b9c2fd186c
║  ff5119ad4bd147f881e7d9a1f594f2b67d3faaa50d50039d9efae3f126105d336f3bcabd17258fe4520fa2dce5dc9b7e713bdeb29593e4671d17dbbc8f4346ab
║  0d043a623edc19fc7e73484b9deb48418d29bcd985c0e7949f4cb6995c9eb24fda0f3484636b4d2a0bc6138df75bb49fa5941f2f5486fd6a6880e305597cdf20
║  f9207f1fde0564d2275d565f28b6662670455d1d2eb98fcd669b7ef77b2f468aea8dadd3b6e37e283d540830e4e39bb40b42151ac09880f2a86168c7ece8ce81
║  9ac38b5665c51ce68e3ea7457904e9292b52222a58aaa9ce0df867ab5cc5d100f4335c3600118248b5198010aa2078207f3becda1e4eab75f5ac3d53ffdeed07
║  b188320280f4620b02ccd29e37f990a23f9f3555e923a6a5f3e99ac5865c4b3cd486d5b17234c7374b95fdd3cdb2a960d9c7c7e5e8d616e09c8a4cc48e370ba6
║  c455621ea271a0d76bbbfc8986429dcc1d3800611b7d8ca5a98faca52135f629e61897a99c1be37423e2743b37ddd1f866976db32e28363aeeeca10d94039330
║  7034c19a486020f574efba805eb8e9dbbec47a53b52bda84a9477d54a31d0c49769147bbd7cfca45efb01a1c0bb887da493bf936b498fa8043a287433372bcb7
║  88004850ca94ea401b4fdf261774fe65ba6b3e9a4471a4161d17abe0f6fc57808e4276978684ac99e9e931bac5aff2b2e170925173384906b47c047388108699
║  cc114d898ae426bd69833b71a9c23064e7b491e0da4f73904f0b0efaa01d62e2412950549a3a7a727726aaea414351d8373c4514498b011f2a1b4015ba4f74f5
║  a602e70c174aab6b3617e408bbee889e176155f3b56679e796a3325cbb29692c2ce0007c67ffda6fb9e2d5be3d4a82f6fa021d4feb7c2475fa7000352bbc4250
║  dbf7f537430f957096cf7bc0596d698b96d56ea4dbee75287389c915ef0d5aba42db741b5941c65e6bb6b4b45a7cb4ad1d812f058a6d51d5fffecbc4a55553a3
║  a2637890315a333e99472e57a282f8912837a20d1e003b43852581166fda693472d742b028df00a323b25331967369fc9c784c3e5e98eda2079ec5a5fe888a0b
║  1b861374d60cbc0697d6d58bc210f2ae9d225876762528a9dc4886eed69921a484323e600cd725d59b75cd769f4dd45fef5fbdb81033bba2cd326a02750fcf62
║  b1d98b103bc1328c62a7f542ff5968847613314f86261512aef81f3ff371567fa7197b9d133fec78bea1d777ef726dcc46edfdf7c6ef4f3589af64b2b7eb3eb3
║  07b60c6ef5cc8bd2e835009c84cde8f188350989314d5e0e279f81012fa36f8a9786276f0adc3e52c9b5a39ca45afecec32ed22cc620bac6af5432f5ebadee87
║  efc0e800183a51f18834256a58e9f9faac6325b59607d664daab15b610b4955892fee19f62c6f49d5bdf4fb4719a2845fc17af27e42e6471fb56f8354085ecbe
║  383fd7de29d3f51ada65c555162e760a978efbca7262c475f01cb730127ffa78213506a47f30cb3080ed634ff16a53316757220b7c015d8b43618a323ced36b4
║  9b809d2fc51a332aba973a205377955da8b8434d383d211e8e31c8b30bd3b885afc9b00d8c2a9c3c8224baf87f6577a8629b5ea6898a314f811358199fe04218
║  9d6de01e29391c9c0a701663c2a5ad7512efc0f40a26df12656170774c69c7a273d80caba246a91b6ece2da0063a3ddf8e4eeaa0b40a0f2f12db9fc8fee9245d
║  30326cbf192fd8ddb2ece1c7b67b9f57ff8217c0e0726b3e39e0d1ec6ccf8dfd35bb813ccb84fe2e06f15af2e9efcff0d1ae4cf6ce4486e5c2645365b15c2139
║  d2ed0ec70dd6e2e59155aebf56e2d1bf8cc1c75beb48fd22329bf21c35b7354b9ecdb46fec6451ee584ba6d4e37e62d4ef66f04bc1713b8d8492ca5a0d4c2405
║  04f5bb86fb8430a8ae14baa88ebacaf8159eb7114d2756781fba11643c40bb466ff6cafcb82acce07fe0d85e1b85a821445673cd1847c8016606a2e1a7c6b859
║  7245aa578138994ab24dfac860ea18f9d67359d3f91c1d76752eeb6516d5fd833d02d85ff015df3c5b0562003739326ce0c2e080725ae786c597674f99e1028a
║  a588b71395dc522466b8b7956334eb2f0350e5312c7a3aed38bd8be924140994e1f23f6de6f778ef341e02bccec95646f33ca659f27e3aff772e3327279473d6
║  08fc7ee432c892aec8b80b822d60d0185b09ec3ac82b9a3607a3f80e846c6f30ae05a5491226fa00247b93daba0f6a83ca0cdee60c4a1d25c3297f06bab567b5
║  55217380143c7ac2d34078f5d1d2234715eb3ceb010f999610e703823b0a9e657772397989b9f004f6dbe5be4ea458f12aac436485f6dd6af90102c5ce627e8f
║  1e5a22efb4ccb7d1a75bc7349d53d5c575d7a99923c38ce7eff7a26224ac9c758dcecd96d84cb3062d3052a9d7b3c3c59ff2177194f9b64d95d8c002614b1483
║  e4a38e3cdb35598fd80ffc02b252475dfdd9c4bac0cf3a2baab7baf2cd0f5328c9d423be96f1444d14155834084e2ac55345f6f3a0fc7af6be9e01d5385e71fe
║  58a430ffb302226c59ae7231ecebf6c85a774136d9ed2a707e7fc2e395d2cc6bba5c090963f37ce07b02c2ebaced1f59f62306da7a6633574ad5be1304a65fe4
║  53c057d15c4a506d16ca3ab070ba58205e668a66980befed7879263bca478eebabb6688771d97a8eee529df36170d89a79789c197408c9c9b49affa9ea502d8a
║  8dc9012eb8d973f6da728e43be93306d199d0be3e9cd31aac0ba1bf21058165e6aeecb0ff7dacb85211cadf60e14c8dfc2a47a6ed49e5c06767341b2974effd9
║  9b623fad5fd9d6b5818d9afd08ff5b652d2cdf1da5aae02d755a577d1f950da63194737a3d8a45ea0ab5ef3b569feacb27cf56c6b4f0811f92a32014cedaa108
║  7c237f5c9668e2da0a22ae72694df72e01f5c3987d97b1847fda2422099551fcc41d4da482e17b20da22d22645aa8e20aed236a9121c7675db41a160dd63c2e1
║  95f165f37977de8b5f78f26eca21e025437ed00ba618223bf7e11b8808cd967bd348b33735c82e230b63051244bf872d397ad0a75750bbc26752d945a65796d3
║  45dd5063f6589c3a4e3422105dde5b739ba0e8f7e614850b209318ab441a70a351f06a7060119d15fc4ec9081ce22c8a72d3606b2dab75574d65b56249704e63
║  f82fd49e7d210dff5234bfe9d57b94f1a85a15c7788c9a55cafc4ee70d768ff9597262876c5d12e8f3d8f0ebb176677c150d278b2af5574be6afeb58bd7374ec
║  b5ab8ec2f2f7da946a395e3c8946e17d10bd061d66e4f70c3c88b34b85450bbb52ce65379b45f8f562a3ddf6d635af39e788b09ea54cba074a5c62f939a4cb8e
║  4fe57be7f619d35bcfaf69efab736954636bc90d9d6baadc3ef96c12b2d137dfd3de72bb4819831df2570210f0d84c3c9f30066522eb7765ee79d8e22c506545
║  e885f0070667e4ad5139761107fb5df6708793dfe2691609b8348c8ae6ba85135c4bc1b715ea35fb3ff1f4d840a6cf27550b9251993860b9ce09a781d6497c32
║  79fe0254fca7c022b569a7971a023cb10525b0614abb5f3d48371b46e3b00a707415a2676f2f832515ba74431b276a027f4d2fe319c99731ba42a5821aaed7d3
║  3e087af89e983f2df68cdd7ee2977ec1b35b69897b56dab74b4412191ab42a94950ed6036234ca861a474bd687e9ae04faa5b6eed22d1c777a22763bdd7c80aa
║  2ce099686f9d9794c68e3f1dc8d9df158f841591c5ee6961d2faecd01c9f19aa940d4d4ef419219217e6c1999cda214a5e6465208ff107b3e2356ee9ec52bc5c
║  d9af25ea3771536588ed3737a3a204c519560980715529cbf32b133ad3ee4cc7b993b18944e37ce76fc9265a2d5959ade62ed4290bafc02b3f8eb50acbea586c
║  5665154d5fd805ad4cfb6d3daae391b7b2f886785744e923e82192dcc67ba38f37113557eb6acf2d7295cc214ec9c7339a9493a06d3053e1add07ad867d997f2
║  869d8be4edf521cd08f1d7bfd8e3c1885b8bbd7f8033a4887324e9d7e757690d236e1574d11909535e1663a1d899ac2590b5a3c34c9a7ba3fdfa330b5b849203
║  952c6e33a43bba17af08997fb83dfad159a05f746fd6f5b02a17a92ce3b64c457e7ae9b1136fe3ef44ebc24f3d2e50aa2e5439afa4d2c35fbadc1f6e32f940ee
║  254f116885ea6e4e7d1b886dcf6bdf69aaf9a428416adf637ab1e8c78208031d252358785c656ac0aa453497a9a968cacbe6794d5b289334f33876ef8763a980
║  643ed0c35d4c20459eb68bfbf4f266477ceae595f9dd2002f2e548f5cd6e991fab7888000ae1d97d04a1b94f98d7e32ef7cd108f6994225cbdcd838519a38637
║  d4bda383358813bd37c9b2692473709a440bb0f275df31dcec546f5990bdf3ac4ea2fdf92e6a176c70c426a3f46dd031376ef74ea7a040777b576a8e267bd78d
║  5035ffa1b1529f5d9bf0ba581034bc85696da12bc9b721998866adffbb648222e464f1f0260959f0806714fb3abfb4a5e972a680ba7adc4ca987a941ec2b3810
║  ed670ed675e509fa872e1305c430dfd51864d27fc709835feb017ddce45bb8753178a63a54f87b35cee49d97adc369da00f28d7b32f6c4884f04b2e2e18cbb00
║  b26c430de98c14786263801b92f30c9d0fb7f127b3b044526275e86216e81ac850d1ed6d711d8237925b20269f6361b3a186b989ef51736661cdf2ad64123e7e
║  3d221549f36b424ffaab19775c4089b8889cd0f7d845486bcbc2d0fd1b6d49d12be1fd3f70920035cf13cf2a250f86285f9584faf883da4a10aec3b9f565dec2
║  3b878aa519bb8408f55a565b2851b3d818e6ba73789473b87e76ca785fd5a29907c093b402af1db8c7123421bd5293be30bd4140af35dbc8e3683ff17ed19754
║  232ef2a1cc8e95e647fdb9f0623fad94c057ebe8eab66bbd6fbb79242f6e4d299447afd457192a85624326be1172dfa907ca1eeabf9a49743f6a00d4838a6b1d
║  7a5da32c8f5f1f8b7f5876c57dbf6a18ac4d76ef2fa820fa091d6e44185e669c8ed6c03abceb691974824649f416b766fbd54cc573db962c9ab0a9baa10cf59e
║  db79636271374783cec6c6bcb67e1f7319fb6ef84f84f9d7d757b8ff0c242cb3ad88b50ca8c4c22aa1035d3a000ce88e5b31f5b4aeb82ae414abacd431ae158c
║  410b17bb790cbadac9e13aadf3aad24cdadceed49e25db450448b8115af8a15cfe63647d2fd4f725a3bcfeb182a8846caec72cd44e8515f53838bd380b8d10a2
║  c3c1b765f4dfd6744fd7cd3df5ee8ac3ec11ec6fba467c97adf00f98421a445017b62e64d69cfce6b3dffb063c3637b0f28a7b8dd9ff495270be63498c92da6b
║  11b8c0a00457a82eabb7df2b341af7698011a00415057420e88d3adbe11898bb835d2f54d0e3980c63cd4ab1d020d624331af1ed2efa24fed50bc93ae55e2f76
║  7492784ff50d5b09bdb4ac4056822e684521f86d27c2b6f77cce7f837601513007a799f2e9d2cb97c974abd0ca7000c0ebbe903b17ba4ac5918adc7f3e1c14b3
║  d8a455b8404f3445e17de7556da0995484697f90a1ebfc8384ef260e3a3bb60bf64f6d598bc6bf9efc59cfea141dcd260b72b6844ea5579e83f4580f3ace83c2
║  eba028a9f8e1f7c4f0c31056c0504b9330092c6d1982a4579dee51adc89e27b2947df37eacc74dd583d9f115867ad0cf0eefa9f7763fa0b370734055f9aa8db5
║  3a7567eabb2811e1551807e4b1271b25665ba9bbbc95e6a939df199929af2cc10f09b9488d1e2db35c9a73a4e85c664457e0060eaaf4a00bf2f302a31010123a
║  b03ba428e971e65c59726569d4bd51b49b3106e55703ba210eb3da207c14ed3546697c351576a4baed6374c7cde5b17c065912cf1db1887dcf298e9defa6b47a
║  3df6da93659b6443cabb3f5f1c232d2c3a080adf86b1de155b59c02b972fb750675720f285b42a7233af5f28abd0e120c733f809e6c06e101fe393826c51caa4
║  01071a1e283f6aafbbe0035f9fbc05607a7c9ae9143241629aa1a5c9da0e121a22444a53a2c1c6c8de1e30424858666d757ddd092ee6f6061166696c72879aae
║  e9000000000000000000000a0e141d29333741
╚═══ 1 ═══╝
*/
