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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9adef4d5e8dbbc43760074bbb13d9ec4e4f11c2be6a7b8aa29149e94b2fa6392bf1ce349ecf45a1e11418872c139de4f93382745fb3500280818970f9d958d0d
║
║  a8768ce3786d8940ec920f26f90817ae8b363374a891920999542a8e4e7ecce678a0431e1c78e42eebed253e3183c194d817c5cc0743f550101b2f524c2ff2db
║  98ef0b5e776a9cdc080506e6212646e2ece5ec20c0d31d0556e78a830bb58d3537b961d496ca8747ba3fff51747d97699376a812f67f0905e5ce723fd7d651ff
║  eac5e822dce5e5eec2ce3c14a23047aeefae084cbd7eff98691f0b519b7666bb6694ae8e7b0e61c2808d4fa01edf515919b31fff113dc78af1fbcb19cf2e46ae
║  c75e467528eb7ed2eaca4bfcc60107547b7370ec04fe07c3ae6e04eabb38e95ac4367b3dc526ba040f3b0bd324b65b27410471d81d730756edcfca1231bad322
║  79dfb293c023b754026c287bffaf848c2a76062a129e4a5440d795470fc6a39ae9f70f7c744c76dddd796cd0e7952222f0df62f57e901e1e357fbdc5d494d157
║  187ce6f3a703a92750392d0bb754ba08e2443ac1b455533a2cd1b39ea65a1c3f871a2288553fbfdddc5609d2eb72959af6d76e442be16e0354f375caba6acb11
║  012fd942bb5960864a288ba4bf05b4a2d54546eb3513ccc064728e7fd29153a83fd9e50776917d6753c681a6edd12728ecf89185492b53def2d71cb97be68b10
║  96091d5e3e24001b2289a5cd2d07e631c9117dbd1cd9ee52f19470c7b7cc14ca859af91d7506a8214041dfb9402c226731f4793873e72dfbf9f8d5b96b66aa99
║  e6f30521470713e99b5f795e5b680a99930a850ddc4351cb8512c1e87a856fcd7e201b2ee32d3bcdc10395454d074008e2586b99125a3073a46d09b41b00df45
║  e81f4a6545758aa73b29fa5202cd54dee860b5dc43352654cd5cb71c03eb16d0710e9c76aa737eb08220c54f2c25c74e14547ac8276ad9a9d740ac5c8070e614
║  1ead444173909ca843a5184c0c4145117f398da3f04cdf66c40d5ef61a00aa00bb1bbbc7f8fa4bfbf888c2c30fabd634b44c1e8c12229c61555b4cebcfbb7637
║  a6939dffe8f6f639c1b3fcaef7495f959536bd34c2b22a73f2cbf620eaaef17b2b11a0c9d90e6d25a4ea2afceb177202253d693526a4ef343259937380b0612b
║  a52a580bddc3850c5897d99e3a60fbbc77b1352a8c7daa0598b2e6a2ee64ba7c81f849c7b7e715e6f5c439230610d6dd2fe6b23d61ad75b2d77a5964972ce8cb
║  6285d095e4a911bd457a36a8bd3be7f2605334096eb72f71f150df520c2caacb44e81ca2423abac24ca23044318b73f84eb376e537dd3b47d79a60866cb6d398
║  3e6e099119404d719e54055ad0a93732bab2d28bf23af7bfee9a238dd229e08cd469703119689aaa960f7cdf976418a0ca6b7a53c31c63ec93414c23f7b625a0
║  881e8d6ef4c259cf96c622d2b62b0ff2159d89b23ce16065cd3d636382f008b5372461370705a70b1db94e4ff8cdbbb54f5894f3b55f1c99ae0729fe424d62e3
║  4e1061ada1e4e94de29335bc9ed328c0e3afe0094536cf368e2f020001724ae327c81267faf0ebb21ee9817bdd1aa9ede5a143394ece90bdabef5549560f3eec
║  d47705b0bd0e005861c8ea4b0a85b916e15615d67965972dad79f3fa81e2c9dc279290fcb03246726f595bda90ab7b6da4edb9a117a6f258426a91c9fa443f10
║  0cb44ecbea05414a66ba18d558ba694c0c4a0cc7a253dcfabde8a6ad33ac2f20ddebdf356b5abfb8ea8edae1556c00291bcd668d2b492a90785dd810c2641997
║  33ae1ecdebbe38572d83dfaca4b1463e2eec3c409d65e4951104037fab174470be2bbf8f6b5674df4e51d26753dcf25a151fdbed991555d03e5b3b2e68930309
║  6e7e9e9d0bebac818d7aa27c22919a1407bad8e2d5f10d0fe41d04efc19ae72529400b2c8a1eb744b307f1e9a87d0af247a45a8a2ab63e4a07420009ed81b934
║  73c913d68c7b586b8d2b4acc94fc454e3f21cbafeb4a6cc4ff25fc7426a995b93c5be6562691f3e84bdc37f3c26ffa9e25fd963dc169110801a56c5d0c16f1d3
║  d730db86ade55106b36cb38e2afc03f3c28ecc85d9c6c6dd9d7ae2736364f3b747b15b4da1245ab0056369e59ec05fafb48de683aebd5efe286f899afb148d6e
║  1cc70d53228eb11c03925b8ac93e988b796595dfcdeced9355fa8c7ed46516190b95f46e851738e02638504153aa3017f0f1d7abc913d56c759caff99d9311a9
║  a697e633c374c02a12b0a5c9af5802351603c1f91486425c0218d060e6d49f601867bfbb1533726f9839a545c960839d054e2e8d5f93456fd6977288b9f27f62
║  b9a805949fc160114692bad3bc1d106d68196c87cf4cb11f6743d3f2cfec937dae9262ff5f9a173718de86b7eb1a7ba8b276aec6f9293525b9dcb6587019f098
║  fbedfc7133a610211c7efc0646813f961b5889842f6ef5383b0cdf0dda76db8d2d85a0852f14a318636ee6028a0c4a94af1c0d04b0c7aeccf6a07cb1a8ce434c
║  2501aec56bc40b367a530fb0edbea9b9fb204a7860af6102062cd62fd88a6a1d9003ea8e31a2d4cd5e5562df2b1a75d5fba6c037b1cdd6ba5112da8d6e24a849
║  4264fac42dd47c13f7fd9446a47c5025475e214b8ce7b1d501082bbecaec12d87b34131c0ce197217a33e0bdfced95b31951ea6a769d716b277b0370e43c47a6
║  6603f7e49999242c841793ecc8319479e5b30f3419d3275e564b92055dc69241e1445c190937155c5f0721c9e98ee17ec456ec2c970cd47fcad0d2104d55d989
║  0e3b5badc4c58ec98f8c8e696d82192bb8acbfd422e51c62c99ce757f8bfedd0f479ba8977440aea0ea5e5e9351043809f5a7d0a0f73da73497dec2105cc4f71
║  fd87d1bce74933a3ceea9d3cf950e144623d38456f0ef28cf1040066d133a4ceba4381d9c6452680c75d1d7fec84f0a8e5a15c03865eb876e71147cba24fdf35
║  6f91f517bc3cd4c11f603312cfd2ac39dd7919ebc0d9ea4d8f824d41fee30f3baf0edfc148b2e661ee250d42084a90be569bb2e9dafb4246688033808ae0505e
║  02ad99bdb0f10520c1fa000fb1ff0a091a3c33417af2eb153cd65cbef984c2da7f9a6a3ee7b85edc2914e706e6d4561bfb8062b2e95bba306457a061381e1e83
║  16d8b6718c4ad9ab25c0e180f7d881e56b8020a013decdace86eee06383166d3a5dcd304f01b191ba2c48336eeba4126d628b2733e623ecae5438b6046c8e68c
║  189f50a8d18dc6f419ee56459467cdab7f2d31c4ff7176cb74f844cc8e8e1fbdcf09407f359e1c3c0971263d60c159ddc42ca9cf6863c0bf92441aa440aee425
║  0f4f5b78994d7838455ac70b197f9412dab6389ac7f03d9b117b36445a78aaefd00101c1603e619d5de3c62d69832cb4137a39a17ac62d169bf812078c8e3fbc
║  e2ab3462e7554d92c2e7081a76c02c6bf565ae2b8e7ded701238f83e53de811410127e29ead0a81b2621e08bdcbc08101ffbe14bee34124f0911e32dc5b0e3bd
║  775b713aac9c96c8486e535ccc2571ebfb2ec85d7c53be8444c90a6f3a06a42fc41dba81d09ef145877b5c6d1d57e0c7d99dab1b7e3940c236efa1c3c5011629
║  d71f8ee3180c3f08f8d71fefa7a23476abacfcf8c93f1e9cab517b8182e825f451e653d240e6ff8967b65f2aac0b1649c40bf78574e347fe8a250c65e5163909
║  3028a7f6ca1af26ad98f3cf17a4525d42bcc042eba2f064bb9353b28fab4c22921e6215aa945320b42234b3cede8fff5544cac23c8cf56925eef92341bea58a8
║  b8838a90c55d6010961ce25078417e0677f286870602e9afa4e33623aa46e4ca8bc292654b7b158a3f1ce67cf3cb33c29ee371e3d721c80b25961ba3e593a8ac
║  8d31ca621363912da16e9297a6fa5fb147f627452bf60d8a1a949efa5f6cf9905982d9ed36172a147ec9e49f0a3111e2f0139bb6c99f33c0cdd97a27f3155a7a
║  efcd057024e0b387cf192ad060363ac5bb116c07188cbccf0a114c15617fbb1febd0c5f791e19b1cb0e50c042a02f06a5e9899a614f708f8e674e749b014c618
║  a44bd0209ce96df31152173f3adcb661684ead71cdab0590eb61b04ce9e2182a60584cebcd6918d206c94cb2521a4900f2442b05ab8bec8dcfa5e313cfbc30dc
║  7154560bf8492657b44a537fda695e1cf7f7b6380b10c826407358047eee44b9d3e0fb1668f9882fd4e41a5fbf014d2faa0d74996023afb865cd49e03d019e71
║  9f4fc0b80949705125e44d3207e1e973772cc7e58d1ce050631dc2847c285b610c00844d5ca06fcd9f389842fe904daa2ae95bbac0d5b819a6e0627f6895e483
║  41a593a173614635c6d3a608779e8812ff847779c0efc5f622fa915d7b3ed0c20eed8ab6c24b67e6f09be2136630f01ebcf9614e61cbd30a21354c82e56786a7
║  444f555467211283ec72fa34fb6b9f4fa8c47c8b9f66c0a34a0a4a02fc49bf31bdc505f091df916efcf9724fa41ff19bf5ffa5accbb8c5d4c93b29a9c693456f
║  790d225b3f36d7caf68c28fe43fa7f4585904998d54f6df070baab3f2231150f502779c4ecac080f4e46833dbfad8f1f818e8c31f5a8d1a9fecf4aa551ab27bb
║  6cfed7ceeb53986c1420a1c0dd852439c8a175e45b964d8ac19fae0e4cdf577b705ff8d1408f9382426c9e2f3c7656166fa4b820170fce3c99bf869d5b71cf86
║  d17d9d623a57cc61f3067192b8a2ca54ca8f52f0cd4c0576095519f0b98fdaa9ae7040196b51a59a7d76460d1c7c9abd0acd041e49521bc9c4b6e12bde31477e
║  7dcff10f05c0a849aff16ad92a4e139e4f24287bbc5f47462441bb44a9b19da1254fb50050b81c4b96afb1456b6448085dd0d41a4a6e415476257a256cff5f1f
║  17e2a2bdf3c8c8df6669b5869ff9851d9dcd61297c97a2982475968005afef246f69bf418ace43ac67308a68013fe0951ac7f8d0ffa4f81fff78b2ec16f074cb
║  3bc3ce7594fa7926c3ceeccb76f770c849f2c342797d5b627a60bf371ac22d40d0528ef6c379e1850d8268ab9f6cb8a8cdabd72dc467ca42ad58bea18a1aa6d4
║  013eba600e9c8745f3d884a0d9df80c9db14d729018a7f6f3a44a83b4d6ffcc73e0066da4668cc750a30e489cac7f85a81264839204121719fee8711d95bfeea
║  9e6af9f62e40072c07881a8a895a6190167a1b24904ae5b5bcbb1474e8999057959bb6d75f0a7a0b3940fb641e3cf0b72a526519563853ac285ba921414b6103
║  3c365264280f43b3a7af6e059de9f9562e18e159f44188685ee472a6c1128f74ce4d12d206b053f900ecebf06ee1ae951997956d5224a6adcc7cee983f4630a3
║  74bbdc86f06857ecd1180f5fb9ab5a12e949d137d92672319e398310a6f583e59114a10dc79aa03caef1008adff69d13e6d185bacb04e05bb5782d5401ccf55b
║  68d96e8e579de8a60f3896d9c9f429b94623b1fc27bab72e26d8c0fae60beb752e890085d4be30c0bc26c56eabbcbc6366deab523405e1b677f337de1d965b7a
║  1e6b24fae6124bbd55b5c7346e6cb8254551533fa53905596093a98c4f63aa071df667f5705432015982347f29d58075febfd6dc557052d06ca71f11dfff8c01
║  ccb79397259d726ca1373db21a6852f3d97e2e4e200935648d4fc9b27ef7ac27562a38f20fea08e89c1ab4c936644ee43662d6bce658cc55294061ce51a4798b
║  bc1a56a7cfa9f1510ea00f70c4db573d84df1173f64b7cc29beadf12dcdf04d03ec13c7323f75b0cc24598d976421a3d5c6ba974df255cb3e0266850c19ceb97
║  4d0fb4dd94413bb3f831ec5f5e0d7ec24f8aa5698f04edd357bec743a368351a02c4630c0c2817d830b1d421154975817a6d96a50e5a58b1716cd346a684cb77
║  985a039552a573cd485ca7da0341749dd144eded4f946752bb0b738ca1d68522d914c04ce40cbfa2bb43b5af655d7944a760f2483da4128d5e79eee55c9cee18
║  9706c5a3022512aa3cffdbd988e68113dda84bab1c039f0c2de7b1e4b0953f68a4fc7930294f3662dc22c254a77e0b97fdb4440206bf53d935cc6714ce23db1b
║  07f71df69f581dcd3b6dd32bb91b692b98806e29580907450c99af8c3d57cc59c6c47999821b0192c96d07160016974e18c3c0bcb26d411f084b084f673e82e2
║  30196a70ff73b16d2d24146c6ba32e0570a4e2c44056c4bd6276ac66d7761f355440f511c270cb740da2522367671f530ec7dbadafbacc87cc581c558ba7ce79
║  3929e43979ba553fccae2ea482921ca2a58c657cc821ef818467acc3f8c8378c527ad2bb4eeef14e57f16467dc3b34ee7493c900c7e00d5d35aac1a26f52187f
║  7c490bab07d75215286d1b2fe1790a36feea1aede7b930b87be3c69fc3620523815917c988e7de59dbf7bc559fdd92eebcca9b06b68003713fa81b2aa681fcf2
║  991e3d5638fa4fc18c87be59b17bbd272e7388746d8d718a075d0addc7293de2084a5019e72b95aad29aa9a8f877ae6405c95bab3318965f90d70ca383a1b9e7
║  0c1118191a1e7ed1dc10181b46718117607ea6ceddfa03050833469aa0b8cbda000f718aa1d4de66e3f218283b5677dee9fbfe051017404e5cd3000000000000
║  0000000000000000000000090f1620272a333a
╚═══ 1 ═══╝
*/
