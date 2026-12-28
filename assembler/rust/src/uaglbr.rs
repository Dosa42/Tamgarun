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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c5fd9784ee06f8b72af957c1b40223b99ab2b896978e3d8989a59ad2753bbb74e04bcbf900b3d399f659524d2ad064fe202a148b4c43663f2593548d6b7f1f0f
║
║  2aee466e3d050fa3d3facf322b3d8bb047eb7cf5882caeb7181b268d74e624e89030ebac21a7b0b72c0f3913878b70273d8399e4b712697247c75e50b813b944
║  1050fbc6eccc384bade7a23060097ce54bc7d6f96e24f08ba4b370f5ccc4da2f6087ff30d78d17b661899924b2597849a25b23006a4924a58db7115e6e16dd27
║  4e850596d2f6c97bac3ef6290ceb7763b1af3f158db4fbd304b0e9b0cf7db540ea0eed01dbc2c104874ecc62e0bd7821b62958073b19e70f0374b378e128bd5c
║  8a9f1d2a8028892473f9799b489bf5bc9a4daefa8d73ac426b19ffeed1d53c1c8e3e209667857e4f4b57b1079f41a103f0eb7ff194379f9f9499a1b784dfae44
║  fbc56f448c743bb497c387e7d27f68fd9fc184e7acb5f83599d6e405641fe45094ad0411eeea0ae42f429dfd810d2742e1667858e80e19a730b4de4c82280e1f
║  0b587df0b043c3e47cfe04580dcbfe768d87416bf0bf0f86a88659c5d17f2624d195bb5ad8e6dbcf5691ddb2211f1bc1f3a4308fda447094a6209c8b7f00dea8
║  8cd54be75478002266feb603cca2753451334d0ff9d7b9d56e9f2357ca6411f0e49ed0160068b950a925d892c61404ea7a630aaabab1f162c0173525b181da92
║  fcd9271767c403ff21384487efb301957b5804ce6c4de5ca64e487c10f49784163d0660f067fc0448ac5298fe3d7d51da73f4d0217d37a8c1406d4564c8f5868
║  02c47c4155ceda9d1f50a41ca9afe40a38c05287c4362702df0404d64ed3eb0fc1bcd58a2179eb64b000f832a83a75417e5f85998c62cd0344a67a0511ccd505
║  cf5d1b5536909f80200bb3ec328f47d2de23e65d054af221dc5cf85fe92c12a8ce338e28341fcfbc99af645fb902d505612cec30f09a0aa36b82de974983c87a
║  67663e72ee212c3d5f38a7f2c6057d032ec1b1c3b227c05cd0d0c149eceff5e3a29b7c07ce346b1c4f8fa6099a65dc7b93deb339d5438b45758abde776609b30
║  071a72c7df9a175b9f743ff51c952ede1337f9dac8b39e71f01ac363b7284255c188e1d4f09192f125bd591d55f501dc9bcf65c588b28cc8ec170dec6e1ad725
║  4d3d271c2e3d820a46b883d01ced4c6a86703bbb7f309b714e3631e9602762ebc8b984e2ccc53454650fc2bd83b9292103eb0f46151090edb91ce8f5abfa52c2
║  de489a7d1c5855b3d5a3510ccf37c754e8745f17b08375afa0018aab9742b1c9a2f6f34b6a5cb1efea41be024a2ffc99dd86af541b4d99a0b6de1b05f662909a
║  ed29a4403d55110957df6dd2139cbded64d3b09819758a2a6257aa818ca8cf257c3f605524dd0d245369dc539e7de9901b07dc16cb3f12988d4bf53c7cb08698
║  9df262d30dd14018e12320ff23e253730bfddc2c3fd1239994acc0cd550d4579a8456d82baf81d247c049e096f12a9edce8db397e8f3f3d8acf20c93e85ead4f
║  b61d27c84565514f59f10a6978fef78064b40fab0d61cea6eb65981c40f5446940b38555e981783f2238e20c4751bdd143f010deee1c787a6bf8ffb14976006d
║  74b7d815a91c6614a77de9dcc3a9f9470af01272e7f8cbb52ef8d3b1d5cb76f00176e8bbba33379c17d407b4d05b989ee8bddae985274b2b619a98bda5d35e96
║  d5867bbc07e63b3b64038c3b2584fd15fbc9f2ec35e2d34ae5c09ed5a541fda8121b2a8e33dffd9121b9ec09795dc480e7b2ddc9c4d74ccbd8906de73e873528
║  f7fc974786a067be10ab3d13b991950c1ddf7509317fe69bb991c34f2939d6ca458917b700f0167a2b7b298c8e8dcbeb71cc157273443cc3ece9ce28ea137aab
║  0d573a4760568df63eb49d82b9672f4fad72eda65b6ae174fb3e0668dbf9c0e4f3999343abb062a17e7f35fb952725ad71cf49ba5e321cdd2c3429baa956a945
║  c5ec89dab9aabd18a1627d4f6bd243248b5b2b69d579c05eb44ff713abf2f6e3e02d006e9c98e7bf9669f599a52d885f3610e72f942606230f496dbf78860fab
║  e67e9aa1906493d4c284197739eafddd909066310cd9ee3c96fb6e201d013d5bf27bee32f4991d7bdab2be7213550ac55cad2d3d24c1ada0b68cf98730af5728
║  59506b14f9e69e3a3bad8c9ed336fdc7314b930df0f1103a2a79aec15d791a1f6f3a8e17cc0ed0d83c108505054a1e8b7dc1a565c70618ed001fb269ac04b306
║  871214fe247e377898fe815ef2b2c1170da17f8cd81be1974d6d3c7f3439668c4fa868fea8d109cb22fd1cf7c2f1c4305b78c204ad1543d1989a5bd2b6ab583c
║  142a504f6857520cec16230326641cbf20d725b2503b10d97251fa41124128057b9982c1afbca5e0503e449594d754e886b2f919cf0f95983a0bc974556a1591
║  1962e794ab8163ce83475f7acfd34eea522886a548a705c465f7b5f303e14c51f23f1a2fdfbbbd5a78bb40711d23d4fa62225afa514d8f5e6c9f05d8b9d6d63c
║  00d336feda18f56f611b5248d3bd255a61b8f241092b6b1ce5f6919a3a9f0699c0f9151b06ed147f809bc714fa0a0e532f040d6146ee19221034cf2f70fc8761
║  e1aef18f3279bb469346ceb65210eeebbd3e7490bd474f93ed7942661177e273a15dabca0c881cf0f4cc587090da2c553d11df49a78019dbfb1419701a0d6fdc
║  64ac9a8223af104de2b713f9b49fbc08ba3b54f3441c006547d504a1145cc657c455a881e54bec869c05491aac306b4b062be863bc48f70189f0f857215697e7
║  e0d904b5fe47743f58d67db8155ab01da039d368f2d729847f509a5940173fab7779c5d0489f3b08b77d3c3b36fd5066f0eae004906ca360447c39e666cd68bf
║  c1c59ccb86f2d58fc9a1f195046f734aca96d14096b45e45f7842ed6e686943ee33ea69d8ff6b85cff93a4856771620177f192e2323239c0b478252200342307
║  72801846b674830fefaf3b733e22cf65e90f2b098b2d7bf1b8175acb220b2b435a8da1830bd8c2c5314f3458578f2e044568c86f8bb590b17542922a7b4b05c6
║  114cbb360a51ae896a64db53337ff1b30e4e3a10feb19561b318cac4792b679946718268a7405cd9bbdc7e3b0449d92a76f2ad22d4585f3f2c4f69059fe8f31f
║  c627d79860337115eb00e79a12580d79395f11c4803d05b411d726920f40ae757865d91d484c869d698e23ee4aa6a5ea498bfbcccaea218a53b2951193735eca
║  f8cc48a96351c00869827becb5c0fa54e40d45aec85aea9bb757fa9fd6634c4b735dab358e83fbba8422b1528d4ad3619c2a620de454197db9bce369d47d1548
║  96f09f5c75252b0386943411924286bc98ab318932f6b36a4343a10fc3d41508af8e879c84f26a9935ccb952f0fa64b90ccacaa604de6a599fb50d052dd20d3b
║  76c6152fdda440f0600bb4b3ea520db24694132fbe0cf9ebf4dd992e596730746e630b80be75e31bde3d4a9fb39e6e927c773fd1345a1b5af3f2fcbc9514ca66
║  d79e68824e2f323e26676ca181b6ecaeba542cc476c9a6461507ce53c20c66224a47f208de2f11339316ea45c9d44545384ccb813f741fe6e38ca55a29cda503
║  ecdec74c0cc65e4e26ecf1e46d70832725ce24b26d0c41345b78bf0a9ca2beb6a50310eddda8c2c7474a5f9c201f41cbf05b1068135724766a206cf7b3db8155
║  5902f1e93f6437590ec8b8de5f564c949f9d8e9f4eba82b9a722a1f6c3a5cd341986cae1d2db644e419a1ab191c143d3bec1cfd60445dbac0fb7fa250bae5c7b
║  c43ceaf6341e2c14c332e2376e7f482d658ed99be5a65405c927439f62d42dcfdbed415caba1e06f59778241d326efca6b234739db762ebc9dced489a1bc156d
║  ad97eac47d954c0562a020428c99741dc91fd6ff8f1c3cf5257d3c121e52f97da0de4c13afa4002c83704ed4d24adaac45712fde0d0b3eb0ac63c2267efa4132
║  88fc3d1ae3ea294203379c2839983173fd48db5ac34e5470226384f5c0821e48b8c02ff788aab4026999986ec68b07b7c846db4003604d774aa8010395bedb78
║  51ad5d67969e9e799fa50ac111d52d1d02aaf4543cfecb1d5e5c75d69510c1e972349e68a9b2eeca5f266bdfb547ba468151b4c6134a0eeac948d7631324d40c
║  976a0f09b7579a5b072d3472666de73b8efab2b633e8ddc8cba486b5fd1ae3d45158ff08f771d8a0ee6c9304e38a4a2ff2d23d8e117e0cd999700c090352570f
║  dba62e3bf098ff7da937484e51b09e8e0602b8976af433673e8d48e4fa48f0b057c20ff583468a596a47e30d94267a9612bf179febe1648cacaa520a46b9e98f
║  630457c94ebbb4c5373448c6d4f84d5be98fdd92f7df84981ca063531b4cec8eb0bc89b1a241959c837c5cc5572f5e866dbf9f1cfa22a503fed6001209253335
║  7e059b48a52633b25bb8c74388e0f4c47279505ae93bed4164e9f0b1f5cfa0374b9c112b03cebdcd28fc31a3447e70fa4f6059dc111ad2dec9460b0c5e554d19
║  04336143b290cb269f801dacd73ff1bd78dcbc834f1ffde634dc659da508a7de8b6335ba2054710bd5259a5ca8cf996c27b9061e8770116886b82477a666c6bc
║  c72eaeb33c0116cf097b1134c53647523909624c97eeab7dca8cc3e2c3fd7c7f8724da0781a7a87e30b04795002a371a125720ae8d4e2ae894d71bba75ad9a1e
║  3070bf6ef3ea31f16134cd2f4c53559baffc732316e8b09a8380019faefa4821f32f93f6bf98f8763713cc01b7aa4d1751e9fb4eaca3af733c815d3280c66ce3
║  48bff9daa0c664804ab9058c7f2f9eb1237a9ab4243e4e1f0355e8594d8d4e4b4d576cfe54afade8ca13e482ad26b6734e5157acf8f36b28dcad13681f760ba2
║  dafbce1b1535870022aeb99bec7b51c3ab3180e50aaf6eca9d5a564bdeb5c2ef57b1e57ebf4ad29a74cb66667954df5270e7f3a68dc80c1618aed34b0dec3de6
║  b31a3c90fadecfc106511c99736b20e986d871a84431b7dc678678943184843f237ce4fd439a4b5dd2edca711f8cff796e991184a10b3db59afdec3036d91eb3
║  700876312b1b2b464b2d65a7f2975df3d892c2b9dba42faa3f497d2718c395a06ef9e3abf03e1b777813e16c4449e318ebf7a0a18df0ddc75264abebcaa003c7
║  200a4d12fc36cfcc393bdef6172e531088d4fd7ff691ab3b0d09969eb92131c3636413e418d9ba63784fb26b3a0c4e258db915c2d842ebe2f651893ded937e48
║  9e9ec8c9d53aff0d34073f117d3f3f3762cfcc9da6a90a0a9f032591986bff7a459214a6d185db5aff5365acb4d12b6982e3c9d2671f202948f9b811a6c6bb6c
║  df694d2286080f4428f2a2cd0f4c2aa5184c298b7a898c5f7afd9e1647670909005e1bab6f2c711c46dce3a8c6a03af804b2d9285e466148421965aee1a4f3bd
║  470d9d90763b955f928aa73940026d74f50b3e0af600f670888077854ea3457f74783580da084d02bec4858a2fd5c7e7fa5876b45f6f2bb44e7d177cf278733a
║  5da46fa16059efdca8c232053b9cc394702f08d3fcc7d7a8cb767f46d3bccd83bd9ef3dcdc12167f60f16444cd45aba6714b06a3a81d4ff430f1e74c504fa5ac
║  a04adec0587295c1ab1134f0ae4e6a5d4360bb20ece300b81f15293294961d948e422a9d30c9c6d2284dbb869f1eff9ac0113004ba14cf8a9ee010982de9b68b
║  d34aeaf0485dd512f716a4b5ad501f9b1500320a516218f8cfbd5bb77a5e57412d68d700f212a1c21d84df1a1c1d4df1af6d081e8f2c35424535a451af5eda85
║  46beb21d5ff61fc9ae7815b58a9026623eebfefe73046292196affca95f482aa3347d14fbad8b3bad5ccc4302e84a71c5a623ab7c01607b2eb3540b701a749d6
║  cea43ced60eccfcdf4ca075241e6a09d33381aeaf2e94ee37f320c8198a7976ced31c1276a84dd3f8d0dea221f8a95876c5f2e64e4f31b7855813adc160d85f1
║  cf83da58bcf91bdd3f9590dc9b406605af43dfd18cbe0bcae4c6ff9cd77a4111e4d93cade0db9997d21395e6cf83a9037ab4dc5077fbbfd24abe0919541186f2
║  204c2b45f5af5a9439f836696c38e6c7db41b5241660bd93590cfcf8e4f978f50b9326420b3bfd6d2171f94cf2fa15b4b34a27503ff57c87f4456b44a42a6990
║  48751d10d7081312755cd1121d48661f2998fde623e6b45a7c8347a1e45a3a047c95fd2fe014bf3dd53dce6c04e083736371ed40a3eaab336c0011acdc2d8dee
║  58f9e8a224ae120b8e771434a7eb31e5c3fc3a88618f79816ad00e81823accf022ddaa3375bc93f8e9c60746e4e3a83a40096bacb806839631348c12ae8689e6
║  da97ff1236ddbba444468f976197b8f87b8bfb4c79f42a58f0ed0ff464e468a8842df34bd7863f0eeb0f1e7abfc8845c6b9e780ba9c354e108cc20e1a6bd5d91
║  ed38dc6558611ca94abb25251d6c809a3a33281d9ead4ce5d02bcfdcd1377369dd282e56647f01d49e41f0ac1cab3abc66385e9981c407c8b235b84f65626c25
║  0507102a426f8ca4a5c5fb232e5267819aadfafeff1c3f979fb7e13d4776bec2d7e1f3f42f5b727c9efb8e0d1a1db1c9d7eaff0518253a3f4556a4e3ef000000
║  00000000000000000000000b151b242a2b333d
╚═══ 1 ═══╝
*/
