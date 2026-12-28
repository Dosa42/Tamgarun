/*
UAGL ─ helpers.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Small parsing and string-manipulation helpers shared by the expression
//! codegen and the main generator. A faithful port of `parse_params`,
//! `parse_condition`, `_looks_like_type`, `_strip_outer_parens`,
//! `_has_top_level`, `_split_binop`, `_decode_uagl_string`,
//! `_aarch64_addsub_imm_lines`, `_fp_ldr_lines`, and `_fp_str_lines`.
//!
//! Several of these scan a string character-by-character and slice by
//! character position (Python strings index by Unicode code point, and
//! these expressions routinely mix ASCII operators with multi-byte UAGL
//! symbols like `─`, `△`, `○`). To keep index arithmetic identical to the
//! original we operate on `Vec<char>` rather than on raw byte slices.

use once_cell::sync::Lazy;
use regex::Regex;

/// `_looks_like_type`'s char class: `^@?[A-Za-z_][\w]*(?:\[\d+\])?$`.
static TYPE_TOKEN_RE: Lazy<Regex> = Lazy::new(|| {
    Regex::new(r"^@?[A-Za-z_][\w]*(?:\[\d+\])?$").unwrap()
});

const BUILTIN_TYPES: &[&str] = &[
    "UINT8", "INT8", "UINT16", "INT16", "UINT32", "INT32", "UINT64", "INT64",
    "U8", "S8", "U16", "S16", "U32", "S32", "U64", "S64",
    "FLOAT", "DOUBLE", "BOOL", "CHAR", "VOID", "PTR", "GVector",
];

/// Character-index slice matching Python's `s[1:-1]` (drop exactly one
/// leading and one trailing *character*, not byte — several UAGL
/// expressions mix ASCII with multi-byte symbols).
pub fn drop_first_last_char(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    if chars.len() <= 2 {
        return String::new();
    }
    chars[1..chars.len() - 1].iter().collect()
}

/// Parse a numeric literal the way Python's `int(s, 0)` would: `0x`/`0b`
/// prefixed hex/binary, or plain decimal with NO ambiguous leading zero
/// (Python's base-0 rule rejects `"007"`, only `"0"` itself is allowed to
/// start with `0`). Returns `None` on any parse failure — the direct
/// analog of the `except (ValueError, TypeError): pass` guards that wrap
/// nearly every call site of `int(val, 0)` in the original. A leading `-`
/// is accepted (matching the original's separate sign-stripping call sites
/// that pass an already-stripped numeric string here).
pub fn try_parse_base0(s: &str) -> Option<i128> {
    let (neg, s) = match s.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, s),
    };
    let n: i128 = if let Some(rest) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        i128::from_str_radix(rest, 16).ok()?
    } else if let Some(rest) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        i128::from_str_radix(rest, 2).ok()?
    } else if let Some(rest) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        i128::from_str_radix(rest, 8).ok()?
    } else {
        if s.len() > 1 && s.starts_with('0') {
            return None;
        }
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        s.parse::<i128>().ok()?
    };
    Some(if neg { -n } else { n })
}

/// A type token is one of: built-in primitives, user struct names
/// (uppercase-leading, not all-caps), pointer-to-anything (`@T`), or a
/// sized array (`T[N]`).
pub fn looks_like_type(tok: &str) -> bool {
    if !TYPE_TOKEN_RE.is_match(tok) {
        return false;
    }
    if tok.starts_with('@') {
        return true;
    }
    if BUILTIN_TYPES.contains(&tok) {
        return true;
    }
    if tok.contains('[') {
        return true;
    }
    // User-defined struct: starts with an uppercase letter, but is not
    // itself an all-caps token (which would look like a bare constant).
    let first_upper = tok.chars().next().map(|c| c.is_uppercase()).unwrap_or(false);
    let all_upper = !tok.is_empty() && tok.chars().all(|c| !c.is_lowercase());
    first_upper && !all_upper
}

/// Parse `'p1 ─ T1 ─ p2 ─ T2 ─ RETTYPE'` -> `([(p1,T1),(p2,T2)], RETTYPE)`.
/// The last token is always the return type.
pub fn parse_params(raw: &str) -> (Vec<(String, String)>, String) {
    static SEP_RE: Lazy<Regex> = Lazy::new(|| Regex::new(r"\s*─\s*").unwrap());
    let parts: Vec<String> = SEP_RE
        .split(raw)
        .map(|p| p.trim().to_string())
        .filter(|p| !p.is_empty())
        .collect();
    if parts.is_empty() {
        return (Vec::new(), "VOID".to_string());
    }
    let ret_type = parts[parts.len() - 1].clone();
    let body = &parts[..parts.len() - 1];
    let mut params = Vec::new();
    let mut i = 0usize;
    while i < body.len() {
        let name = body[i].clone();
        if i + 1 < body.len() && looks_like_type(&body[i + 1]) {
            params.push((name, body[i + 1].clone()));
            i += 2;
        } else {
            params.push((name, "UINT64".to_string()));
            i += 1;
        }
    }
    (params, ret_type)
}

/// Parse `'a > b'`, `'a △ b'`, `'a < b'`, etc. Returns `(lhs, op, rhs)`.
/// Order matters: two-character operators must be checked before their
/// one-character prefixes (`>=` before `>`) or splitting would cut the
/// wrong place.
pub fn parse_condition(cond: &str) -> (String, String, String) {
    const OPS: &[&str] = &[">=", "<=", "△", "╱", "∧", "∨", ">", "<", "==", "!="];
    for op in OPS {
        if cond.contains(op) {
            let mut parts = cond.splitn(2, op);
            let lhs = parts.next().unwrap_or("").trim().to_string();
            let rhs = parts.next().unwrap_or("").trim().to_string();
            return (lhs, op.to_string(), rhs);
        }
    }
    (cond.trim().to_string(), "╱".to_string(), "0".to_string())
}

/// Strip a single layer of balanced outer parens, repeatedly.
pub fn strip_outer_parens(s: &str) -> String {
    let mut chars: Vec<char> = s.trim().chars().collect();
    loop {
        if chars.first() != Some(&'(') || chars.last() != Some(&')') {
            break;
        }
        let mut depth: i64 = 0;
        let mut balanced_at_end = true;
        let n = chars.len();
        for (i, &c) in chars.iter().enumerate() {
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
            }
            if depth == 0 && i < n - 1 {
                balanced_at_end = false;
                break;
            }
        }
        if !balanced_at_end {
            break;
        }
        chars = chars[1..n - 1]
            .iter()
            .collect::<String>()
            .trim()
            .chars()
            .collect();
    }
    chars.into_iter().collect()
}

/// True if `ch` appears at paren+bracket depth 0 in `s`.
pub fn has_top_level(s: &str, ch: char) -> bool {
    let mut paren = 0i64;
    let mut bracket = 0i64;
    for c in s.chars() {
        match c {
            '(' => paren += 1,
            ')' => paren -= 1,
            '[' => bracket += 1,
            ']' => bracket -= 1,
            _ if paren == 0 && bracket == 0 && c == ch => return true,
            _ => {}
        }
    }
    false
}

/// Precedence classes, lowest first (mirrors `_BINOP_PRECEDENCE`).
const BINOP_PRECEDENCE: &[&[&str]] = &[
    &["|"],
    &["^"],
    &["&"],
    &["<<", ">>"],
    &["+", "-"],
    &["*", "/", "%"],
];

/// Find the lowest-precedence top-level binary operator in `s`.
/// Returns `Some((lhs, op, rhs))` or `None`. Tracks `()`/`[]` depth and
/// stops scanning at the leftmost top-level `○` (call) — everything from
/// the call's function name onward is treated as an atomic call
/// expression, so operators inside call arguments are not picked up.
pub fn split_binop(s: &str) -> Option<(String, String, String)> {
    let stripped = strip_outer_parens(s);
    let chars: Vec<char> = stripped.chars().collect();
    let n = chars.len();

    // Find leftmost top-level ○; restrict scan to before its function name.
    let mut call_start = n;
    {
        let mut paren = 0i64;
        let mut bracket = 0i64;
        for (i, &c) in chars.iter().enumerate() {
            match c {
                '(' => paren += 1,
                ')' => paren -= 1,
                '[' => bracket += 1,
                ']' => bracket -= 1,
                '○' if paren == 0 && bracket == 0 => {
                    let mut j: i64 = i as i64 - 1;
                    while j >= 0 && chars[j as usize].is_whitespace() {
                        j -= 1;
                    }
                    while j >= 0 && (chars[j as usize].is_alphanumeric() || chars[j as usize] == '_')
                    {
                        j -= 1;
                    }
                    call_start = (j + 1) as usize;
                    break;
                }
                _ => {}
            }
        }
    }

    for ops in BINOP_PRECEDENCE {
        let mut paren = 0i64;
        let mut bracket = 0i64;
        let mut i: i64 = call_start as i64 - 1;
        while i >= 0 {
            let c = chars[i as usize];
            match c {
                ')' => paren += 1,
                '(' => paren -= 1,
                ']' => bracket += 1,
                '[' => bracket -= 1,
                _ => {}
            }
            if paren == 0 && bracket == 0 {
                for op in *ops {
                    let l = op.chars().count() as i64;
                    let start = i - l + 1;
                    if start >= 0 {
                        let candidate: String =
                            chars[start as usize..=(i as usize)].iter().collect();
                        if candidate == *op {
                            let lhs: String = chars[..start as usize].iter().collect();
                            let rhs: String = chars[(i as usize + 1)..].iter().collect();
                            let lhs = lhs.trim().to_string();
                            let rhs = rhs.trim().to_string();
                            if !lhs.is_empty() && !rhs.is_empty() {
                                return Some((lhs, op.to_string(), rhs));
                            }
                        }
                    }
                }
            }
            i -= 1;
        }
    }
    None
}

/// Decode a UAGL string literal payload (the text between the quotes) into
/// raw bytes. Supports the C-style escapes commonly needed for UART/log
/// strings: `\n \r \t \\ \" \' \0 \xHH`. Other backslashes pass through
/// literally (the backslash byte itself, then the next character is
/// re-scanned normally on the following iteration).
pub fn decode_uagl_string(raw: &str) -> Vec<u8> {
    let chars: Vec<char> = raw.chars().collect();
    let n = chars.len();
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0usize;
    while i < n {
        let c = chars[i];
        if c == '\\' && i + 1 < n {
            let esc = chars[i + 1];
            match esc {
                'n' => {
                    out.push(0x0a);
                    i += 2;
                }
                'r' => {
                    out.push(0x0d);
                    i += 2;
                }
                't' => {
                    out.push(0x09);
                    i += 2;
                }
                '\\' => {
                    out.push(0x5c);
                    i += 2;
                }
                '"' => {
                    out.push(0x22);
                    i += 2;
                }
                '\'' => {
                    out.push(0x27);
                    i += 2;
                }
                '0' => {
                    out.push(0x00);
                    i += 2;
                }
                'x' if i + 3 < n => {
                    let hex: String = chars[i + 2..i + 4].iter().collect();
                    match u8::from_str_radix(&hex, 16) {
                        Ok(byte) => {
                            out.push(byte);
                            i += 4;
                        }
                        Err(_) => {
                            // Matches Python's `out.append(ord(c))` where
                            // `c` is still the backslash at this point.
                            out.push(b'\\');
                            i += 1;
                        }
                    }
                }
                _ => {
                    out.push(b'\\');
                    i += 1;
                }
            }
        } else {
            let mut buf = [0u8; 4];
            out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
            i += 1;
        }
    }
    out
}

/// Encode `op dst, src, #imm` legally for AArch64. AArch64 ADD/SUB take a
/// 12-bit unsigned immediate, optionally shifted left 12. Values that
/// don't fit are split into multiple instructions or routed through the
/// X9 scratch register. `imm` is assumed non-negative (every call site in
/// this codebase passes a stack offset or frame size).
pub fn aarch64_addsub_imm_lines(op: &str, dst: &str, src: &str, imm: i64, comment: &str) -> Vec<String> {
    if imm == 0 {
        if dst == src {
            return Vec::new();
        }
        return vec![format!("\tMOV\t{}, {}\t{} // imm=0 → MOV", dst, src, comment)];
    }
    let high = imm & !0xFFFi64;
    let low = imm & 0xFFF;
    if high == 0 {
        return vec![format!("\t{}\t{}, {}, #{}\t{}", op, dst, src, low, comment)];
    }
    if (high >> 12) <= 0xFFF {
        let mut lines = vec![format!(
            "\t{}\t{}, {}, #{}, LSL #12\t{}",
            op,
            dst,
            src,
            high >> 12,
            comment
        )];
        if low != 0 {
            lines.push(format!("\t{}\t{}, {}, #{}", op, dst, dst, low));
        }
        return lines;
    }
    let mut lines = vec![format!("\tMOVZ\tX9, #{}", imm & 0xFFFF)];
    if (imm >> 16) & 0xFFFF != 0 {
        lines.push(format!("\tMOVK\tX9, #{}, LSL #16", (imm >> 16) & 0xFFFF));
    }
    if (imm >> 32) & 0xFFFF != 0 {
        lines.push(format!("\tMOVK\tX9, #{}, LSL #32", (imm >> 32) & 0xFFFF));
    }
    lines.push(format!("\t{}\t{}, {}, X9\t{}", op, dst, src, comment));
    lines
}

/// `LDR dst, [X29, #off]` with a fallback for offsets beyond the 12-bit
/// scaled-immediate range (max ~32760 for X-register loads). Big offsets
/// are materialised via X16 (IP0, scratch per AArch64 ABI) and a 0-offset
/// load. Not currently called from the generator, but ported for parity
/// with the original public surface.
#[allow(dead_code)]
pub fn fp_ldr_lines(dst_reg: &str, off: i64, comment: &str) -> Vec<String> {
    if (0..=32760).contains(&off) && off % 8 == 0 {
        return vec![format!("\tLDR\t{}, [X29, #{}]\t{}", dst_reg, off, comment)];
    }
    let mut lines = aarch64_addsub_imm_lines(
        "ADD",
        "X16",
        "X29",
        off,
        &format!("// big-off addr ({})", off),
    );
    lines.push(format!("\tLDR\t{}, [X16]\t{}", dst_reg, comment));
    lines
}

/// `STR src, [X29, #off]` with the same big-offset fallback as
/// `fp_ldr_lines`. Not currently called from the generator, but ported for
/// parity with the original public surface.
#[allow(dead_code)]
pub fn fp_str_lines(src_reg: &str, off: i64, comment: &str) -> Vec<String> {
    if (0..=32760).contains(&off) && off % 8 == 0 {
        return vec![format!("\tSTR\t{}, [X29, #{}]\t{}", src_reg, off, comment)];
    }
    let mut lines = aarch64_addsub_imm_lines(
        "ADD",
        "X16",
        "X29",
        off,
        &format!("// big-off addr ({})", off),
    );
    lines.push(format!("\tSTR\t{}, [X16]\t{}", src_reg, comment));
    lines
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ helpers.rs ◇
║  kapsam ─ 15683 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  faf37f4e1a1fc879af351944013e29d4cc1ce7c68ff0063a2c48c743d6815fcf9b522cdd4ecad7b7e9ecca4c97042ec8519d3d9086a707db8c0d40263c13b004
║
║  baaff96c697ef5b546a4697e1e1fae659b0ac64140d98dff074b405a4cd27ace9f02c14635e35b741fcbea94d6ee454d64b85ebb58ba479b2117f481e6b7ef3c
║  ed8bb734d6543829724be3146e44b81283134b0266c01dbfd21fd5bed8f8f7c10506c536231bcf3590f54c24459b56f4d021e8df569d18ae56d27e46b3c331f0
║  c8aa5f7272f9c847a1d1a05d12d7d6c1cae597c79dc1552878791abf699a802cc3f5445c9c16e5ebff4f13fc40cd2779337163f3341dfb97c97e2a5ceae129f9
║  9e8d2e1467a98523bea60103449b6630015ad760149f15901c48e67bb1a5af219866a3fcec903747bdffe15ef1c4fe538345fd4c207b05fe00c94f2cf03dca16
║  42414faad6036b2c93738afe8883790cac7f44c1c8401d7e7a3f936107fd35f004dd9443ae2aab8113147f2c7c3a4409a003b0577d34c886615dfee72fd2eec6
║  8a8d7191eae164cda2319f6bd4d265e90556be91e90e794afc87aa609ea1d0ed07c433670214d2f66f72b47b321d848f716f0620fbe9a61a7220248481a9c5ef
║  b301fdd7f4d2273666783302cd7c9b9cfd764b10acbd1864bf5f8618b0c1f34fbf011604da53895d35c95b886be10383d79f86c65432802a509a0ddd264101ff
║  e408132fca89acf87ed1ec3178ad76f99a7dd7c4da9581887be3060f6036ae3e6e28b0990aef79892efca91a039e530c88426b6d1a4334348596e73a0745790c
║  f5eefefa2236ddbee12c2697a8116068c4de5a52f14bb47142eb7ac5345dd834afa6ced7f9f74deff26110cb0b3f63d6a704ba18c7ef68b4544b3158148e1bc8
║  c60ee293ca9dd6a2bf500492b421f54ae27e7ea8cc8ecbde2820e1c3db118493a6599f674dd25eda3c67d7ad3a16f01d33ce0bef38205c7e3bcd22a86a78095e
║  e6d06d257a08c4e86ecad0527c7f5aaead3b688410baa32d01922caaebc69dda4e8fc7aea59ca755f58a429de2210473126087a6f2bb2aabc45284317dfbf1ad
║  679bd2cd3cbb6805ba8722715e71898ea383fc8eb43102f4e7066058ce4eec10247986d058b424eaca70497d5df4c3b2e138a01304dbcd8d40dcfee81db682fa
║  440495922fa0f4ccbc5de9cd10389915d8b22ff2bebad95b9f4a472f47dd5897e41b95d79197d151a033124a0ac2d94350c6ae794f1e282f8402358bf79dadaa
║  674a4091f5e74cfa57792dba7512103c241cc34c81602e141f98f2f30a067a29e1b6be0164e3e5aa6eb3570a8b5ae5690976b81293bec69ca1b3101f9c13433a
║  38b5a2d47956af32e3db82a69b9e325bd2285ab312bb9946d53dab11c207cd1ef22b756e9a9d91967af2f46d5a35e3274c269cd1504011f29eca73b3cf5d49be
║  444f50f60deff0f968c00fd1f2bd19d788015edfbb9d39dcd95c3b869d56f640bdef50a15dc9ed969baca7a69508a3d36ba8f3afa49ebf9aa4f92d1121cdc078
║  13c7a51b876c56894b1715fc751e42c0e1c5e0ff49fe40f8df695f0212a905b751716469c323a50d83b7193387c55f7429e87f94d9ee5a7d4e5a39d4fb0b778b
║  5b48e5d91a492d916cca78e75183fb8d48d19cecb3e7be8c0a1bd626702d4e216e286774f1db34730df840922b80907965736cd1afa2480fd53ae84581566fe8
║  874927efa65374e69ede2fd117e6d09c033ecd9f365fd0620b3acd0782633dc15fd55f8557a64d4736ffa5e22731f4f37704b72463aebee10e8f4ef36591401c
║  e75db000a8786473b03dc26d4716a127165d73fb7ae5e6f04133aa8e57a14b70fe15940821d37200e189c5a2106b0ed68dff3996ebfc33c6e8ae93d5095021a7
║  9a2672838da29e54a7bff0da6b8b9bf7e58ba6f173d1f2ce1cb1f35dbbaa3cc2ea21df6e72c619ce7da9441634a496b1a2c8eb23cd4cb497a40ef44370dab423
║  3189f3b5839112ccd657b37967cffc3ace398c384d23e7107377796f7c422743d8b43cd23cba560003813f00ac2b0fd513d5dc0c8328c467ebd4feaed862a5c5
║  9f35630bc99b960d170fd4ad61cd97e86f94b0c6bcb70a6e88b7805a7f3b972a00c91d4408b666f6c7c99afabb2377fe9c4f841e41c4b888712c4f22658f29ff
║  a761fe832b77d632f2f71ce4421b8860ddf0e9f63c9654dddf27f7d974d9609af1084fcfdf8b7525513ec4b434effbeded48c1006113d38708cb2d71bf0eb2b1
║  6e1f40ac02631963b4d2aacd042815d15a257126ce75081920e076cf3027385c72bf6d31fa36d7a18b739d274ebf8119763addbde68866d1ccf20c111ac0ce49
║  650e5ef57b8bb0175e4294cf0a1391b2f20d7625211dc2ddc08a5592e47b94a74efcfe13bb9080eae92d534172f459976aa3767036290513be4db4b810a72663
║  ca7a81e063d9b716a4a53bbb1e9968c446da42019ea93e260ba241875cace8426a1dd52b8a064208200517eaca4496a815677bac920d1f253643c61de7d49427
║  67e235aa708c9d56225c6af17fe1b4935ee94459abb971bd9392ae362d2767f4aafa499443bf042f40266eb98bd20758cd88c4b40823f1468d1016e88243829d
║  0b39cf56f2a8b45ff9d01ecd560c1ed86a4be31cda6d3b90e5d35a2f9b63b835609269b5812d04a82f2083fa66f046f34ab1155a6c77a90f248884a28acb9027
║  d7cebfb2b527905a74d6b2b94c5250aff1dd5eeee53638e67738dae03becb4c203048d6ca4aca29d6a687169cecc686031c465398c03342799f09ead2fafd706
║  e118a7e73b0e57068a4b866112af85fb8700948511fb2fa444cc6173488b2e7aa73323170b12e85e4bd72252a4dd6b5299327d6d77c37f0d97d9b74da151cf0d
║  f77142aa26289c1b5b131feb23347f750db96b40d5aeb8ae4fa8bf046170c3572159788683e4bb109c2b1863590df20adc311a79050cd1080e7ea49c5d15f7a5
║  a1accb24068cf7f9e95b5b4570dd87381cbed0a555767645ddc2192d3611d3bf4904be468665efba688fa9916c3464067788ca9ba4dc5d6eb7b32ede600ce3c4
║  2a222001dd302475087c29e5965dee7231e156c4123e2ede0fd0183a67c85c2e51ce86859e3c086075be29829b585fa9123a89f6f9a3107168abb9773c6215fa
║  3f460545937e7b24e9012123d37e3e586182cd0a95bfa07ea964a88c870c9d42677969f8109f1cc335b704a96d3108fdc4070ca6cccfab760906bb19575a727a
║  4e4ee0ef74e10b2a92f841c71a264faab0ceb4c0bddf1be234bce282680c8b885c98ea27a6777886fde002d96685fe58557adc68e4d42b572b8aed6ed41ee095
║  3674b2e74f21ce21f85ac1dd3ebe33354d5067987c91a9d2bcd9633ba160eb720f739f82a3bf69deeb532c9c1adb3a1994c1f01f889ed032bc49f077f415a52e
║  b7a68b20dc42d8e5494cffbba5e98108739fda9fdebd1eb2f118321a855cdf39c783a6f3fdf8fdb34f638e2d0c994988b52979cdbbf2dbe7615eeeab0433aa9c
║  52af1627ef953ccd9685fd997e86abafe7be6e5d4f5d0b334c3e56a098f4aaae7e24af05c20fbf98991399d673c43849fae3d528410e15f291a441b4b3df737f
║  1ac67bca09b0651102e10d772372275918fe6b4b7ecfb2862a56d3ce7118ca0a25e7702c016280e2473bd64771ee6bc0d4d0d4aa425eb9166dca8d1ef8c68ed5
║  f92c656a8afa97ddb98ff1170596b4699eaf1591a65af83509b78a723562c2ed0a37982d727445cf7a13e685855941e7fa1e6524886211925008332e06001782
║  bda20dbcc9217a1860422f861db2b28784aff990c97ecef94c4a4064ddca93e4cfa985d15517fa11ad93d92dbe5ae675d4914be16b49b5e355b4d59a74924ad9
║  925c4a67ce5c05607d4198ea6f44c7b88f5db5b9e53a77cf8d136f2502f8344d5ae098448f7f1670c30e2b948ef2a73d9eafd5412f2b5e84fd8d01234eeff1d3
║  e1ffe84ec41543a23f16819bb5142b4d743c0b8f9694d0aae1b48e8fee044cd8341e9b2befb88f8a7e4d1abc54c3fe10aae269281ba556623b9e31247f85155d
║  db18c1978529f5f01a782c5ca91ad471d0b78a7605919e7e4f2b5f4e39c64ace88e7ceb2b758235a87c1cb1d1dc6ae6b39cf4429fac0771a38c9201db8cfcb24
║  91189bdf98c30279ec9f9fe3bec6596911491d19a5b084867c5905ab7f05c6cb34d6f307979af9a5bb1087590857ed7863bfabda7b9f5c409137015d7ed773d8
║  9fad9f49a3d3349eba116d050168a060507bb406738cecf80721cecac90dcf1d1def6d06438458f858a0d8ccf644aba0a2a0c009739362b9d89a938b4f8a741a
║  484ba1fd01e0e1fc5b9bd2a37cb784d6eace2f023dfe978eb7a5f893654bad2ac25cbce91597ebcb505c8eb8781d6d218016868286a546cca07f1f7ca6f6827c
║  ace5158cf82228cd18e65bb1028ea5d6b19928c590831ed12ff04a1b745266d81689eea44d1f781dc83593a41a6e6ea5d30d94f0029e30c51967568778c99d9c
║  4471841e4cf72819fddd67b892c7f34b6b412e07774d5f8c6653c3ed3b8b2e330aab957187b98828b2f8dee8a6bb9cc7cdf8f6cf3a8c6a90f5ebccb3cc1a59cf
║  f6d12cfc19c7bc5638826148b94e71a1a3f0a62769430f39069c94344266244219ff2189bf75b91b0269b551a31301f23c3127b830bf445abd1372618fea51a2
║  f3c003318512382def6ec93916aa8026ba03e3b7ef78dd65baa7b324b10bc7690921eaca074836721a5d483be0341bf01c20ac35aa477463bc0d6eb358cd9fa6
║  04d13141a107533a242682ad805b594a506e54a09955c36b638e018c66a06d0d7d62eedbfff34e4a2629821ceaa86dab545a3cb251470ce04ebb3e58a7a07718
║  50c07933875e8a2481aefb0b8a6f6e2acec09c156b55abb810e37350a78149c8cebca7088a714e579077358454ae233ba227b8f52ee32159f0ecf486f8556c1d
║  fdc4518b9437de8c635e47a4d336323a95f95e4ee56d1ceb697b78908641eafcead4780c870b96187b2a12a0d7f2c9ebab76bd17c8bbce9354df861a597f88b8
║  90dc7fa7fb51172e45940fa974ebc70a02b2be7749ed76b9f2f681b67a4c37c8fb4d1be944a1c4a35a84c32e211573307fc18de2dfdbd6b59b2a441b333dbf0f
║  b400090e4bda2aaecc310e2d901c350fe72d8702ca6e69dbfb9721a0a0cfab2705ba510e4310dc6268096d9f8c17b6899184bee7c9db4312fbad3a750c232966
║  cdd5a2a6dcdb3875a55b6769e498e6db336a9f941915564f890b72de225a34d8dae806c2dd9d5dc50590faf70a54af0fafcc9bb9ae1f4a1e413bbc74a3ae2e64
║  b78c412ff14bc826058f754345924bca464579f0b8bdeb61c6ef850c63c3856fb941cbc2d2b02612c20aa62fd66ed1c3bc9cf2c6583f5f2d9b1a7dbca954cb80
║  66fc8322ad0b2cc4c6ea61df20f97f60e3f96d590f96b78745606b388c4d339f65620956db52c109a01eeb78259af9b8f72945de8d0971e2a6fffa13efb443a7
║  139adbafc22dd47cdca537c5ad36e1b5e0f3dce28dce0b5a1c39dd131eaeab1e0ad7db34032a1de7ed74253ffcc6fccf84b6b764082d54d2cbcd3c02cce80b75
║  816a01b6681376325f9810b67d12ab6bc5a042930085fc3ca8595a570a632d48ab9673d5fce2741be6cea75a972bad6db7af3ebd31c48ce6c9a8079e121ed578
║  3a86896df5c12358c34b89493561b9b415c8937de448645ab3fccbfb9af8b3c2d35cf9bf608175c1e58f1deb02400fb4139d68ae53f661e3af20bec6952021bc
║  a0a2514570242d3469adf165583e203ad92e195a0ea042bb5b5cc0b085bd8dfe8420fe15ac16e8a789c0484a4caaa40465931c7d16fa791441c879b4ec422584
║  ff83cb869367cf6d39c6d26177af1508daab899a9c8472e835aef284994c49cb59f29ca5ca0ea3e6cba0de5626a01b536f2c88ae1455fbd3e9cf4a95e6cb4f5b
║  a17209e201655733b61667a41b0ed77e3251d8ca5fdcc2f84e83c5d791ac9f758cf8069a870cbb1c89592a85a6df06f747970c5ccfdbe94518850ea5f0a452b5
║  3886dc604e96c32ad6a6d4837a4e2bf354da9782637f9a5987d29646669390d2f5313472e98bd601916cc3b1ff33c6c60b0741bf3fa33b8db6be5ed39806ad25
║  a9249fae8a961b29940d6cdf642d681a0a96e68a22a4f12ac1838fbc0f1cf5dd46b46830720ebbab7393316bb0780d84620ef01aa0fc6812fad122b2b0d3bac5
║  57a9fc73f08b82914490887f5f44569abe954f3759f03b2ccff2de3b85731e15fbab45f5fb5bfceb98ff40b0212d7ad890e09af0a6bdc917ddc8bd83d5b3e838
║  5d3a7b09b9f6b45a0145733cfd6f5aad4c05eb245e5754a580bc71cfa200afcf2e9f055639dc8bd8c134f3e8bc90923a71d85556641ddb4b80614fa7fb1f0ba2
║  1f2ba98b691bff4748ed77f9f74d960804a1c4100dfa0c1e53e096955231ca19baa3ee80f80d976a849545163d93976b8a8d4e3759c20cc5ed24f2dac080ea27
║  1a282d567386959fc8d3eb061c4a68a0a6b7d5d8e3031f42717da4c3c8d8ebff010828356a8093b9c0d80a74878dd90f2124525c7fafcbeb3044628086bed4fa
║  00999cb0f80000000000000b15202a2f384045
╚═══ 1 ═══╝
*/
