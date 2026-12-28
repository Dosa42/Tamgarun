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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  133ef14efbbe369ca64759199b52b8a6c67455c40af5f2d5bbefbea344d1c59ce994560d0b9cffb499e9faac2791fa802c078ae11c8b5b931644152b8a612403
║
║  e1c466ce0220aa49dacf12370c5cf9fd7c79306d91576f455438d96abb0fa1984b69cfc47ff3b835676c7a4102231796baebd885e65399565a53403e28568694
║  371a96018342438f09ba63f567ccb2ac34f8e3a3c020673137ff02187b087a31107654b13b3b0a64aa8c09b9de914f778af139fcbd93a2142c418318169f1569
║  9683ff6c18786462a875e675a7081f92fbcd761df279b119431f422146c58900d47cea688be2c8ae775d02ba2f7d964f53a30e56137c477e8c39f32e12aead66
║  18b8a0c01981a3ada0cdb4f54297a52d5c1fd20bd559dbef41b9f4705f95030fc532bf4b2ef6c6610d5f0417c015c7533cc8d0eccbf1e322b08df76a6840e187
║  7caed73e61881f16c501434d12f06cfec092fa8f3a63478f965524517bca9710bd5d5925e84691dd28c42d13aeec0d3769c89d41615050d7f21b9e10a5464169
║  fbe30ddf8691f92b466a0af412b0a9be1e483729382b0ed0c6bff030b445d5f3fc41fd2df56465ca3ccde870b7b2f156fb34a96189fd7e8def2eea915e6aabca
║  674e28cf0ae21a30094e5f1e4ea309bf676b3f593c038895801a14dd3c39767274ed3de4f0f819bef12f8c6a56ae032f561ee18df0651bb918a35d93017c689a
║  8ec07111a9ea17edc7457b0d4ef327865e2fa3fd788c4f6d1b22e25a949e988a5ab2a2726b504123003cec514b0b47e8386bde21be3be1faf4db3f2f57831c59
║  402b46ecaeb73268d67e6a508814893ca645900a98e1de93adf2f519e32cbc5751adf0390f0247c28be3ac1434e90fdaebd8d8302b8c4a70ffc9aaaa4b16bb1e
║  018d270cdcfb71fdd1d4607b25a7939e3c649f3f77521470afc4011587c91b328333a903883431da4014ac7832dfac5fc10282a66eb1b27892906ee900041114
║  2deebdeb3bea7c992535f58767c5fa7b57105be32c3a0352e426fd5c4c318d6b6788d5a2408f423b30c70c48383ba243dd0ed632814ee40f9ed0b75372818752
║  f932896a8a265e69d6462dad140b9b07014a85523e95b792658e0bdd7ced018225d796ee37ed4fa42b6eedc5f372b4df8db2a778278f67a607d21ccac0a4b916
║  02a8aaa98754ffca5b9d57cf26d4dfa93b1bd78b4ace39e522040fad6517131c910e81cff7cd44bf9a88cfddda8584e0de6e64013253cb56c6051bce534eef81
║  913a0feb9ced23a8d47649eee0fe8ab9fcdc0152126924954931cb3069822dd31c3f8e2e07b4e4a50c2ada17f22524dbf7746ac913d5a42fcda6b29c55e978e7
║  65fd8375d9f2062122cd35fa04dbbc745ff334578da3d955383c7a7673770639c4165a50362152949557d2ab63bb844fb608f9bbc06402031a6b8dd33ef97227
║  9a9bf3fe9b870569307b88458ccc26c1ae71d25569d869dfcde1200cf8e74a4fd5676fb20255f67340b8e06d8e05a010a6813385d84cdd8db738bcf055acc10d
║  9dfb4c34a4f5289d63041fd97c0eb8ec68e211484d9419701b7fa2a862f02f3bb0dc8527392e424740de9ff2d2d94fec48173d7dd6fea1f42c96f49620ed8360
║  e72069bb545fea75363780a0f89ca220c94b36f1db82067447a27e5f69bb39727c91efbee37faa86d78eb3dd41eab9f8e9944c8649afd83b4e0bfb0b08c285e1
║  3b46db61f767bdfc3907f9e7c035bb2210c94ce08628ae85f43d89398890e5130007c2231b376d6c335e206b7d51b8424a6eeb7a5b4c84619c6ba58f9ddb511a
║  86ed7a90646d11d5ce565e1f9cb6a9a557a35e052a9043ca8c96eb89d7217bdaddb1f5898b2096690378212fbb643e9d6d8324702266d004e5acccbe4cc95339
║  2e3fc8f5f4a399fd75efb40b885eb4547cbdf01e81ef3d22c778a7556d1ff6268b14b8005143d0226e71d87d6d6179c68cb4ea1f9fd5499aedbf4b0749b5a2c3
║  87c44a8202b1c681cff16526d5874eebc8eb8f959e16b3fcb800e132cc213409c49cc1863d74378ca2d0b4188d5ef8b2e4404e2bcde28eb94d0ba96305fc4889
║  2d2e5809ca47985bcaf9614b4fa742915425b4c16593436954e342982046aadddd905dfaf4915d7799d62d4af7a6478210263137bb9c3e8336439148303e9f0c
║  5878bed669f167d2e0bd5228548cb6eece70b0238d4d38115b181938cd1202f93f6611eeabbc832e5ccae948b431375ac0be675cd9134010def19625dfe6f1a5
║  a50b4f522e67abdba3f73b2d2ad0cd9f0037c211ba2b20417640ad4be779d21a53d8865508eaeaf3fbaf82f6c9a455257764a9c9194f595ec3175359f5a55700
║  41451824e2d2fee65f3bde7a292520a86bbc651f3c13d13009c8208e2af27869becf118335246c14187da045f9ebb8895e993e57faf349b1de77b9bf3c9017f8
║  d9c6feba48169d72e026f732fd878c05298cad3fa8c7c30ff821839f5c51d386de0eda65901c7545ce01b03b420d65b6dbab23df8a06a626e8230b298571dd7c
║  f1c2c152830609e2d527ae9e01b519ad1d3558a5c8968852d89206bd91be1d39dd4af300ce14be62a73e94fdae40c7a23eaee0980cf76059ecbcbe67fd05ac75
║  13c554ca62a4832a24e93cf8f0fa3c62127ec3b9593ff399008b862692a3400a6058287bc7ee4fe068bd86671de63cea80a5d09fea04b1eb1567a8da9cf76f01
║  6c1cefe36786c8408cacfb75d7680b2347fe7dd8ece123e94500c9ea6080bf3d7e7afd253be7c0f40a20bc378be4acf46675bcb38fa5fa9670f9d21f9eac3fbb
║  c0d4bd7a2ef9f1ded5d1f328287ec897c4c438bef52d7c81cd277fa87a6f84277dc06bac141e2dcaf93695b03d7dffbdd033032e76d3db42ec204be3631e3a68
║  5db4aaeb4551ea36b54ed20c9f4059c8c78f724e018b279596c9ab4ecbd24dc398be343185c75a4bf172edb1d85cb47167e3e38d7115a48215d8b1cbda24d799
║  e99e079a812ca614814036f09b36168d3e89a383e4f89be691e981a193bf1e87df491f10f4aae9498b71e9d2062d7bd627435bb812586607426a9b3020b5410a
║  0a59ff1acc55ed34242394f1f9daf835f12d0c2a5a0dddf2af6423236cea159642ca1fab6dcdf26b4f13894156b2ec1402d31b81cc6b79feaddfedaa7076b807
║  cb7c11739077b7dd1292a2f9fbac2a1be512038e28a890b1fd25e49377d203e9ca22882f474b625f295a0bffe95aa2e22a0a0cc9906817149c35f21d463f75a2
║  7fa8d259a730096729c69c4324893bbffee7270289098802d301b83637775dd8393ebe544925927bb183a650bfc75cb558653b66dadf96c47307d1455f99b2c0
║  9c492a8ecfeb479cf890f2e59f82a7440e19a5c64d38b579023e0e631b8e4ebc1a87c62dfb4e9e351057e3bf46fc621600306116aed6b58fb866adf1272e92c7
║  5f420adbfd64ce17f3a64b50df28d2f4d90ea12ab233ac3bf165738b89fd347fc815145be1993cdaf821263900d5bb79f8e022ffad3d9bee1c497c5699dbe83f
║  60dbb8bdde1057435592c07ea7bce39a7ac5dbff2094bc94e0d2c45b6b0eb7f2442b193eaf0289832ed759c92b215e9a439d32b8339a9400b14144c08a8e4f7d
║  fddbc265e57a51f642e4cfe4873dc437031c7c8ad339a6c53cc840c32c5bfda66fdc3c281ec159ea77df53e601d113595cc4b451174ec31f8781f9dc2cf94f4b
║  2c8d7bfaaede8d669617aa0a09da554aad3e723dcda45421fc11268afb64f2903254eeec1c466a6a56e1899c971d7e08b847563c64966d2e843c2a16c1e4188b
║  91c719d10ca66f87bc39b86b25072326e55f9cc204cddb540d9bd27397cae8956c76938f7f2eaf960451f9163a7b7d2a9312daaeb8031ae085e60e5333e7b83e
║  3754f6b0d3eee22093a73a41f0fd9b0c301f70c5b111c262f0c30ac4cd93304786b84230c7fe4a385d06232033da7887951f30abf5fc85e239faa94b6577a463
║  7252c7c635a734962f5b9a5717c1154a6f7890e842ef929132665e6a73b9cdd1dd0d6b8e9f753324e24fe0d767289c40aa00f17c02b361766c50537191e0d943
║  d41d868b8f3928939f81daabc52240836f4efd86636e7d18fda637e402c96d04438f6e3fa5d31c1f62bdbd8c8ce10394480c8a6231b65ef2389b17ff53973925
║  54e6012d9edc7f53e6171b1fcc0c28366a9837c3fc7bc75d0628da90a1f237f0b16b757912c3f20c67467e190f63b4ea509d779956c6efc707e7f13c5fcde073
║  0364fa7d13e05d5ad521518ce8bcc0b91032b8e44b528b9190da25bba40373949fc70681370b87b09a37de5a32c3682f1e379b166f2b5d9a053dc1eb8419c8c7
║  9dae2d1713351200b866d612559be9f5bdbf81262666b0fb1ffdc6950a547fbc991e9151ba925b5b6c151988409d06461cbc2a4c6c2b5866ff685593030832ba
║  ad64ba3bcc0adda64baad681bd8f5d02b42db44963bfab8e29c0c78ff2d2494ea83945f8cd57aab6ca076fff81aaf162e988a2f0fb9da1e9cb69264f2970794e
║  92526cbe54f42e9e14919c9f7b5984c8e5044bcde6d71128e49041bddb501ebca2ca632a6e36e6d83a73b7d4266098e2ace40d19dae4b8e6fab3ed5084760abf
║  4233844205a23d63c617671c52a0c8a1c226e351fd41605ba11a7bd935e9b5fa00bb88928763efe5ee61a5a702bcf33670c36cc52e5b95c23ee365480d14b53d
║  4349c86ec13015860bd53d3cc32c1e2598160bd4a49572008cd4718bce5377892df516a34b2aadab9543a26a02eb91fefcbd4962e530950e87a3246c50257049
║  cd857ae950a35d9441b5cb8c87de797f32125e4c3fe4138c6a5635c89901286847d01c0655eee5fc674ffefeae70e9a3a4bf9afe2fb44ef7827460d53b417e3e
║  09d4ef9cb5a27f7fb1daba69137bd288185919a6afdd6b53988cf0e5eb3c0e61ec4dd9a14c8394c785e11932acba9757e80c9d21b13c364ad97812e7849eccbb
║  bec028fc48e2db3aa16073b8db2cd58c1b040d3589262ddb2d442a16d04758cfdd9631c466fa5358219612fa19eec45bf1059137dd0324f169ae7896dc3cabc9
║  a1a04207cabfa869e149c99c81759ded1f6f6502877dd2b0d211dde922603300b6b20a7978c941e1cdfbbb0e201aa36e27463ca11a8a6e40499fde9e95ecf159
║  bf624dcd65b59cab2908b9996258406eaff98a21c4c377e1b4892d7ce25462fef72e78bfd64a748141e93c07fe903529e0da428619eaedf968813c9c666b5f2b
║  e95eabc8ac824a14ff393d607c7c5fcf4eb585d61a5a5711a39f004cdd3d805a4f8cf8efd07734ece5677f80a148dd2f47e4ff09e3caabc79895f83914d24029
║  03fa8699430569f7b292e177fcb4e795a26a4443d9aff6f92fd70c40fde2fca4feb44e49d7e21b8c0eab2d38dc07f137a730766df54c43161463e8a8244556a4
║  93b4022d385c776159aa09116f6423709671cfc8e0767aed387bceebe5c80c9710ed90cdc166672c626bee1269cbdd50d472ee21d4967504205aa2dfd766158c
║  9a867c8ddeab4469d5b582c490aff92118d3018a6349e278e9d0fefbda46a69515288a234a52afcc1b685b65e2652204068c5f47d54ca0559c06f2dd215364b6
║  30704adef96ca48baac9b2ea671da0cef8f2e539a4b5e9aec669364de5286a3a7fe3bb20009b4c7186043d0d76e1d2f3ed29ece338d8bb4144bf3f49194b9203
║  8d3e45596ac621a76c2922b7e8fd521d84190a3c4444949a87d48ac2b4b52771c07f401a8c5e16fcfe843d4cc37e6cafe2d10c2b69f3d9d238286647f5948b83
║  105958b4b910f5db11298b56371aaf69bb429a470d3144b42eaabb7c61d603ac6ea164da372db8a9625f2db47ce63d75c65b1651e3150f570f2eaa03453aae59
║  29126d002e3d7888d6d82022135e1ac7df3256d822a918ed7f2ef98e40a5f7dbe55f4bc37606e89b14cad65a4cdb263fdf9ea6d801eec0733983353266910b91
║  68a26a4861abbbf093f555a9311e0259f431a5169fd625b794b5fb9e1d37d841f7f611b4ee7158bbd70d8e11a7cf02be4c4c636a50072746c6dcc852f7c43107
║  af13c36b1da4d1e052cd3938decd4452175486218172a1dcd43f34320ef5e5565a4ab6bbe85d7f2dd47c32be66b45068dea7e6cd006fcc3933c78e23094bf440
║  40a1e84e599e13043c40bb253da98fc58f39db644c92b2b9776a011fc4c1636fe40cab587df5b1b0ac83c3d9a35c5b64daca02fc823e28d301afa71d6a7ac719
║  103b80515bcdeba88f350da283aa8cb55a3c0c173201574ad6fd2b32a22fe7668d387b648a4d91aa78ddbb7afdac51bb730ddf55000bbccfc13dabb4847f9c27
║  75fc30486cdc9b75ca556b435f5848621c7960c901c9df802a384e1987823e808f551f0e06790f2b88f46656925381e71163b99dc4622b3a83cb1d21bc81aaf7
║  456c4f19086f13ad8b83f422d8c9db50595301c8e59f606777b62647e33e8781f44017d5712285b4134cb6a6189b95c7d7882c1ab191bdee587a9cd945fd3291
║  56828494b0d0d1f7125b70738ea2b3bce2ff081a1b424d5265959da6a7adc7d8fa012e30535b77cee60e526366719aa2abd3021d30366e909cc02b67a0a6b1b3
║  1c206a6c72a0acd700000008122129323a4048
╚═══ 1 ═══╝
*/
