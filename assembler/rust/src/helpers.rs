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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  09c157060c1769bed74a277ae8830e6fe1ac5deaacb7166e3b04ca816760996ffed521a36c31c5f79aedff3815c395b22336e5ced78c3fd6a766905a908ab208
║
║  5397ada5ff314e0dde799baafb01ff3dbd240ff3dd6c98aa2a55d7688c09b22cf240489bde44a5194be86cba39d714013490b258ee1824b689b4ca77306c102c
║  611b358e12d9823dc20e45efeb8742cee99796cd631736ef921d3a4bccc740dae759c59326dca40be964d491c88a7a521fa653690a8583bf270462a815595ff7
║  9054f186c999ef64aa78e007935ec530ad873f30a8b598c360eb75a3bbd98a548cf2f41fb79352a39552ee0e83466ceb24afa704d611029186e4c16e236fd8ab
║  f99443221a3dd04d9ea8618864d2eb31b4546fd02a17591bba94e3e141b0107c61278c6d4bb41a69ae3694d213903d91a992b7b293881be914704313a31ec13d
║  c4b9f1d6ffe918b2cd2aa9d585d9473d21d19faad44b9b0c920818b7c45bf30176f139e04fe65e5d4d08676da77359bf309ddd29bd1455cb9a9e1cc335771d0f
║  14a190346af9b8307edb883116ffbf54db9712d1ed82278f4de3f0a13bc04267d6cffb92b57d6e2379c564d60b921f265b73f4595311f7a594fc2e4c24b61ac3
║  1a2cb88eb627474dcdc5cd92f9419fedbd7e39dbed990060064cfabd87942932d5973814a64a2fe206084704c8b084ccbc1a34d7ebd81ddfcaa2cb4331841b47
║  e300db85590eb63f78b088d708e4c44db10343fd3055be244f6d0ac2fecff020bcfc233da21ccf23fec387b5afe5819c53ade50812c383531cc64751c0474a5a
║  466dff12743769afaeb31946732584f9cbaf83095bb1c2fd5825a930a86b60ad2eaf9c9830443285234e4f8c598b9d1eeb0929e8f6a10d81d3c526e7e0d383ae
║  db5b32f75e0432019852c990dc328ccc24ced02c24ee605420d8f80c53eea91c55fea2102a441a43500915469266079a89d3e29d727a34878407b66dd7111f28
║  864e7180cbb3bed02761c5de53b51e543085e2888ef2dec5a94158d4f4c77bb6ff353535e07d141390f9325aacab3de0184d479463677f5ef01c7a692b092247
║  122aeae3dfeecb26c6aee3fcb17b9aace5dfb931864f2a8e232142517f78973e141afb7b0d441d45ea85a40aa5333f526b1d5a9deb347fba3423d1457e182fd9
║  4f45f2a5fc72a03da355b6b3a97c853376cd9c4d46a808e6228050c8e752ea32e7d102691b77f8b6e015fc22ca7fd8b90656e9b72d41f8731ebc1747d278d170
║  19d7b4a5d59d6fe0c604c4c85b6154453b57a8798e647e138db2f5bb472a790d8540625e2257d67783dbccd2240c334ee1d7c5a32966d13e7df115dcd37540b1
║  bf4849a91d835079234c47820e8ef01aa27a355f859592390fd33c9b138f929b215d2dede97ac9ed8612eee9da4011fe8722dae50c2965a350964a02b9d34761
║  c1d3875f9242373d1d43230b05caff80c0dc3e6f984ea4b17bf5d56b3fea62449c80b2f36742a516504afa90c9ff713a19ec5442439184030bff34366761f5cd
║  e67dcb6f861ba1420dc939d423949441a1789327aa435a7c28d506ce10b649a919f17f484a818954f8286569f5497837fb20f5ca397ba37698f44cd751d2f5f0
║  6e8a37380e770b875f08cf669b2ffd4ca7874c943eaebcdd595d21bd97223760587264ab87d12a403227dfa3796313c84970e0add40d7a0f11abc0cde2b3984e
║  3dba16453a974481ba543214c4a41602b9707f6e28e37fc627d2f59eccc1c15741fffdbdc943ac5090f42f92154371852cc3d6265bcc453ff2e2acb98b37965a
║  b239a140ad02067eb1d3646c2aa86333052151f69c85bf7cce16f8ea757b563b0d61654226f2d0fd20c9015db48959949beb4f0f4c950c44d4cf5f0b7e035474
║  c1a6d0598226a0d9e48e5c17b069897bd4548aa8cb486f3020ee4acc24a843aa79d7ebb9d01466a1e574d6f42e5c952d494a2de1a12e8d1cca80d88a1fc6f060
║  4cc1258d476706b8346a61b8bf7d42a2cddb4265545efee1ffe1d41f55204d407d0e2c4276775b9341ba4521e0cf5aea158c24e5686ab731a21e69e5a8f50e11
║  81b2a4d5bd6b8949db7c770bf41393395da9fa50b09ebab4119a6b29776b59521c741bcc93032b9f2a319b783220fee0d6ce8b6d70afb3cf9db2f500a664e70a
║  16daa2045e1cd6f94830759ca3c0c2416839eef104ebd5cd55ae54919e3c8a4dede154401c3fde35dce7b5438f2f3e7e11978cfcdc4e29815f7934faaa43e41a
║  1128e99cfee3f27cba3b4e1d34332d69b28c64989d26cc63bbc8b05bdc390fd783647083be3b2c86944f79c1ddf8c780dd72b9f9c60d0ece79e911427f8fc6d9
║  7b95770bdc85690be64ec22c0c7886b22363f6c9d4ec6c55b6ce7563e3c805fddde610b474e3295f3b55cb8137540354a10afa8c16419f0508bf44c346fdbbbc
║  562b3d68f927bd348593b75c4750f782e0b0224d31926f7ba1e6249ba43ce0834c2fb7825b8664b8c6bd2e6efcc0ecccab2f40fe7b7362ef520e6cbd96a6d547
║  8f7bf0cb0117e9ffcc31921b319e8c25357e50e6166ac9c8fba3dc5523926cb220d50bd8a7a338b82dd774dae7b468f2f20ee2a275cc98e80b00974c7820a0e4
║  d4b53dbcdd813ea276ff343a8ab1995aac3845ac858c412ca217d57e2f7f78a6de0a6a1bddb23ee64f222c982abbfc8dbd8980b44bd86749c7a27ff5fd1518b3
║  1b345cd04480faa6da1592421b12a883d3ac6b64c536c5b080bacb5eef7ae0ff085072b6bed6525fbbdfdb57509c6f6cb813213ea692914b75935aae0e39468a
║  16f545b735d2429bfb5831edf347637ffb6b2badea6daf5c503782326d2fd9eee7299f96ec6cd5fd48bc1e0784f0c446415f892371c2425f5718e7b0addd5c80
║  6e4873afa1ec8cd015bac2d0409d374d459d8a42e3494b08ffbf41204f2698971a312c60f1ae40fd3bff5ca3ef31a09ec3f22b3ddbad837e435c34de96c93561
║  fdd243fcf9db502f7f37b4ec5dc8d050622d12a77e79606c09ca648d7affd14600224888a10313e535289e10860d388abaa98304b942949e88e008ed4275bc3d
║  838cec0ee04205775c45dd759c373d6dddce5d2040226d43ba8fe7456dd9f1d7b55bd6e91fe0e89c2d4e4c9b64feb466c391e54ed17d3d7fb9c8842c1af93db5
║  d3c17fc04892c1c3e96a1265ce460668d6a60bb57408e7b170cb2b594a896d92fdfbd9ff91e874f92f85a534215fb529af80aa684cd86770ef6bc714fad5262f
║  b5d4e804c1ce457b25400f01c9c9d2393c69e418b8bfdfb89cb0687898ddb539921dcdabac87b71ab6da7280216977c080e7886b4ad29b88b466c91da6059608
║  a300939566d1d5e5f33f424f07ab2732c3a28c56a61589d926d1e323188cfc6a0f756749f55bf28f7e38c0685c919635fb6a7c6752d1594f296b1e39f62f752b
║  ecb7ff66043a512189874c10f3ea90792608ee2344ebcf7107eae1bc738e108583455c04c8cc7f2f00453f78f1ac73e96ca58e9772698bd972669b25fbebd789
║  1e43336842e4874028940997e936bb49db5626e1b86c079078adab65c781c3189ec0db9007d629826c8dbfbfaf05455d27ac87e537ebda00a0e6bb4a88d94091
║  e6db9b71e68ccccfd68dd42d6a83fdb2ebfef3a902b2c6521cf15f4d0c57308fb9507e16086c524c2ad163e95664ef4ad97260afa44279290d986c852834cc90
║  3158e32a639021652b58811eb84467d50a1505c28dfe7ae23022342844eafac5258a67cc2f82e4b1bbf807e20b3ccd17c48633bdde071aca950f67c5dd8ea3ef
║  f92a9a9a9af2ba7ba0ad926dfdadaaf7c467856b44b0e3bdc2d691729b579714553c5e37740baf1818080b1450dc3b492976ae80f6e3d4f2fe2d8a31d58f1ad3
║  51b7a1752d18c5446fc9a8bba8d910e274a5f1265c4d0352d24d3983100e910d31ca83e27710ccf97fc7253d19b09411709dfc0c5dc9134080a961ceaa711f52
║  579d56f12ff674411b02c663426725096fe23ec67418feb5933c56dec06109fe49eb3441b6331807bfc54dfa3a84a259d1c44448d3c137ee8947052603673d8b
║  a4d93c2f1e3f08c7399cbba0234ac9f413af73011b9e299b6b3609de9b025d532a448b2b30830ac85f38af67d8dfac6ad64b3ae4eab32114d5d2c6ca8639bb2b
║  528664eceb34fab24ee51f83b2b726d3bdc44c027d48f25d53ce16fb67e9fe00f5fdd05f9e6edbc7567d249a9412893075ea5adeb8c4fbc1ccbdf9b3e52cac89
║  ad4cb08694c5ca4c9d57cb27710e4d5bd38e3894dc074c0da8d33bfbaad9addbdc0f415a1b47f69a9ed8f7c190fba684bb10d1c1e3385d81150606738f13f7bc
║  b8424601c21e206d164cbe03098ae1723a91666c871dc938e0f59b36a7b1b65ecf4646705f2cff0de636973f3c379afb96f0987c59915e345d0db061911752da
║  581e3e64409b9cef8320d8f5a20fba430d6c3c2d3f446b378e434f4765161fa3b47d6bc232bd54cf0ce8124efc8628474fb696e866183115a1b88977247ac955
║  cbdb3851962bb04a52e8f8940bce35bf5c47af307d35d000c0cbd71b686f6e1eab35e58ef576b97edf5aa6bccf88612b099b8d77efd8cb830bed8a2434a58ccf
║  124bddc592ed96636250669ae104ff2a5343dc0d2983907cfca61301cad386766b42d8db6ecb3c8e850dcc97ed32b6f1c8fdd342130a10b8e7d13fc2375cd745
║  6b29d7022fac5061b60ca53559862e2732531dcde2c601f0ea010673dd08f1b1d2768d0c84b8429d1012369335f13e263bbe1027abafc8778cc4cbb0791b53c7
║  67d480d31bd619d36718cacf5fbf94053955ce1c18cbfb5aec9d50f723bd1124de59050e5d5167095645ced51ff2b21eaa2d163753744aaeef43279f4c898d86
║  16af65db53aa6c7390e826fb78546f7846600d4bd855c255899c5fc7c6fda0cddfe52667c66acd278c5039f75e3061b08f6b1a168e8ffae79a5069efd92cfcd0
║  04905826b5906d2a3d331fd7aed5262dd500c308990f5e06d656e9d864376b7766a37980eba77b8119bc690164b1b4f4faca30a517f817ce35d3297ed44cc14b
║  9c0bc18963b81010fd53572fa0c26a83120742f3a1caa43e57ca0cb850ff55758b88a2e0fdfef7a6979b4861536188191e6d5115f5259bbd7827351a60886b83
║  09a6c9339c2b812373674d9de9a3ca2029a0b1f40889c305a7a89c42a89e6f54a0fd423081522749b18a1dcc1156967db9c88034f695707817763f041e353653
║  97d07cf2e9b757078c48b521ae6e20127419291045482d72bac690b3926ed4eea2c03aeaf659c4e57cb7f608eeef545c17e41b76385efe17c505c36945a0063d
║  d7ca4d1404d9ee8aebdc3c2a01696201808b5557784783c896c12984855fa6c2d414b42b48b22306e8543f170acd0af5bfb2b21e14b2c67675d30d0ae442aa00
║  9d32bbf3f157b8c898d852fe54dbdb30a7242d910d601f5a1d46128119353d8b28303e6fcc59533d320445b8819e62023754181e2210ea5384c4761257c7dbf5
║  6a959172dde85e22fe894698910c32aaf8c0a10c8e540959989832eea3c63cd6af7b0f04476c8d8385a454e568e2246e1c7f233719cd88def314d90737de588e
║  5b6f2b5443c4cf02aab5e46c8fc7d93623ed238eb8eb6ea8994ba9bf5b00498433636e74f1b5e380728050c099b941de749e4eba88c41c1508e5471b1f18843b
║  2e5cbb6ff69a3f8c02cefab23cbdc3abf3aff2a4851b74a197bce6640f9aa255ab5dfa1a730f4a6f55bc032d4b3c9e1ead4b8d1fbb3ef0c1802f1b31060392f0
║  467350bc16e9331f1549fe7bed5ca74dc74f907973cfade80631d20f386de397d987e7920dcd752931944c4cb45487de76323257387ad18f5264ae55db269e56
║  2af4e6a72e555a01e2693fd0b70942a75ada236a8eb81c353fe3ae58af2ee3f429b4bfcc20fbc2f41a185dc49f4b58a271b1bf0525b1b45c682e6424ffe1755c
║  976422ee39e45967fc2505854e96e3c4e35657793480fda19fb2c75b541d611fc93142dc2e41933ae5988c6cb4a4023fef7679acf7e20a98198bdc92e8551513
║  281e9dd41d39956875504d982b4a1e4f5f2d4235354b29eaa3399319f3eefc6d190e7aad25950ff7759af9ca9c1232902e7baa0cb0d767368dadefb758dbab14
║  e9a8f852e4a258283e07a8962b382efc67794c681075ae4777919683e13f75397bf2bc488a24c254c3d4dc0ffcf83f087dcefce8060b4ea5a01957e7413199d0
║  b4a4811fabf84c16b3cedef01bb434db7a0719c69428563cb3faf24827a7f27c38e8a0a7ac6a2b0d1034c812412314686b9a51dcdbb321c032e3ffb6db0b8ccd
║  d23acd0e450989b0cfafaec013ca4342615937e12a27c49d8fba3e2594b6e47f0c7bd675f77a751256729bb098bddc624a352f60e4fe53721aaf0066f9466345
║  36ad6ade0669f2177d207d656b39b26a83b2c8a261fa2fbce133e323ac8822b02c03136faeda0e681cd43c98ca4a24a7812f1cfd75077d573726019947d3706c
║  3b41545e9ea6b0747ca2a9c80947575f6399a2deea25292b2f57b9d0d4e3e812143258727a93a7d8e4ee5ab5cafc0c2f89afb9ca3236cf000000000000000000
║  0000000000000000000000070c151f2a2e3437
╚═══ 1 ═══╝
*/
