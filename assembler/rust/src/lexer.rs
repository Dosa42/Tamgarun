/*
UAGL ─ lexer.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Lexer — a faithful port of the regex table, `_collapse_multiline_array_globals`,
//! and `lex_uagl` from the Python original.
//!
//! One deliberate substitution: `_INLINE_COMMENT_RE` used a negative
//! lookahead (`(?:\*(?!/)[^*]*)*`) to skip past interior `*` characters
//! without prematurely closing on them. Rust's `regex` crate has no
//! lookaround (by design, to keep linear-time guarantees), but a
//! non-greedy `.*?` between the delimiters is a classic, exactly
//! equivalent rewrite for "shortest span up to the first closing
//! delimiter" — both pick the same match boundary. Every other pattern in
//! this file has no lookaround/backreferences and translates verbatim.

use crate::token::{Token, TokenData, TK};
use once_cell::sync::Lazy;
use regex::Regex;

fn re(pat: &str) -> Regex {
    Regex::new(pat).unwrap_or_else(|e| panic!("bad regex {pat:?}: {e}"))
}

static FUNC_DEF_RE: Lazy<Regex> = Lazy::new(|| re(r"^△\s+(\w+)\s*○\s*(.+?)\s*═╗\s*$"));
static VAR_DECL_RE: Lazy<Regex> =
    Lazy::new(|| re(r"^(?:║\s*)+·\s+(\w+)\s*─\s*([\w\[\]@]+)\s*─\s*(.+?)\s*◇\s*$"));
static ASSIGN_RE: Lazy<Regex> = Lazy::new(|| {
    re(r"^(?:║\s*)+(\w[\w.]*(?:\[[^\]]+\])?(?:\s*─\s*△\s*\w+(?:\[[^\]]+\])?)*)\s*─\s*(.+?)\s*◇\s*$")
});
static RETURN_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*→\s+(.+?)\s*◇\s*$"));
static IF_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*Φ\s+(.+?)\s*═╗\s*$"));
static ELSE_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*▽\s*═╗\s*$"));
static LOOP_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*ⁿ\s+(.+?)\s*═╗\s*$"));
static CALL_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)+(\w+)\s+○\s*(.*?)\s*◇\s*$"));
static BARRIER_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*□\s*◇\s*$"));
static SCOPE_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*○\s+(.+?)\s*◇\s*$"));
static VALIDATE_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*Ω\s+○\s*(.*?)\s*◇\s*$"));
static NOP_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*∅\s*◇\s*$"));
static BLOCK_CLOSE_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*╚═══\s*(\d+)\s*═══╝\s*$"));
static MODULE_OPEN_RE: Lazy<Regex> = Lazy::new(|| re(r"^╔═\s*(\w+)\s*═╗\s*$"));
static STRUCT_OPEN_RE: Lazy<Regex> = Lazy::new(|| re(r"^□\s+(\w+)\s*═╗\s*$"));
static FIELD_RE: Lazy<Regex> = Lazy::new(|| re(r"^\s*║\s{1,2}(\w+)\s*─\s*([\w\[\]]+)\s*$"));
static PRAGMA_RE: Lazy<Regex> = Lazy::new(|| re(r"^#PRAGMA\s+(.+)$"));
static COMMENT_RE: Lazy<Regex> = Lazy::new(|| re(r"^\s*/\*.*\*/\s*$"));
static GLOBAL_RE: Lazy<Regex> =
    Lazy::new(|| re(r"^·\s+(\w+)\s*─\s*([\w\[\]]+)\s*─\s*(.+?)\s*◇\s*$"));
static TUPLE_RECV_RE: Lazy<Regex> =
    Lazy::new(|| re(r"^(?:║\s*)+←\s+(\w+)\s*─\s*(\w+)\s*─\s*(\w+)\s*○\s*(.*?)\s*◇\s*$"));

// See module doc: rewritten from a negative-lookahead pattern to an
// equivalent non-greedy one (Rust's `regex` crate has no lookaround).
static INLINE_COMMENT_RE: Lazy<Regex> = Lazy::new(|| re(r"\s*/\*.*?\*/\s*$"));

fn has_block_comment_open(line: &str) -> bool {
    line.contains("/*")
}
fn has_block_comment_close(line: &str) -> bool {
    line.contains("*/")
}

static ARRAY_GLOBAL_OPEN_RE: Lazy<Regex> =
    Lazy::new(|| re(r"^(·\s+\w+\s*─\s*\w+\[\d+\]\s*─\s*)\{\s*$"));
static ARRAY_GLOBAL_CLOSE_RE: Lazy<Regex> = Lazy::new(|| re(r"^(?:║\s*)*\}\s*(?:◇\s*)?$"));

/// Pre-pass: collapse multi-line array initializers into single lines.
///
/// Recognized open: line of form `· NAME ─ TYPE[N] ─ {` (brace at end).
/// Recognized close: any line whose stripped content is `}` or `} ◇`,
/// optionally prefixed with `║`.
/// Body lines: `║  v1, v2, v3,` — strip `║` and trailing comma.
///
/// Turns the multi-line block into: `· NAME ─ TYPE[N] ─ [v1,v2,v3] ◇`
/// so the existing GLOBAL_RE matches.
fn collapse_multiline_array_globals(src: &str) -> String {
    let lines: Vec<&str> = src.split('\n').collect();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        let caps = ARRAY_GLOBAL_OPEN_RE.captures(trimmed);
        let Some(caps) = caps else {
            out.push(lines[i].to_string());
            i += 1;
            continue;
        };
        let prefix = caps[1].to_string();
        let mut values: Vec<String> = Vec::new();
        i += 1;
        while i < lines.len() {
            let stripped = lines[i].trim();
            if ARRAY_GLOBAL_CLOSE_RE.is_match(stripped) || stripped.starts_with("╚═══") {
                break;
            }
            let mut l = stripped;
            if l.starts_with('║') {
                l = l.trim_start_matches('║').trim();
            }
            let l = l.trim_end_matches(',').trim();
            if !l.is_empty() {
                for tok in l.split(',') {
                    let tok = tok.trim();
                    if !tok.is_empty() {
                        values.push(tok.to_string());
                    }
                }
            }
            i += 1;
        }
        i += 1; // consume the closing line (or run off EOF if unterminated)
        out.push(format!("{}[{}] ◇", prefix, values.join(",")));
    }
    out.join("\n")
}

fn set_data(data: &mut TokenData, field: &str, value: String) {
    match field {
        "name" => data.name = Some(value),
        "params_raw" => data.params_raw = Some(value),
        "type" => data.r#type = Some(value),
        "value" => data.value = Some(value),
        "cond" => data.cond = Some(value),
        "func" => data.func = Some(value),
        "args" => data.args = Some(value),
        "text" => data.text = Some(value),
        "var1" => data.var1 = Some(value),
        "var2" => data.var2 = Some(value),
        "target" => data.target = Some(value),
        _ => unreachable!("unknown token data field {field}"),
    }
}

/// Tokenize UAGL v3 source into a flat token stream. Mirrors `lex_uagl`
/// exactly, including its if/elif precedence order (first matching rule
/// wins) and the block-comment state machine.
pub fn lex_uagl(src: &str) -> Vec<Token> {
    let collapsed = collapse_multiline_array_globals(src);
    let mut tokens = Vec::new();
    let mut in_block_comment = false;

    for (idx, raw) in collapsed.split('\n').enumerate() {
        let no = idx + 1;
        let line_owned = raw.trim();
        if line_owned.is_empty() {
            continue;
        }
        let mut line: String = line_owned.to_string();

        if in_block_comment {
            let mut t = Token::new(TK::Comment, raw, no);
            set_data(&mut t.data, "text", line.clone());
            tokens.push(t);
            if has_block_comment_close(&line) {
                in_block_comment = false;
            }
            continue;
        }
        if has_block_comment_open(&line) && !has_block_comment_close(&line) {
            let mut t = Token::new(TK::Comment, raw, no);
            set_data(&mut t.data, "text", line.clone());
            tokens.push(t);
            in_block_comment = true;
            continue;
        }

        if !(line.starts_with("/*") && line.ends_with("*/")) {
            line = INLINE_COMMENT_RE.replace(&line, "").to_string();
            if line.is_empty() {
                continue;
            }
        }

        if let Some(caps) = PRAGMA_RE.captures(&line) {
            let mut t = Token::new(TK::Pragma, raw, no);
            set_data(&mut t.data, "value", caps[1].to_string());
            tokens.push(t);
        } else if COMMENT_RE.is_match(&line) || line.starts_with("//") {
            let mut t = Token::new(TK::Comment, raw, no);
            set_data(&mut t.data, "text", line.clone());
            tokens.push(t);
        } else if let Some(caps) = MODULE_OPEN_RE.captures(&line) {
            let mut t = Token::new(TK::ModuleOpen, raw, no);
            set_data(&mut t.data, "name", caps[1].to_string());
            tokens.push(t);
        } else if let Some(caps) = STRUCT_OPEN_RE.captures(&line) {
            let mut t = Token::new(TK::StructDef, raw, no);
            set_data(&mut t.data, "name", caps[1].to_string());
            tokens.push(t);
        } else if let Some(caps) = FIELD_RE.captures(&line) {
            let mut t = Token::new(TK::Field, raw, no);
            set_data(&mut t.data, "name", caps[1].to_string());
            set_data(&mut t.data, "type", caps[2].to_string());
            tokens.push(t);
        } else if let Some(caps) = BLOCK_CLOSE_RE.captures(&line) {
            let mut t = Token::new(TK::BlockClose, raw, no);
            t.data.depth = caps[1].parse::<i64>().ok();
            tokens.push(t);
        } else if let Some(caps) = FUNC_DEF_RE.captures(&line) {
            let mut t = Token::new(TK::FuncDef, raw, no);
            set_data(&mut t.data, "name", caps[1].to_string());
            set_data(&mut t.data, "params_raw", caps[2].to_string());
            tokens.push(t);
        } else if let Some(caps) = VAR_DECL_RE.captures(&line) {
            let mut t = Token::new(TK::VarDecl, raw, no);
            set_data(&mut t.data, "name", caps[1].to_string());
            set_data(&mut t.data, "type", caps[2].to_string());
            set_data(&mut t.data, "value", caps[3].to_string());
            tokens.push(t);
        } else if let Some(caps) = GLOBAL_RE.captures(&line) {
            let mut t = Token::new(TK::Global, raw, no);
            set_data(&mut t.data, "name", caps[1].to_string());
            set_data(&mut t.data, "type", caps[2].to_string());
            set_data(&mut t.data, "value", caps[3].to_string());
            tokens.push(t);
        } else if let Some(caps) = TUPLE_RECV_RE.captures(&line) {
            let mut t = Token::new(TK::TupleRecv, raw, no);
            set_data(&mut t.data, "var1", caps[1].to_string());
            set_data(&mut t.data, "var2", caps[2].to_string());
            set_data(&mut t.data, "func", caps[3].to_string());
            set_data(&mut t.data, "args", caps[4].to_string());
            tokens.push(t);
        } else if let Some(caps) = RETURN_RE.captures(&line) {
            let mut t = Token::new(TK::Return, raw, no);
            set_data(&mut t.data, "value", caps[1].to_string());
            tokens.push(t);
        } else if let Some(caps) = IF_RE.captures(&line) {
            let mut t = Token::new(TK::If, raw, no);
            set_data(&mut t.data, "cond", caps[1].to_string());
            tokens.push(t);
        } else if ELSE_RE.is_match(&line) {
            tokens.push(Token::new(TK::Else, raw, no));
        } else if let Some(caps) = LOOP_RE.captures(&line) {
            let mut t = Token::new(TK::Loop, raw, no);
            set_data(&mut t.data, "cond", caps[1].to_string());
            tokens.push(t);
        } else if BARRIER_RE.is_match(&line) {
            tokens.push(Token::new(TK::Barrier, raw, no));
        } else if let Some(caps) = VALIDATE_RE.captures(&line) {
            let mut t = Token::new(TK::Validate, raw, no);
            set_data(&mut t.data, "args", caps[1].to_string());
            tokens.push(t);
        } else if let Some(caps) = SCOPE_RE.captures(&line) {
            let mut t = Token::new(TK::Scope, raw, no);
            set_data(&mut t.data, "args", caps[1].to_string());
            tokens.push(t);
        } else if NOP_RE.is_match(&line) {
            tokens.push(Token::new(TK::Nop, raw, no));
        } else if let Some(caps) = CALL_RE.captures(&line) {
            let mut t = Token::new(TK::Call, raw, no);
            set_data(&mut t.data, "func", caps[1].to_string());
            set_data(&mut t.data, "args", caps[2].to_string());
            tokens.push(t);
        } else if let Some(caps) = ASSIGN_RE.captures(&line) {
            let mut t = Token::new(TK::Assign, raw, no);
            set_data(&mut t.data, "target", caps[1].to_string());
            set_data(&mut t.data, "value", caps[2].to_string());
            tokens.push(t);
        } else {
            let first_two: String = line.chars().take(2).collect();
            if !line.is_empty()
                && !line.starts_with('╔')
                && !line.starts_with('╚')
                && !first_two.contains('║')
            {
                tokens.push(Token::new(TK::Unknown, raw, no));
            }
        }
    }

    tokens
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ lexer.rs ◇
║  kapsam ─ 12625 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c638b764bc9f15acc43a3c857afdde3d99755d01e6c72aad6002a6cabe070fcd40d495ef24ee6301034681b05a616f7c970c7e5f4b7a06964f2f74a12cbce00a
║
║  522912299260209cec479d0e16053c6ab4ecdb6f3deb7efcaf86c4db00d6bba7442f59cd1c4ccee4a332931dcd2bec613cd99fad15834b54d640369ae882881f
║  bac872e6a0c950a03deac93567b2d688aa44a6917d6e6da85b29b7321145eef1fbbfc64c5f2e56138a7a2102720b10d7543ef999dd4ae65dcd32260c4eed6ff1
║  3c85457ef0c5d415231b876bab2c52ffcff1f4c84461285e1c31c11ec0035d8d22166658a2e1c8a9e7cd25007605944d230f99c69b35cf7a9058cc7f220e0154
║  f24d42e7fa83bbf3bca5daf09fd8159758faf46b8553e00f1e5c55c21c957e695ddde689b12eb62aa135e8685bb978eab9a1c84a00aac9fb4aae66ee45b9ba39
║  d11baa17a77df3aec79c9923dbb918a08493eb279fcd2d6444854c180febf537c38bba288e12d8712f57ff9b5858e27bf65f39312a8eb410c19e3aec83809bee
║  bbb3de7eec012d0cda1e6e56ffea01ce016bc0730fdf65a2e5a74d27fe4fc9dde74f6b77c425c47726770902ea326a99b54e921d676f34d645c1c87a81827b73
║  ec7e7e7496c43108c24bb8b7276d22c540b8f0b7d192a1a8f32cdf1e16aace8973d04894f9f7045859185428dd666bab47b70d87734e8cfe00b8170899c0b5d2
║  06c7113bd5a25bc7872424b3f1c0ef86fbd3d02d0b1417d09d857c198d03c9dabefc659d4badf03ac1ae58a1847460aa98577f534be10314cb910cdbcc0a6b0e
║  98e855c4db24964fc439e63387dcef48c59479c6dba79353592ae4112db6cb490c685a8d7a8f1e759c13a2ac72e06e25527700175693ad4ace706e53b209ce88
║  43a812c525962610971a2beff6c83b5763bc6d054814945285c18a29594fe1a039982ac1de00a6910193fa2e8b448ea3f0ae7c3be1bb27c6d76a6f270384b0ec
║  843386f68c87285a34910a0d3ab1515e217ad88b70e7d458b8708afd2ffed9b900e98ea42fd9066961543aebb370faefc7fb4862a377f2766950a10aaa13e115
║  60ff275d412dd83dc8a6c5a4fd39b7bc481bd1dc3639df6896ae4d4cb3695ca78ff461f08abc5a19d89b5b53e9fdc752c6f82ce7cccd31a86b21921635dcd8c0
║  00249e91589d3cd5b36ef39253aed9e613370de0179daae2de431aa55767f8ee1c91c7aa6b97263d7d6dd25edd2eb13c61a2dc92a387e855a0386d9da2416144
║  b4cafa72c74b39da8dd519a7a451bbd737b21b3ce05f18b7f9e9fb51218b902e1ed88c989d440fd0b684d0eef8da860a433f8fd76c05a9f4b60cfc1b02adc37f
║  9f36bc6ca8892857a0ce4c0ce10fd8bd03d696678d61566c7db6ba0dfbe45ff9f187eff93f1aa6208e235a8cddde989fc524d55ac431c19e7c82255993e8eb90
║  61cd61d746f509abae4afbe9539edd7614fb67e31118ca3b1e280ff567d9454897af9f2e11f13767b97b3e322ff3fd0ceeedebe97cba49759793c63d98e44d35
║  a0a100dc4d0734a2f440cfbca350e43939270ef419678e2574d0fcce1ea8f5110ca4386ab4c928b008153b294eb3ea29cf67c53d7912d2880e73c3cfe8d242ba
║  be4e9aec95eca18034f49738e434bae553509975d95aec43ba4345c64fb50d13d1dc7570840c461833f65958a5ea4f9b152deb0362472c8ae424caef72156067
║  88319bbbc5e66e2a8debfd583411491ff5e7a8015f242477387723faa09ec712e8ab442e8d0c3fcdfe486076922e73ce0802cf86546230f4390418c987bb0f35
║  f0861fa61c6b76db6e1969112e7216ec5dd89dd2ae3e694570946702324926355d7024a638f45a8da18595d9fed27ea51cfc932efe8ea2f03527774de68c6a53
║  14f25951dee9bc7a0a637cbc1634f26a644a6a0ca05b1c9205cc6c02afec01db7ee149a34773188cee172e40fa3e4fd4a5ffdae7b6ce4e0ecb165a1cb2441faa
║  5a875e99c5e4055d3105f7e1e508c9d96103263303759853d321d320bbe7e13180690801ac1ea5b69a532dcb815c9ccd722c1107884de71a848c87828e26e895
║  36b9602c14660469a65e6b03125dab4dfc39df3defc0cbd2e8b2a7b24c9973272f4b7c063ebd2cb2729453479ed12802c303f1bda66e558fbac24278e61aeeec
║  30bb3415cf5a694b54e7747223a84c0624c1e692031ed46b3edd664c4596dcf4f3fbcbad68587d573b44aa3428419774bde62d9ef07f4c929caeab84cec19574
║  7d401fad1865e4e34c29b9c80154ee64e1dd66b3153b2d68870e01d60a363c1b716835b64f000536b03e0dd884bba1556cd1b4c27aa32bec651fb2c5f27b9eaf
║  245e9b11ca0a045853a971b27d07b794e9abc260644596a5bc755273a1629627525a356d001afd6274f308e1d0d6ac97ff997e70eea96f5040b2e628f47a64b4
║  3844c7227258194c6b26e47591e60fea15ba2e70e01d3dba7d0a576895f46932583dd15f477452f8ddf01a0895141c33ae1ca9aeb67861b6f44d32e8909a47c1
║  2b163f832ab4c73263d78fde451e1d6b23573e32ea1b122aed8ce9b8a21f076d971b2595056e82c7798d908815d53fbc7de36f41116ef6d3449962411daf7fc4
║  86eb609f44798b64ac7f03af939020577a0898296983f5b9f0a47abe773023903a545f5969e062f9ef83c4f9ad7669ba7b4977dd189d33e99873e8e596c34fd7
║  6530ca76e11e0097c2b3c8973b40dfb2dd1bce5da1641f108af19133f97fa3156d197eb2fe43b20fed534ea93f0ef56a9abb55c4443887949f47284ca6544f7a
║  a84e4984b5780568a4096088fe27ea8da57ee619d1fc472e9d4999bcd1fce1e5ac773ea1d80eff39350b7a57457b4a1c741a1564ab2ed2bee5235cdd2fa80112
║  c4b9e2f96f98547a41bab30ff9e82a9b7349754355153ff344c60fd79bd7959e58266be57cfcdfb7d543210a5600419683e710b6cf5a8c4a248083163380d448
║  79330a4b2d8aafcc3c12b312949f492a5277d2df03341b0a8178b5b88041510ab7d3144448558e5bc239c52c4886340a0d2fb42114167f84eef5dfd299fd1be3
║  f0f826a4aa62777e1974e225f9f48dd891842259055f60caa55286d3c1bb0788a9ba1644c7c18ca4277f050591271171a52426541d76615fe4595f2f691a0b98
║  37f3d2fce205ab59ba9bb04b2c384763c0f8f122c3219589bda2610534c6c633e8bda28a804f6d2c10db3da82604e17c6111045c3c91a32b662a28cfacc93ad1
║  f65ac42c97bf697f1f9063b9b7361e026e0a46e88382e236713d69ff12022bab06c49ba70ce22b9ed60fc705755c11cbef3a3696859914d66b671b160bec914a
║  ce049e234911aca19eead3d3bb06561ce5507e8dd29d6f1599d033ac2db7e2e7fccc178a99db6b1235453844f0e3258fb1bef0a5919183595c58cbaa205de89f
║  18577e0bf87a449ac505d031ab5b361d482ad3feb3c77f6b215d946bd716d6721b0edfdc20ecd009a4515389c74dc66b2a8b48ccb1e85929912a74bb7263f173
║  4970745b0905e622d27a281dc2aa901903250da1a41aeb4d1a5a684fae383619087e52a51492a664f02c947c4020c2121c0031532aa2d79e30ccd030e6ebcb3f
║  f173290a9226dcdc585aef05eb9f7e619205dbbd95287b78bf28a7a03de6417bd801514437a609371e5b9c3817b9ac8cdf037468c7eba5bd240350636f9a3391
║  72b9f5468e83a054746d4fb9adb062333d95ce78b8e408dfc502a501829a6e086ef21df39e922ec89f8ecdd00909030c09f00377b182a0d40809481b6c3a6f87
║  e84cd4fa5ca18c5219823688b00afa3e1165378e1b570f00eac6518d0a40a3cdc8d5c9b9ddd3e5d7bab3194a7ad414c68c815fafad1f6569da791a7926d506db
║  52495036dadbd6655f8af4f481b281c2cba9c4755595096672abe7908fc6b842e01496990d7bc0fefdbfe518d767f8937dce4a0d5e6c230f20bce12eab0b09f6
║  4119a1b8539b8f8a2c47d4fd66a06f6d06261c6da4be9d02e8dc4f0519e5ea56b87ae0b45a373b7c663e62f7da2bd3d971d4a6d59fb5a5ac4e48d26d74984e29
║  06bc2bcdd3e7918ec74d11a6faa0913fd549b2b40426c2d32df8e5e331f4de2125b5b75c9f194341410cd5d9497553c55d1faec78691c1a72d483f1495733916
║  067b794a608305371cb78c712cc654cabd5eec3ab2205d12e59789e987dfde5d9f171983285414c02c905e881c5bee8309d952cabc5509e19f10ceaa14fbdcfb
║  394e1bd68017f474d4f6532a7258bffb57272cc150f0f2fd18cdcaad44d9fbe65eeaccc9d89ed59a3f1c0d460119ea5fba3438d758a7a2f37c1b3b31022d2fab
║  7cf141fc22154407ef393ab9d4d99cbeec524c4de0685d5dca5b2a10ea2cec30c742c2e2960b28bae2649f777e644387841dc75bc295f750307ea8506566b484
║  e6413c8e794881455e218dbb42b2ff2569756b37dae6facdec2fa929e950ddd3b3f2c61fed37343b6a12ea9af62aa8538abe6463adaa76de41eaa113546bdec2
║  9f860cf860648eecb2fca638c507df255419874596fcca42ff47f4da675cb159c85b3678eb99f813775be94452b53891d56916aca2dd92fa8dd49d3027b5cec8
║  71910aaa1f8bd74afb3eb04a4e51a20858c234a47becfcb31bfea1a714d67aa34f427267292be006ce53bb13aab7329d4f9c1a48e80fd24437864d7d364217fd
║  583fe6c6af8def5e3a1ce4adb2e3449174d0bc9fb49058e071321c7dcbb6fa5bd4b76e24614b7e0ae9777a36df9ab895eb7135d292903df39b73e149172505aa
║  3c21a86f745cca93cd56026c339f93ca3f67a5e6276c548459342f9d5732f7a67401c5f5f87fbca8ed008e8dbcbb3043e8b9271e0980724673179baf3b0a36b2
║  bf252cbf39cad99a5798c4bd11612824da238c1db71f810645586cb9293a77c9006a16bd424ea1bf3b2940273af0d92e055960107c61bfb27993a941b25b067d
║  6ecd2999942fd1646117d9df4ccc63cc4b5d6279f24580a74a7fbbabf3724241286baf751537eb2c68c0e3fefdab6a38225ca460d35f6aad2d993f3e83e30137
║  388ac191eebb969925a6ca3d635d2524acb9a05597f6334b3be19d9229643a6e978c4dbf70d8b20d7548337c57dc4769363c293ec4a09c22521889308b0069ee
║  88ca2e0d62cdbe7d73fbb275e90ab8880d2cca5d9184e34722a1d7e46a33b45251d03e0fdb92781985590494c0e010ba006df5a8609a38527a26ff18c756b46f
║  dc6e9a2440262fed88acd1f0f55cd75cb36f06a09c5bf0e8426a23ce50e057a8c7f26e7b66d29373b02c59b292f90924136258ef75825d3c3220d05aa1ea43ab
║  8ac8918bbcf51b3e9657f8e53b4752c86837d0e25c371e3a84d89dea780942c104ef38b09e9355e6ab40264289d09389c633fa65cf349ceeeaaa9bf631adde65
║  95efc88e30bfd909babc297c9989fc97d0d466758cef1183d8e52969ad2bfcc1002dc8c0411b08055d45cf0359f33910d101a8487081bff39f6b6aab4251b17d
║  8c8d39e6f0345a61a0c5a14d8edba30cf1f182944899e5796f7936604cb8b46bc522e3ddc3e182492849a37dcffb2e0769f31affdcb5daf5b6f815b4e4f34e2d
║  a8dd873bf96bd7688fe52d9db7a6de6d2c47b54d1a0ecb2942c61ddeb5e6d0673bb99998ec7c2bc75894ae110a89a2932fec058668a29f89d84ea16ec15047c2
║  328df05bc860107549e62eb5ae55f56c6fbbfcb0a5de7c03daaaf6629f4eec0b9dba5a9175a6ac80277d577478c7bb5acf5c1224af4c5adb1ba4bf159b933273
║  b3b839a0841e0c4f651aebc5f030be813e2adf20431be61cee8ede0fe7e713b754e588da29c2a9cf3f4c29a5f7c611103165e01f5190774ee83803ab48f85115
║  51dec1f0acc865c332c300225dde9c11db907bb2e5d302a8f7d08d9df9837971db14573e5dc3fc81ab3f61b914f35a25c22300c9ce9b1f6f0f06a72cba14ae1d
║  79d87383795c3b90ceb73b462ce69d78a7d08c065d36aa5531e1421ac5a00b4ca9026a1e910028b46ba010a8e4623d5a57c7c798246a46f3a8decd0bbe3bc0fe
║  69e32cca3e7611281bd4d4d9d376fc8e740a9103b9d94855191f90124a1847cfcc507eb5bd0dea0a950266a5c4fa5673503e4ede21a6084ed95f1b1a20f7c443
║  29e919c95af259eff48e363864a936a2897754c472e3a956c64d5a7111f1c520d12447185c5df52ffb1a98e55282aedda227be7686a70cdfafcb40533d9ec093
║  3b95b16371d12c4f132127a1c11f358d686af3c0ae033f1016375dc10a76109f4f06d5dbaee1a1e33d33bb2feed9bd8c84507f4581180e0156ea4ca7322b54c6
║  48c0ace455b403d376fd6a5a2b9385d1d21d31c389bb7c8b8046c544674b306550ed6c6aff30a8e81ed2efae473501f28f1a556c66812b9cb320606286d57c40
║  c17a05374be9b64638f1f238cc2809034eecf35da648f98b4ab458beb815089128c8a9d81571a812b5ab6434b14776091bf768d9fe5669da621c039d0d55a26e
║  00465567878a95dfe940424d82859fc0f3fa1e4f7fe1e52945525ab4e5e6fb10183b4b78839fc6e4ef14314f6eb8ff0c2c35425be101242f3d91abd200000000
║  00000000000000000000000912171f292f353c
╚═══ 1 ═══╝
*/
