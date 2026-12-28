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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8d68c471eb2cfde97e92f6796db715a72110f708629dff8b5b3261962160abf3dbadf8a0800b4a255cee17d847b3f7264d40c50cbe480cfcd63c5966196b4800
║
║  ffbdbd589e6e197ba9f94a8df9d97c18641ba003f0e548e1fab76724fdbbfde5e223969fcf2f6bcfa1d3ff78bca5ad4f0d5d75d1c779d668771f9d83ace0306e
║  fe20004bb7a47ed7769c820ae66d4a2d106b7b57b34dd3fb8b3938c902658ed858c0bf145d11029b78b78179b98671e3486b45285af8f1f91b2c08d95578a28e
║  7c3468bca1dbbdc270e6b2a5cb173c83e913e79c17d7d52d814bdc53de481b40edb953dbf3b493ca575026a520ea2691ec9115340c3151048f4159ae1153a02e
║  1ada06e025b3ac6ae3a65a3424fcc6ef92b2b90dda8986065f2a3666d187a8912fcd3600468b6ea11dda1b49bcc604ca91be41dd22e2ba1e8b1075be317e87f7
║  479ef092cc6e787e8c55cf3a13927f8e3cbc75b77c16e9415cc68c63b24d1a13c09fe89eb88de0a48d7616e46087f3ef40901e236a27d4604bcc78929f5bfef9
║  6d41d6e7dc0a27f2577287e682a9a2dcf79ad5cad7e33889c0075fb89fbaec983f18a2f1f5af8906fc6e96a073d2b6fb0b7fc410b66988938a91d2c6eaa2f646
║  5e89a89e13ac5e0d06ded91c879ca36af9b9ce44dc281aa2b9d428663b257e88b2694dc5e72e8ce7dccdf5c8bedbc71504997a56cfba752e368d011390e6586f
║  bb5c4f838f5189d2fa7670a1310b11503d4aaeb8056c43ae7cd0bb6a20d6ba7bc45171271380c3f49aa286a1135324b6a8d81f1b38a6a4bb27f97780ea2311c6
║  c4ed590389d1901f589b096d15a1a7baa7b47bb6df467b43495577562e17d78e3584ecd5235d1b83c5f85cc35d2de9a422415ec47e61a8038f13031fbd3f90ed
║  096c88461e11ce2c0cd295c3fba60d7513b67987de715bde0dec70101906f72c2fe27dbef819d19f54157f8991fed3cfd4a5a5f64dbfdef343bdcf50cfee5e09
║  0db3868f682514e0abaf05a8d8a34af5b28cb5a04296b2da55f823d23bce3004216ce4e85537813006bd87f01f3926a890dedf54bb327ae65fe7e06588f11ab3
║  e5d5de3626c5fae79f9e4b219ee58eb0c13a650eb21a89e60024fabbd620d79aa1734c64c862981243e1334ca8be1d6935d396eeaccd0f6c15fca77cb03b3e3f
║  e47fe0e8c16345b8924e21f744fbea111f1ddb05e7c2de5be40022a13e2790b2af8830b7f24a8b36d3fe9b38be8fac8775244efa67521e5f3d126505b320ad3c
║  4fb1da0e67247d9f9d42989a6255df0d9839f5cd5416208fa2f49f834ba6d05d32ee77abca47557624f6b9342e5ad44e70a16fce9a2aa50162d65dc038dbe9b8
║  57bda9eceede0fb7a66c35346d4605d76a3fd4c462e4153df4551da037dc1c19b6588ea0964677de9abc54da08b3efeff751586f2c88c897e56dfd7df305d19e
║  960b746209fb596b652b0904153445f507c248286e456840f96614c8de72226e6aee6eac50b2b78f0f12f34daa4935edac08e7835db30683f488b80b18bb6483
║  70a6e741e1d15a2ab4eb2e7b2b0c396aa8ad285a770f80b309841759b7eabdd2a908e2ed59109d3f410a275c5f40d6f24d692878eb30b5392f4b903795d28668
║  a4bd004991f70ff181b36f23ddd3d83f38c2c0a4b794ccf557df490f59113a8cb91d5021ad66276698664730098cdea6e5f19bb6ae964e7770f55469b4155cb8
║  66374722d68cbc432ab50f8fe8004f7cd3d87c2bbb8ae8477786d7633aa1261d329110aaaba70d8439572b0f8f5e24bafa2349f53dac88a9f6645256567baf76
║  67cee8d6c6d0e490b1da5aa68d33bc837559187cd429839ebfb26cc2f6006a4c5a5f225f9b764abe4e6c8650494402720ed0836f76a547a3a9d6c1a975601516
║  e7a76e60ebda50e0aee9f7c924b9431ff60db5bd29d5a29622e392da645216fce23c40a418417f2870ad7777e5e48a31d0b288c10b5762ce957a3a328dbde201
║  044868524c7b63e2674b856761a67a0ff31cd27fe0981ea52902e1f199b97b676def1656dd509105654f916bc1f73b3a59b9a374e5308243c7bd42d3c12f0124
║  01dc8161256ca236194768fa4a94232c30ed4c2869c81a2f7ff9fb1e674deacd653382d8965c09cf8d5df6e72e7d1df94cdd097a187a677df45d2107cce2b0b6
║  34d5bbeb0624ef83e5401fa3cc7f6933d0a3abe36fad0a1a04e3e73e703624c7013e910a17ab7b462aae220149bc9e208898508718e70377aa1d541bf6f71efa
║  c073e690aacbe4cf59d280815ec9602a6c8408509fe824eacbf7aaa1991e42f06f4e08243b81dd44a8102a43072542c83aa12761fef36cd778ae9d0ee1f8d049
║  292cc22e4fc20969674a7312c968baa8ce6f3055275445d970817a625aa1881c41851a97bdd149e0db317a9f06f6b83bf199ec97cd42f13cdfef89b77d30d234
║  4552d47462bf995373a3e98ea4f77e01dd8c06668190a37ec51e269fd70be6f9421265f427d212dd2de4f70e4b1381c251c87c7b98638cac1bb8c0cbe70de9bc
║  136b5d7b0841fef89b0660a7134cd44a3af0dd2a91cff5fa11a1a8b4291061514ee3e9cb95eec434bff9ffe391064b0f1ba1b66171470ae6be57fd60e0fc85ed
║  cd2bd8e618212c5deea38a196c1b8d5fbc7b03dd72e56beb19a0466be8a9909cfaf2fce6c5ce027e703f52b14a2323e894ec9848ccb1ee519bcb8548dfe1ab24
║  5fbbe03cf48eac7dc39828d1b863bcc62b27de537194f766662432d96abb51375e0adfa9437947601d8c3f19b5b67e8a6a02af6b01363b8e605ad40876cd64bc
║  f369bd5808ad59f36844aaf97cc32d2dd41c5b3003b06bc7112bbd4981b0acfbb7ee4433b8fa0b04224505de94c69f0e39081c50a6da50216c484615fcff5b04
║  37e08f22302aedd94f5b3e95077d429ffb42ec011c601b40cf7c3f6a73e93b383ae2428a6db24938f8c7d6f45ddafd9e5404ed12469df0928bbe13e741333b2a
║  312b44584308eefea0cb547fe6a0de19caeab053a6b9af7544f4950b2305af099c753d07266d589a8fa89b8c88d80612de0753c6ad987e83fb8286e700b8428f
║  acf68beb696a002b2d0374bfe89bc5970a0fd625f1e174b4c04d05a3558fe3f01c68d97d00884c44787dff0d21e4ec384a1d6e56cac1d8742973b909467d068e
║  6a2257a55a651f4a294e258f79d10da4fb26f43bc0d5b7e0ac1e45decde7db63bb659fe043591270f31a851f93a09e08d9a6826e6758c9dce4ea7fc68a73f860
║  8703e3363d0762f4559db433989ad728f81e78cb9838e3358755788a03fba99cb1eb8da0bb9804261a11756840f51c1a163a6f7c4398ef6be982ec082a4216fe
║  5e5e4b8f2fec8963b3b1242f34f0707900647992cf6898cf78e8a4e683142cf76bc135b60b6d686aeff899a90eaa09ec442483439f1db9b736f5c4e449aa6038
║  6b769ea2063dc988823941abbb69051fb8512363aa380a3ca33acf4626f770c2ca0b62f09de06a4a2b40bfcdeb39548429219a5e5c0676dcd80c0e632e329434
║  0f05e90636f6fa8a29eb8edaa0428a8ea51c37320c0c0fbe58a6eb13cdc527d7c184438af39e16db949a0ff5debbbd0a3d57e8dfdb98b7ac24dc259cdb336374
║  e4b1870573c313ef52864c7c5dd69f7da243ec4c78e347c981d9b2d9555832a05f193c6d46196944884940cd2c75e02cc472533fa0bab6cc6fc3d3a697c5df50
║  0213da950b916be4fa44d651cb4b61ae75c99bf05a49a31e1af6731def4847c9b02868ef098a93318d9747accce468f12d5e082f851e98ab4569dd57300f73e1
║  2a942e653ff75c8e251f21e573650637613f36ed268f197e4e0ee8a2285e0e05f4d47eef21866c2ac4b60620f0eda5419ea3c0b7fe4a7e5d0e43cf1267c045c7
║  03fb197b6ef1fbc578c627cfc2d60c29a7e16ee67247f59a1a468ff0b9bdb843a5abec3e0e2f9139b04f79cb84a47b8dc138c1d73f406690ca5c90e5c5573870
║  9fa2b065944931da28e90c4b373c7938165b53a55f6f0969f4ef5a10b8904ffcdf50b7237050622c4a003d2048812bd40fb81984fcd472cc061d587146f867d9
║  b4a9e01bc1a1ae1d4bbf2daf8ec687b5b499c5a389b96ac9b5ff46b70974cae85994b71b44c2965619e533fc0d439565870f0ecc4b807dca001cba6662de9a2d
║  edb8ce9604e4594769cd386796f5830585249f1202fb4e1d5748baede80ea829766a96ae98886b478e518e7925a297256cbeaacb3414559f8ced932c2cda9578
║  fc0c76d9afeaf6c761887f19b2c33d0a457fc26b27c9ff0f6951b2bb68243a9a4d9e6215de548b65b8eb58b9208632a5c49d989e49ff2487fe2a4bc70041ec57
║  aaa4b201b64beb2524b8483a2cad93a640b473bc7ca5e9716019b678ee12f454ef2dae2e438d9fde013343c305b0e824985bcf7ddb3a5a8566e80a42c3e26da7
║  60347522e37edf8cc48c8cee06ffd16c85f2f9ddd55414e3bef5021950f986888a1534974d1d5b04194927bc546f9e5820f8c54b2618787bdf653dd2fcda6fd3
║  50b25c1611c673bbd79a52ca480c20659aea1c7ea196f743d08e1be8e5d1be6da25e19e23529babdfba7912ebe68b661fc0ead028b59a5ce1aa2521c4dbec213
║  b4425f0583d22c4ed2006ee728016d8e60c4c583d62c89e7fc57ac04d3a11ec9361a013e4afe70136765087f552dd01589c0f7c90a52348cec9066ef67bf53a6
║  0608452bcacf7e869ff8fad3d29b9a03fa7a0e3463c7fcd774a2551a59e87e43dc84f28dc02040ee0b72fd67daa68da552f194f4d3e5aa2ded55e2476a14c90a
║  164433b9d53c380a510f8ba972b1b3d61ab2abce6872c0ba82cbddd334a1788ddfd8214a50072a28f871b35c4a1998c64cbf0b8f490705ed23e30ff1820d58ce
║  a64e2dbd0f8b362b09c7ad46cf66e7417dd3422118b7e59c0c07c503540f245f9941b9317bbc5e2b96ce583aff161c0ccc29a23ce8c7e037a38ab114c6c28fb9
║  c103ebf7d2d581ef99d80045b498a92120d6d229190f6cad5cf30bd42717183b9b8caec6e620b8cb836bf0c042d200a3dabe850b2712fbcc514b5c02eeeaddf7
║  0d9b14283fe86fc1773b119d9d8c699adfc6f838b8e36a14b7f1453b86e9b574e086720debf8404493167250cc19603e75fdb2e5b189f55cda1d2d0fb0436b70
║  00eb06f0639d28f42185e89094680409886a6a46abb7af9310a7f1e9d32c505e123d18723165cac14efa43d555265c853de0256bb1af3ca7ce4847cfc151ab66
║  112361fd2b06e2333edb89b869b6b86e88b1cd65022ea96f5d90c89123b2f02b208b1b8a08e2fe01fd8a07419ac0a38b5e2182a9d18678ca572f025a3bb90887
║  2ab4598fbfc2dc0fc2ebb819e5356a660fbe47a6edcf410305e5dbcdc401b7e74734a54e5a4d261c4faf768de240c59d8a27c0dab950532496adb939a38d51da
║  69601dabb83a5c83cd49be8cf8e1dac4fae011b884989ce072789294bbe000cd9a6c632203a12db39cd639b3faf65abeb903f03c35eb5f1e45f3cb82dab013a2
║  c639cc400d1b20e5c303490ab7fe434001bd6e0ead8d91cffb6e503c0a7b53e6d6dedf841c53114861c7a156bdc5e1c38e5cba33bc5b7a35008a9d6f51b3802b
║  1ca7d8564c20e658d5195252be27af28cdcc1bcaec0e6f7082139bcc992def645a961a354ca2cd1294c0a27ece7e01bf68e872f49e4b8ce3ee25d1219786e72e
║  d9ea3feb0bf981edbfe7cbf5b037b4d923a30a226135249cbf6bf5d88b5da5e7da384f46301734de40bab1b9380dd033e397a1b0ee2258c097d6ff40d8251140
║  d0c7cf185d1b318b6c13d023c29d0868552276109f701e13956eebfb9e7293d56948867ab47dcc539ba4e42dbed217a2600e7c14d4f9ce23d49cc7bb6a5bec96
║  2e35eae72458d28fd9d881f782c3fa15f0e210ac4bf22b9cfeb0c8d6d5835c90344f3cdea8a52cbeeec1c452ba5df25d9ba7d74c0f29ffb38aed96b8ded85372
║  50dfe83f5a0c793397c8c840b1d4d2cd40627b2b3a2b83940780012d774a9dce551e9fb32ea882e17ad4aca3cfb2a1abe4ec46c85d521c0f7be23b3af7f29dfe
║  6d915f821c2819f64d41e498bd89afd85ac17be9e91d13bf4173f1684c1cc08357b19814bde5d38e63c77e17e69d69faf7450153af23cc9c2c98d1a3d92d4253
║  f4d468b1f5ed97e6907d449a2abc6f8653641091bed4c931d2d2ce61cbb848dca456a7f79c831ef7ac8ec91fd4929a26112f08e1297bc99dc413bd27a4038158
║  ab93615878a9a9d1607bf991dfd7b9137a9f28d82fa0372253a3237ec88f66173d2832d3f2baceb7e14d55581fc092f7cd7b9f155ee67b82a1304685e3798f0f
║  29191053881a41dbf8f8867a7baae78006e50104aec8d380b4501e60d7194338fb03bc6ec534f6e2239a1d4ce206e2602749b7229f48c6f50dc7395d93eac03b
║  5d0554ca1eb782dfab399d8632b943eed8f1d925ba203c86536caec9ed7e61076caa56b3788294ba9ea8341250a832dbf64874db71fdc1363403a2f29d3605c9
║  1b3a6a717280bf0011343c63869299a637c6d73f8386447c98da010b2a49c7d7151662687c848cf80d1b375399a7dcdde1e80000000000000000000000000000
║  0000000000000000000000071013161a202832
╚═══ 1 ═══╝
*/
