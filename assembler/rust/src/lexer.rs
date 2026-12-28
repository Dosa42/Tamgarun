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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c6007dee4447d417f593cc9aafcf893561eebabd5e29fc7d760f8d2ed69b27f8945d97329825fbb10bef5a0b1ffdaaf7a708c2ecc98222ce45889d274343cf0f
║
║  d3fe455d5bccd5109bc45e1494cca67f5835e8747216574c44256cffb9100ab029ebd8d5090110dac214a390e2a6849c40fe8e33ef45ab205fc1a48924e83251
║  4dbc6b59ab0f59b8847e580990f8e6cdba9110333463f87c551c99b9b8ead5647937d1886915d339d9185fc13ad6ad95e0a44a8ad4f7595a9ee998816efd6127
║  6733102cd6defb95e8ec8d701d178fb20d17e9e37a96a647255b2ac650b59cfd1f1a15cf0e49f419163f0823b892cdea2f878039d949c1122aa8d48ba2b24289
║  fbf464f846eeef2f33f3a3b7cd768e084b0f5e5e83b3941d3abe74304404fa6f8ac7d1db028c88c546b2d1c7a92b093ef2b5bd04168ad6b29bf44f3d37bc8a20
║  cdae4515a96d227a87ec5693ed025e80a2b6ddea7cb59de4b0ea0d5955b373e4ada611e60b0116cfa381d4c5f9af6bb710c7f6264b57842100d87885f24b2f48
║  e58fb8bcf7bb4c6eb36eb74ca372692a9d802cebd2efa5f6ef4a7d611cf03a641eb5d86e8352c094ed76cca2fd0a10d139555aaba06acb2b18ef4bff73f79ab7
║  7259f47d47e22fd787960bcdee03358fd4a354eaa61983da5f42cf132557c79a767195adc749ac6d1e83fa8bdde512b6e83b7ec8107cdeee0061e61c6f9a1f8c
║  77df94fc98587453f3c069a1ee13dc2214e143e4d469729c602d2a56a802af41e593ee94be9ea248a65070a3f2d3de1d3f97d36af25206b59474a5a0af6fbcb8
║  e21154791220134235dad50a284d2f56d504b77a2ddaa7066c31fc781f065ca921215553e1d028cad164953fc577d314d27d8d21f23fbfb9ad07741b19eadcf5
║  edd698b07f8a6f384fcdcf6b2b9647dfdc5eda03f789e9b29889b15d310adfb5489eccfede3931c4255cc39595ffbff464a5a033bfa620d6d0f8078c329de2b6
║  6691854b7abff0a7673bfaa4475b5247353b205314c1b7042e1a4a84bdb0fd98e7226f8f35039cfe2e1c1a4d188602dcb5d5e16f94a0769619b6d9a5555bdad4
║  4ede3009ca2202c8013e3e20284ca7ada8637d161533580b350590d988294d3b214c2aae4a36d551a84bafe7bff04a3dacb579c943a1d2a2ee7738b0a323ef57
║  7129605bf2e1d721d68163afb539402cc99528b665c3bf435b40f072e9cbad852d0b3cc7ae7a6beec27136a9aebb944efcc3ae975209a1e5a087a3355148239b
║  2895c293a8880e1f136ab64c8d97e46e4c0851d30dce541025755a77b961daf3c9137b42830dc9bf52fad7040c87b14881da33c9a734525c671d2dec63364860
║  e75b66954a6c5c146b5deb32390c3ff6854e69b373745f2cc93f4074be2a9e3b4a5c2a31029c26a649c21c34d4d1c9cead66524d7ca398c38bdd650161f29599
║  749ff4af57f9d71a0c7274d85223db0c021cbdaca131a8402b0fe71cd46a567b53d14b0a45d3a64dd4194515c191fae5c7271121005e1c34ae7711fb8d15335f
║  158ef70f59f8a06f39fb03a3ad2a2b8847809c4948970a539df2172a19b258dad565abaf9efadfc20d53b4a8e627e8741e5e5d6a3977925980eb5758ca3a2968
║  860af9d92c10cd221f4ee14a43f874ba881e4b159a5c9770fd5cd57af15956d4fdc23c19767936fc3f7686600b19716adfa6524361b0defb5d63c051bbfbf423
║  4160912194d220e58afedd7f77fbac9370a57222cc53ccce9b9378d6f9c694e500c74be96f083f747f5093f078a445c431bd0aede08b0a95ce2e134c08da82b8
║  fa78e3efafce99ac65986abbff786ca32944732431a4435cf7a871d203c677bd1f1d5ebf30f25dbb85bb3b5b9959ab053e67ee853c86fe12fb5d24b92856b031
║  ca3485add8d4523fa6d75c3fad22063f72aee0cced5950f2b9cb34cfff9aeee404fba52f1efea0d9bb705502f969db742a236167c23c073788dbcba0629d1bb8
║  127e7fee915139720c40bb84395719de9683584e2d37ffce6cbdc2b7b86874654e18a512e03ecc19d455b8d8a01f0cda256005248201267a36d4350aba802943
║  d62903230356b525977005d7fba988d89473d591f67aa68573cf47c89b2bf58826b2fb39c1569294e398b8b8c4c8275747d97d8de75aa03c25e026e58df6a053
║  aa9eaf6825bac5fddf2e4b638910f4b302153605da278a8f949f9682356d1231f1a61455cb2bfe08c152c080c3ae43f5e8d326ea94c2a8d372253ce4b1c7cfc0
║  7638f8956c5f55e965639266499502e4e4765416ff06570735d2949aa349682f5a3cbcfe7a7b0d0f63428dd20069a9f4f7d0831618593d7ce581e842d487606f
║  9894302af13bccf4d0072e23421133d6acfcdcb8a0217cb859f3012a50b85a1f3a69799cf79540077c1b4a612679037302b290b161f8c757d073950b922c235a
║  6b2568b7ffe868ebf0e388a17063fca3c3ca03fdee0f986ba3f0d1a80958dec45d514558e4e77475497a65f0cfbae19fb6f3f23301807a284eaade1659a02591
║  2e269ee0b25b9b78dacf200c6dcbd4e161376452286d0f5a88267966266c0f73f576c9cd0aeeaa425787e7593e3a3e72cb00235404c88b6c51a201d5b91865cd
║  512350ac6c8511a8c3e158a5a5ee71dfe04072e6c78700f6ec2bf53bfa8ded8b33940f35e3698e49b39de61b150264149e55ef48b42cd138311e77c9c8676207
║  3f0ce57163503bd9d9cd79d5ac1588f27f151197539b484c382bf2c304a2ea60ffa486620f2cd7dc7b4868fcd1afc3a79ad983aacf3011c2fc466d96e76471d7
║  f851c73f68c90f13d88606f2cf9afdddec8fd4795eb4196e4e039c6e216202e5f9b68853fd2a706cb4de09a47f38afe042f723021147e05fed542789f4cd960b
║  f722575950b14279cd8daa0a76547de1568afb8286fd02547f27c454fc41e5dde0f91673606a6d6cfd18940537688e5cb851e5f9aea63b192ad3796da9b85893
║  acda848eb77751e76ab4f36c39fb01371522765537573eccfb56b5fd9605ab0bf3beaca49e6fce04a2afca7c5ec183c3505d0760e8ccbddfc4305bfe53c2775e
║  9269005465c3a61d600a3ce5ead46a611190177cd63bff127a331149aff222b88eb345ebd25aabf7619f794e4a8919581df429072c8dfdbcacda0f2b6d0e3dea
║  417977eb0cab308691b2bff2e4e0ad0f3d2b9aa7dcd623491fba807316ca4b228c35536b6c7796d677423803fefb23d2cd130d5338c69747b187dc1d98751ee5
║  9239f86384213acddd6ae1bcfc562e886b85867feb235789f64af3d7781140c09347705fc71ba50a342740255377f41a87ffb361cd3aebf762c0009aefe011db
║  76976648013d595f9a25b08a20afff5182ad74d3289b1c1c84431a742cc6c7fb4fb7a6210e1efd5a3726612ebd6579e29f421a002828867c4b768506a9ed978e
║  ddc14496888197935b4423d89d23fbec18e2bdcfa3815206c0b6725ce1201c6a2b1adc46f8df664ec4bae5247f5087b767c7aa34e47cf20e2208ab08056c23bf
║  cef589fa5501299d7bd6ab26d4966192916dedacd2098b645f1d983d4c6759cf8326fe76c39be4a582814becf62926038380528ec46461262eea832ca92955ad
║  48b584e1bc72e661ffac37e6ff5def7f91e5aa20b2dd2d74f8758aada62478638861fe549e9564c2a1d11fffc385ea5c8e12f1115e87fdfade93a97fc17b26b9
║  55480bfb40f65751447475ff7cb43ccc3b1ce17e960b09ab32945cbcaaf41679958a8fa2394f3517e59ce0b415e45e65ef019c31c252ab9ddcf2f24a9d308f26
║  b21a93b0427a5bfc730de02d6073b84918830e07554326165046726f5bdf91dbdd0d7d3998a86bb9ffdd9beb1c5bad879a0f6ce7a5b403634ddacb1726218ec1
║  8fd1e135cd5bcafd488e3857182a6ab59fc1178da868f70e11af06c7012852d060628cbead7c7d9e6ccb8073a967a1db775052875e5a820315f67583694cfa41
║  89b2b5de0a71bb1546e429add4319070d532020c98f015fdffe9583fa636aea78cc52def9741cd62aa36de016566b67acd6273f8783c865ca9442fdf90a91d0a
║  8e6b66871d28ccd6f23a3b6dbe801a93f30a0e629880035d838da17010621f8e541252ed0ba4d263fd012f7643e5df0accda905bfffb00e786c125270cbfe784
║  f0895b77e17fd9e8ebf3355b05f2466d16a830b956456dacdded42997646063df6a331e6cd392f622b53f283768a75b679f83bc24a59e687361841edcfb9d3b1
║  c49f16df9298b5ad4ec6b310564f654d70bff5714e01760044470aca9aa2dfaf32bf507ff708deb18e602c78ad5ceced507c2ac5d527e791ae3548a5b33a0673
║  572038aba1b56fd879fce20533386b35c21811615429a0ce32f67c7ac462ea4ff9152f05d883ff8f44ed315a8140f0017a31465121a90267632448d04e33347e
║  ed2b779ac90ee38b4a9ff8ef37209d6d7a5d8b5eb2fbf6241228a679d48465466bb32f59261b5a60c8a3f9e704f6e08f79eb4e079518de2e483df469bbfbe9a9
║  da369067e244bede4f380b01b97fcbe28b282a0626be7ba1c39716a29289156b9367b6e7a14f56c57835215b308ae38d1386d1d53e2292938a0e1d0826a3b731
║  0bfd59c9f9f8a2ccdef285da8381b4914920a22989d1cdabd749d2b6df540690bb5a38c67721ccb91e52fe50ce9ec8cca5234d8a3cabc6ced4077d9d8b375013
║  0e86da498ea94c78250e6f4dd1e59eba953dd5cadf4cc673c63fe7ce07ccad16de92cdce59664e049023ba07bc2797f96b47ee1819e34e84685707bc8cb8995e
║  7f0e9c1a170fa1195bd1df0f784999b1e317cd5ab1e97ec020549075cffb1e0d6039bf4e4c18d37391325337ff4e62a6700fe04768744d80f3ad7a58a58f0bf2
║  1f71bc58aafb7cc0343db5971630a0f4e5c7895428d85d9fcb13e9053eebc7f60e29c6d559626e5caa79a925c4083164f72ff6ea745eb61f91c424ff360e6279
║  e593d6959293cadde2667642b1d65fd9e2042b75efad5191f68c5b8b555ba1ad9ebd86d08c49a18dd67406fb1321777dbc015ed8fd66643247be1c785c4ff9af
║  698541abc0bc58bb1681ecd6a6d8a696522a241221bf7d9bd97e968e795be7abf2f325f0a0c72f4365b318ecfe59d6ff7ac545f27ea29c63e571a2868a2781ae
║  b05d17bce584b431a57d4d052a213dfb75190ffcd0109657c2bcd1085807cc11ec69a61536b433eda52a0b37220cf8057e3b3808841d6c7195288b212e0e2e10
║  dc052601dc83a90e8ae99e41b21657d90d90f3784329b9cc5cd1e50bc1f58729e5a1332023803a1560b0bf7cfcfaaf12b137bd7a8fba1818a4cb49332f48328e
║  e83e236546bf5ff2de55922fb7445f1ac5254732a31f1845cade35584c2bf19f1e01b4a7845cc2ac71afaeb6944adc0937c113e342b59eb51705ad7e75389d5b
║  7642ac606fff433999e8d97f9dde50da220698545244623e770eec22c785b520095a429e1971609e80ce6619cc86854b5c04870c37335219d7b365bd7cb384a9
║  572c09ba093aa721276c3d6e911e4dd5eb8a754b6149e77b673336b5cf372447e17b22afc25f6c63ece78b131782b040b2a2bfcff03fe55574ab4d8b18e95538
║  18e29d9847bcc9a641402d785681c48be343d3ca50aa9e8c2c3d44baaf4cd0e1b908c6f6ed784797446e68d47cea0261c1abff66f4df74030841961de5324add
║  e34aa240d2c0b160e20c40554073ffbfce3a16a126a4d9c22e6f4fa9b620f7621b2d0f06b3cb936465f58a48ce68870f70b7ab2e4560706534041a39d907f058
║  320bf19247b3a79ecfb4f5c4a906b4852bbdb0f59a726f8128853f2fdbdad47dd01f3b661045db8673a7dca340dd6b236870f6f2e9be30dbf81cb715d9164ead
║  a68dee54706046c4cc42a635d1ae0d071cefd850a321c0c32579b77d0ae7b3dbbe2cc3f42e40e35c0cdbf5fa60af2e9c945a1ae23037cb02d572da27606c7d88
║  539e49bf830fb7687af1fd8878d73d9d0dd6aedf77700e7c112b00f37f67a1e98c211376059d4239e4e1dc87ecbaa90f2d333e33dbd88c082f1ebe6dfaec1ee4
║  9091f5b4c4e44363edf435d1a9db29ac9fa16d47497bd21e1d9363845e8ff0b11de134aced1ba05f938d38e3b07f40debc446daf7c52051021f9388d8541e96d
║  9cd38aeb8df7c32e988489478a91143b58c782c926ac68a251e07fdc5c815a232274371cf530ea7886612e291be53e9732e1a3700b06c259e1d395601bb9c041
║  04fc2142b27ad3d629cd16a2ebfa203b23f6e6d4dae9bd4ca93929b121ab9d5988c1ede88093aaa3c42be1a0c26652edaa5d27c448df16b30c4c02b4f99483eb
║  87e52f4bdf77eb5a86a8382dfc718b5f4497fac8026be7f4a478fdac5a480338f350e543cf548c8769037a07f758f025f9f0aca58ee29e06c4333dd06c63b365
║  bfadf8a1957a0572f47ce5b050abeb718eb938cbbef75b11fe50e5dbe526e2f828307c0480f2c509756ed640345319781927531310cee947e342ebe260952ee9
║  2836809aa8f227516d739cc3f212232d5d7b8de01121222350535a61727c87c3c6d5ec3f8cadc6013146567baebddbec414e7eadc9d7f6030f141a3141afcfdb
║  f500000000000000000000060d142327303741
╚═══ 1 ═══╝
*/
