/*
UAGL ─ call.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Function-call codegen — a faithful port of `_split_call_args`,
//! `emit_call`, `emit_comparison`, and `emit_scope`.

use crate::expr::emit_load_value;
use crate::func_state::FuncState;
use crate::helpers::{decode_uagl_string, parse_condition};
use crate::tables::{cmp_to_branch, sysreg_map, GLOBAL_TABLE};
use once_cell::sync::Lazy;
use regex::Regex;

fn re(pat: &str) -> Regex {
    Regex::new(pat).unwrap_or_else(|e| panic!("bad regex {pat:?}: {e}"))
}

/// Split call args on `─` at paren+bracket depth 0 only. UAGL field-access
/// subexpressions like `obj ─ △ field` stay together (a `─` immediately
/// followed by `△`, ignoring whitespace, is not treated as a separator).
pub fn split_call_args(args_raw: &str) -> Vec<String> {
    let args_raw = args_raw
        .trim_end()
        .trim_end_matches('◇')
        .trim_end();
    let chars: Vec<char> = args_raw.chars().collect();
    let n = chars.len();
    let mut parts: Vec<String> = Vec::new();
    let mut paren = 0i64;
    let mut bracket = 0i64;
    let mut cur: Vec<char> = Vec::new();
    let mut i = 0usize;
    while i < n {
        let c = chars[i];
        match c {
            '(' => {
                paren += 1;
                cur.push(c);
                i += 1;
            }
            ')' => {
                paren -= 1;
                cur.push(c);
                i += 1;
            }
            '[' => {
                bracket += 1;
                cur.push(c);
                i += 1;
            }
            ']' => {
                bracket -= 1;
                cur.push(c);
                i += 1;
            }
            '─' if paren == 0 && bracket == 0 => {
                let rest: String = chars[i + 1..].iter().collect::<String>();
                let rest = rest.trim_start();
                if rest.starts_with('△') {
                    cur.push(c);
                    i += 1;
                    continue;
                }
                let piece: String = cur.iter().collect::<String>().trim().to_string();
                if !piece.is_empty() {
                    parts.push(piece);
                }
                cur.clear();
                i += 1;
                continue;
            }
            _ => {
                cur.push(c);
                i += 1;
            }
        }
    }
    let last: String = cur.iter().collect::<String>().trim().to_string();
    if !last.is_empty() {
        parts.push(last);
    }
    parts
}

/// Emit `BL`/`BLR` for a function call, loading args into X0..X7. Handles
/// the `__memcpy`/`__memset`/`__asm__` intrinsics and indirect
/// (function-pointer) calls.
pub fn emit_call(func: &str, args_raw: &str, state: Option<&FuncState>, out: &mut Vec<String>) {
    let args = split_call_args(args_raw);

    // Bug #56: __memcpy(dst, src, n) intrinsic — inline byte-copy loop
    // instead of `BL memcpy`, so bare-metal doesn't need a libc memcpy.
    if func == "__memcpy" {
        if args.len() != 3 {
            out.push(format!("\t// __memcpy expects (dst, src, n), got {} args", args.len()));
            return;
        }
        emit_load_value(&args[0], "X0", state, out, "UINT64");
        emit_load_value(&args[1], "X1", state, out, "UINT64");
        emit_load_value(&args[2], "X2", state, out, "UINT64");
        let tag = state
            .map(|st| st.next_label("memcpy"))
            .unwrap_or_else(|| ".memcpy_tmp".to_string());
        out.push(format!("{}_top:", tag));
        out.push(format!("\tCBZ\tX2, {}_end", tag));
        out.push("\tLDRB\tW9, [X1], #1".to_string());
        out.push("\tSTRB\tW9, [X0], #1".to_string());
        out.push("\tSUB\tX2, X2, #1".to_string());
        out.push(format!("\tB\t{}_top", tag));
        out.push(format!("{}_end:", tag));
        return;
    }

    // Bug #57: __asm__("raw asm") inline — emit the literal asm directly.
    if func == "__asm__" {
        if args.len() != 1 || !args[0].trim().starts_with('"') {
            out.push(format!("\t// __asm__ expects single string literal, got: {:?}", args));
            return;
        }
        let quoted = args[0].trim();
        let raw = crate::helpers::drop_first_last_char(quoted);
        let bytes = decode_uagl_string(&raw);
        let text = String::from_utf8_lossy(&bytes).to_string();
        for line in text.split('\n') {
            let line = line.trim();
            if !line.is_empty() {
                out.push(format!("\t{}", line));
            }
        }
        return;
    }

    // Bug #56b: __memset(dst, byte_val, n) — inline byte-set loop.
    if func == "__memset" {
        if args.len() != 3 {
            out.push(format!("\t// __memset expects (dst, byte_val, n), got {} args", args.len()));
            return;
        }
        emit_load_value(&args[0], "X0", state, out, "UINT64");
        emit_load_value(&args[1], "X9", state, out, "UINT64");
        emit_load_value(&args[2], "X2", state, out, "UINT64");
        let tag = state
            .map(|st| st.next_label("memset"))
            .unwrap_or_else(|| ".memset_tmp".to_string());
        out.push(format!("{}_top:", tag));
        out.push(format!("\tCBZ\tX2, {}_end", tag));
        out.push("\tSTRB\tW9, [X0], #1".to_string());
        out.push("\tSUB\tX2, X2, #1".to_string());
        out.push(format!("\tB\t{}_top", tag));
        out.push(format!("{}_end:", tag));
        return;
    }

    // Bug #58: function-pointer call. If `func` names a local or global
    // variable (rather than a function symbol), emit an indirect BLR.
    let is_indirect = if let Some(st) = state {
        if st.offset_of(func).is_some() {
            true
        } else {
            GLOBAL_TABLE.lock().unwrap().contains_key(func)
        }
    } else {
        GLOBAL_TABLE.lock().unwrap().contains_key(func)
    };

    if is_indirect {
        // Resolve target into X9 BEFORE loading args (X0..X7), since arg
        // loads may clobber X9 themselves; spill it across the stack.
        emit_load_value(func, "X9", state, out, "UINT64");
        out.push("\tSTR\tX9, [SP, #-16]!\t// spill fn ptr across arg loads".to_string());
        for (i, arg) in args.iter().take(8).enumerate() {
            emit_load_value(arg, &format!("X{}", i), state, out, "UINT64");
        }
        out.push("\tLDR\tX9, [SP], #16\t// reload fn ptr".to_string());
        out.push(format!("\tBLR\tX9\t// indirect call via {}", func));
        return;
    }

    for (i, arg) in args.iter().take(8).enumerate() {
        emit_load_value(arg, &format!("X{}", i), state, out, "UINT64");
    }

    match func {
        "println" => out.push("\tBL\tuagl_println".to_string()),
        "print" => out.push("\tBL\tuagl_print".to_string()),
        _ => out.push(format!("\tBL\t{}", func)),
    }
}

/// Emit compare + branch instruction. Not currently called from the
/// generator (control-flow codegen uses `AArch64Generator::emit_simple_cmp`
/// instead), but ported for parity with the original public surface.
#[allow(dead_code)]
pub fn emit_comparison(cond: &str, true_label: &str, state: Option<&FuncState>, out: &mut Vec<String>) {
    let (lhs, op, rhs) = parse_condition(cond);
    emit_load_value(&lhs, "X9", state, out, "UINT64");

    if rhs == "0" && (op == "╱" || op == "!=") {
        out.push(format!("\tCBNZ\tX9, {}", true_label));
        return;
    }
    if rhs == "0" && (op == "△" || op == "==") {
        out.push(format!("\tCBZ\tX9, {}", true_label));
        return;
    }

    emit_load_value(&rhs, "X10", state, out, "UINT64");
    out.push("\tCMP\tX9, X10".to_string());
    let branch = cmp_to_branch(&op);
    out.push(format!("\t{}\t{}", branch, true_label));
}

/// `○ args ◇` — MRS/MSR/cache-op/SP-set/SP-read. Faithfully preserves an
/// upstream quirk: the store-offset checks use Python truthiness (`if
/// off:`) rather than an explicit `is not None` test, so a destination
/// local at stack offset **0** (the first local allocated in a function)
/// is treated the same as "not a local" and falls through to the
/// global/register fallback path instead of `STR X9, [X29, #0]`. This
/// mirrors the source exactly rather than "fixing" it — see the port
/// notes.
pub fn emit_scope(args: &str, state: Option<&FuncState>, out: &mut Vec<String>) {
    let args = args.trim();

    // MRS: ○ dst ─ SYSREG   /   MSR: ○ SYSREG ─ src
    static MRS_MSR_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*─\s*(\w+)$"));
    if let Some(caps) = MRS_MSR_RE.captures(args) {
        let dst = &caps[1];
        let sysreg = &caps[2];
        if let Some(reg_name) = sysreg_map(&sysreg.to_uppercase()) {
            out.push(format!("\tMRS\tX9, {}", reg_name));
            let off = state.and_then(|st| st.offset_of(dst));
            let truthy = off.map(|n| n != 0).unwrap_or(false);
            if truthy {
                out.push(format!("\tSTR\tX9, [X29, #{}]", off.unwrap()));
            } else {
                out.push(format!("\tMOV\tX0, X9\t// {} = {}", dst, sysreg));
            }
            return;
        }
        if let Some(reg_name) = sysreg_map(&dst.to_uppercase()) {
            emit_load_value(sysreg, "X9", state, out, "UINT64");
            out.push(format!("\tMSR\t{}, X9", reg_name));
            return;
        }
    }

    // SP set: ○ stack_base ◇ (stack pointer init).
    static BARE_WORD_RE: Lazy<Regex> = Lazy::new(|| re(r"^\w+$"));
    if BARE_WORD_RE.is_match(args) {
        let varname = args;
        let off = state.and_then(|st| st.offset_of(varname));
        let truthy = off.map(|n| n != 0).unwrap_or(false);
        if truthy {
            out.push(format!("\tLDR\tX9, [X29, #{}]", off.unwrap()));
        } else {
            out.push(format!("\tADRP\tX9, {}", varname));
            out.push(format!("\tADD\tX9, X9, :lo12:{}", varname));
        }
        out.push(format!("\tMOV\tSP, X9\t// set SP from {}", varname));
        return;
    }

    // Cache flush: ○ addr ◇ — unreachable in the original (identical
    // `^\w+$` shape already handled, and returned from, just above); kept
    // for structural parity.
    static ADDR_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)$"));
    if let Some(caps) = ADDR_RE.captures(args) {
        let addr = &caps[1];
        emit_load_value(addr, "X9", state, out, "UINT64");
        out.push("\tDC\tCIVAC, X9".to_string());
        return;
    }

    out.push(format!("\t// SCOPE: {}", args));
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ call.rs ◇
║  kapsam ─ 10685 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a4e4b02c87ff180eb1db2b87dcae44a9823d63c3797e449caa1164dda73fe41630ca240fcb2fffdd9cb130eb40a93d8e78d125052411680f0ec32d69ccf47c03
║
║  9d10f3c7952372a37c65ac188e819a9a7696345d985b0e82392f5a8967d8bb2247164222a7d22c2d3ddb75a0ba18a58c29960df387fcb888d9a6bc2820944036
║  5add3c0e9915712ca09532c2ed07017bcb516b66e018ee4baf737c81d046005813eb5b042cd9bb374d379fe57764efb8e506ead6fef9bcb7caf41ab0d45bad63
║  c411d7c16049d86e4adea42ff71eebc3edb5af637684e7feb7e3d8fed6ffd574735d4f36ec5472587eef76f74acccd2c12c8bc641fd7ca7d8a95c7d9bb47dea9
║  dd8413f97f7a31897c51ebe723393d1cbf9ac021ec4d114511dcfcbe618258d74eb695cc2af9a20947f134ceeb1529f3b07c587379bf847484692448af252f3b
║  3b0ad6e14a67046b59094a8a09dc0dcfeb6a1874b8c7910394c81038c1826f865b5bfc15a0608ee567bc6c7895e1d25cd299adf100641e7f6c0cc2443b0545bf
║  9a026c529fd40b02540123718ff8b9edfd9c75d603d0e6a49736401e020b006a33ba716c729838803fb80379c7d6975ef7d7e66f47ea73a189f0281b51dac6ee
║  2389fffd113e3f87a141d87aa10d351255e01fef9273ede5813677a9f1e2f201138d002587ce79794610d2732b02fc562bfa0d506e5647eadd982493cc17ff59
║  d091d2c427d8a7455eac418a04a0a6ad90685fd5fff40b2cbb40dc2c5dcdcd3e9475b343c1047bea3aa5db5fc5f77f6fb62811e8294f2c95be46e425cc13de4e
║  e03708f7416a37104c1ddfc8aa067012e739f77ada72e2e5aad0ba409e87736d2d80775ff65f3136bcfc0da66b0e88f97c564ee7a812ff186a39038f63f7c2c2
║  6fec9eae7f910b26bddab3ce5fb51d8166dad3c2fc5cbe7f206648aafd558876dedb1d4349c097fc4af172db342dadad4d7e74632a12358020175eef01f3837b
║  6efe66c5f747e20cae7daf793fb7928ec2d8eab960f375266f18ffea42616a74b55743d35fcd78461715a358648c2efbe26d5e5cc289db5a6a50447f8edad1cc
║  b766cf1b2e96e0407c45d7a7db1f1ee1dc37da6330a9a2817e86131f1d82eea729c6affdc764cee4978999146c36c4fe5994c1ecb809335175df1c36b6e5ce53
║  f76bb086eedd283ce6ad480773f7c37dd298d95ff8d200fa22c089dcc8055d25ca6e43cf758fb4ad8652ced0252fdbc1dc743858d49d20b9f96409e842000a83
║  84a301eb4536518e4c4a795aee02b451efbb08fd49dae5402ba1d3f4fbbbdfe7d321afc95546714baa0acc8d8aa41962fa7ee7e53a14e5d977a35af3216ddff5
║  0178d5071de2b3cad87c1202097a23aa75a0f86db004be75aacc99767d2724244cdf37b1c4a6ad00076a668c23c31b84b627d4b02c174dfd0669c0ddfaebcbea
║  bbf9d0cb21326750a350ac68cf918674f6d15ae26e97661da9b3d22afaba22adb033fd896a8693e329c39e4c29d99e26ff518da0699705774f8c1b7a6f1df7a7
║  64d5c347568259a74bf92516915631fbfc0210c7a166d8b4c096854c7da8bebcfde510f3ed563c806b15f34d77cf4d9d0bc9d8f987a52db3f107c4dae79def0a
║  6621167f1acd0864cc463aee5024f970bdbf82b1febcd24e525a5656ff3d58a3e924e35b3cbf0dca1b033d58e950b824a7d3a494acad8137aca2aff8c2653d07
║  20a8c8ac65733d5c182ae49021612987513a70a8b5bbe06196caa389c8c51302fa3faccf452a5224ddfde54e89277d8ec2832b964386df89947b58b15c5cfb78
║  cce0b39db5401e79a35d6f5d5eaa37be24d8603ee81273778ec84e3b4e16f3e79f614d6686e637e0b5845bde73d36e66e5204e5456abccc1b555496b5766d410
║  e41ec0af39a79039d24af6e0e6442df805a0d38fbbd5620f930df94784d2b71434eaa72b87b76812243a1e5333cb408d589c1dc777ba2b1b48b665b9d5b051cd
║  3d0e3321b09d3844c33ded51507492993dfd465d60d4fecbaa240e85f033d62150f47e70a4cbbda2edafd5b3d2c77fd04565284c1d763ec98a60ef4687ce1bbf
║  3f271fd933075493e3908d61d9c2680e8624427cea6a40695eca40ff11624d4996d2cd00e221c2227ba0841f8ae75a5d687bcc95f3402e5deeeae5174242f7dd
║  1371c3e3e323e4b05dfd2cfe30616e222354add1219dd1d9539ffa92c7db7f24e23b477c8fa9b4617d8a748f5a76ee240e153f5bdfe74dd061b7e86ad3bf362d
║  b797cd24abe5149821f4d89fcc8ad21ff7230b9495369977cfb097829db56958fd4f9dfe8f1040ac05c1bc76c1f80721d7fc248d2a7b53169ce7148acea6e6b5
║  c4599f693b9f1e9cb11bfb05242695eb713ca09808de281410366f2a0268a85200b788fddadd86e601d65114eb10eac33938dbf96eeb8a30f067413158838ec7
║  4899b8fc91e5fe8822549755200db97a0f6988cb55f79a45ea86c376b5df1dfb2777ca21a33e3137ef1319fe578d9d832151a9161d3fec7bb8c34f6e8217038f
║  f4c74613658383f269984a7a9c1e9027d238d60f90f7806587d2a2692ca2219419cfda7fec477da7dfc67319eb262e05c2b5667827525f3251fdbe873ba51a84
║  1be7fecd5d54175c7d74251c6dc9c55d252a0e7297c16f08fe62e8e2a85a7b9d466980f9be4858bec54429ff947e3ee3851664d2a6959968d571428a3d955e6f
║  86ab616e2ec0061b580252ce55d242a5988e9492b2fe4d7ab30f0a120452fa1aae007201315f222fa85149cd7510dc8a4f2d2f3802d869461172d92674a155cf
║  433788921ad52fcdc0d24a07d877dc885b21e86b1b4a256f9cbc90d5df851509bc43472d06d9e0701622493539c4659c9ae77cf5bb0ca748dd01f3379b0ff76f
║  6dfb611bd60bb702012cb01c31238e8e7f0a6ade3118827867020199bc2b27f09d81fccf5f972a71e75ff5b2be5a29122ccd2f7b99147fd581f87be33163d595
║  6c20b1d2a1e4ff2e75291bced104d2ce50c26c10ff9fb5c7e18f181e9b8c8c351c8b20911b2f43d42a96d99bd0a6b599ca282fe379945cd8560de5ae41bfccab
║  3eb2cd5dac3f7c01480a0ee3d7de8695b959ae1f708a7ea20bb987d02945032028b17b973aa84bae53f0d7d7eb680314de28d9df007b976a9311cc40f2d34eed
║  efd848d54e1ab1a59781f6fc11f7519a72bde4e4aeceec1fcb0217a6f53c8d2d9b07aab98fe4afb2ab15de3fd2d792c55c50453235a194f9f59986510e11c839
║  63610c32bf6aeae3d812dcedee7aa477dfab9d2430fdb2f0b783c4bf7a81bbef9a6384879de1661e9901b85b0f3b13e5a40222e2868cc2b537073cfe6ae71011
║  a84331800d190a7e2e5eaa68acca0d4c5b6729c902e5af9bc84c7a3443f20fa42a1037d85778c21c34bb373e6862a83164515194b54218bc6f93099405d3f5c1
║  d4e4969c4b9198afe1efa6c0c56c8accb152966047c2e25983dce12b2de013707b38f3a90e31e2411ce59e862cf042bc8437c19f5a6eeb50d1dbc77bcccf8cf4
║  1aaf10564f5789ba3d33e478eaf5f7d83745e1b2beea3cd8db038334e7815eb82df4992bfd137b9128abcb7713b6fa3f566355d03a67e5e6d51a031d2737fb99
║  57344ae5189a745f33ed590196cf785cbfd75fdb8d5ebb9dc675f20303a760f6c6308b90d7aca85a333f760003f7d7ab904a7b6256e95534ccb252211b8a6ade
║  00c076f716f59093173397c1554500942c048a9357cda52cfeeb6d2abd523ea9b223240df1c02ef42cfe03f704dc6cf0b1219082149a0d0de5436d9f11225a65
║  2a8006d6f1d25e03a5dcc6b13a25b0a9feb2d75cbe5d4c8dc9d56590a00667ec460e3c2d8d73c4c64f5649980d4b0e1e9effec0395c78e2cf3a15f8b9d7d0ac2
║  badfd6a028826fa3ebdf2dd07e2f3d95020a2e9e434dc115065be6604dfafddbf180303fcb615c43167c4e8fef6e1a3115639717cf65deb9d548ef0af4166db2
║  9c60a5f6222185cf283c3345eff40c3d6b98bf45c88747680e23bad85a8bd78c027470d949a501778dd7866897d3a7fdd3a6f9e3e0281cb5595e2750ea0cda51
║  5a0a46346e4060ddfcedcfe4de464485e8022d46e6292594faeec9332ebe48bee8f3563c71912d5e1786018a4a01a28db83744a893dc9018c17f2c85ffce1a06
║  8a1ce82606b1cc6007ae295de940b81dd83a4740fba220029faa4b7d9c75303892874596d210fbd3c09f95112a2258cf58e72e86399432845505a80abea2abbe
║  f82ff006a645ef5dfc4bdc84645e58259cb935aea243aa7e9b03e2c8f82bbcfdeabbbace401dd879376bcf4ac9153d79b855f753c606e30b25b4e51a777a9393
║  536a276a4d508733b3c6cc0de0a204351d9733c1ceec70658319adef1ae5afc855fac549b64862b56c66d73cd39c29c593b0063eb9e5925f908fcd4fa9cce273
║  1eabe248f5f8435a1ed1950ce63e18508d9296143ab0fc3891615bc13188a753ed07162856ef1df9f0538f668d0bb43054c3bd80998660315e99596fe576f20f
║  1680c89f013c4fdc17e38d3fd182ff38a43de1ae7a20bb41f057fb6a96c421b8fa8000b855c078de33a4a593ade0f69a7d8a8676b5e11172efbca9fca2fef53e
║  01db97a72390814068158d55ae57b4f723cd2d1cea222fcb99c52b520380b03f87c0467fb5b05655d57fe4410784a388d3cedaf5e9998a7e95b9561336507e8a
║  e7f51d5896f7dcf844cfdd6d5e60e1a5ef0ed44ad256ebbc30a925b6e74746794eb63dfa1d3811620a5d43317faa575c5f3ee071377f7fbc7be8e98cf605b6f8
║  018d25b4a35111e7009aec85c58f2ed043e59dfe453543af81193fe03a26df6ef23df43adbfc2f5089318d5f920834de1e1c20842d097bbde1ceaeaf97e14964
║  c12d40407a207647bfe6f91839cd1c8324d28385d24f559d7771a6c94be2d252dfb1fbf670925de4152a34aad3e6432a7c1a3b57c79428bff676a02d4101abcc
║  0ab1771517277f19973bf4330c54167fb1daec02ecb102a1fc4a17f7e4a9d9285b1ad8ce7a103722668bc0ce0b669528e85efa1b99a89839ad5300e0e2618956
║  0c7d9d7ab90d5e1f6e363a3857c4d539eec9e7ea7cc23552a2498618d7ed9f7202e7d8b6eb40b2828603588c3f0bbad6f13a4425ab461f1740eca2e987637d2a
║  1a8f3f36e90573b03bc4c7cfa80f3528a3dcd5974f56d309d5c95fcc0c158526f53582b0af948606036018f25f71afdf46c5af4432e9d25aa7d9f12fb2c228f8
║  73daa9e96a797431313f2974c6264c06e059b9db728847e24bc190303e52c6e8e5cb52efd044455e9d142caee5ffb2dfa709d272c22a22a26f53e2e06bba1230
║  1293afd702a70ada87e6567b8bcd644c5a9f95b1a17ed9a3fa2ca60ab03ed029bc957746f467fa9138cebf19bd00a325bd3fa0336d674325dbd6e159d1f82ccb
║  902ca7e38435e942f6c0a321d64cb5fc421d3914413f6ec473ada6ae92ea8e1904ab2801b08aafecd9eabff9744ca272fd2f4214fdd1622c0e8e8835f8b0ef58
║  0a7db21b435bbeef8c5c2a000e7a2f4d01e5efb139c165272715c56c69f4d85b98dcfc05cab52b5c62e44581f9498f23651096bacab198848bb148de87d68a19
║  ef3fff40adc8e30308780c053ea9b5898dbea43ccc9281619f30ba6a93e44a033a4cb2e78fa8d574a582d50fde941e1b0531092d14a10629a5cfc93197d2e5fc
║  d1bbb716ef409c3ae296ea01262402f20116cc8842c5c6cdd647841b46989faae3f1607c39ceec23fd47f1251ad0664aec73310370f56b28d6574cc325880d79
║  00a2af408986c0babc71a8f091df3191deb727a57b8e9fc22ed903001a923a86c1366e60481d5cffd6081ec4eb7801163ff9515b465da0bdc73a2ceb18a471b4
║  89faaf3f54723ab56a119f49d9184ff70856f5f3832b498dbb12bbee8cf8f23407806052fea40fd6b6aa06f3011f177822b4d5618bf841f97cc340673561cf0f
║  e21a1cf5b311d4bbc8e7b86201ec45ce8d3aa9996b966cf676880afb6684b08e90017a38ee49d08765c4551fd615021d9965ccc716ad0b090623f7f5acc4cb53
║  27a259c59d19dcfdadc4ed309786337a52bb81a1e0ef76182fb1a9329c3cbdaf85c3fa2ab8600ce39a5a0d0d4a5de4eb5bb23089a5dfec89c4ec49d66b521cf8
║  bf0146d82262076c21357a65ff605c38d5368b9a85a4588ec50288cd7cf0257083fc072c9c73492b529048fbe024c81fb1943dfe0a5768a9b21be71b726ca2c6
║  4fd7d019a6357d8c11490e57c4318c5778c5a42f1267841a7a7673d6b9d1aaf5f218b31c55a2eb8121babfe0395741a58c47f2fc0a2cbfd02a32a339e47637d1
║  21ccec18e89d10992b9c4c21c69eec26d9417f79898c54abfb30e560a1edaa0d99a62b16ec1fea38df451aa6965fd0b93bcc6929c5e2d33065194cb73d8b7e74
║  e50e786ad86b50e68c628cacb1a85d27d0e1bf3dc0c6af82cc0d5b5a586e6d3cff4312e57447448299862ca52f5eaf2b3925078cecdc514ff7210a3c121761cd
║  344f5e677d88b6181c1f32515c6769747584999ea3d5edf203337b9ba5df0431425b92b8d5ddf1f21657747ba7204f5293a5c60d2445496083e120264d5b7d87
║  999d00000000000000000007181e282d333a42
╚═══ 1 ═══╝
*/
