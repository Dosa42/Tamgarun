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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  68b6d4d534020f1ba7baabc7072293a0ee6dff4761ecd5858e43770f30841f2e0eeef296b2573ccf848058d724e56c81681e69a034ab48d1f1fdbcc3d262a40c
║
║  0e5eead67770efa924dcf0ad3c205e13ee9fea52d2a5c86c8709a253daa3f6a5ad0a7cb27939d4e9d305f35e46ad4fd1fe294e04595612adb45153f0b0fb1f3c
║  fc9cccd39435050636b684dd63968c20b4d78f5a244bc285ab01286bcb23b510722541d232411e1c0ffe0aa6041945f31c854ca046a2244c3e44ffc273f14cac
║  4d213c19722835400ee179ca74b09ea1c2596a51fa3f85dd03905dccdc472f967d8b797ca26ce6c88100e113629cf79028bc6c2a0a6030e351c4016d4d3cc36b
║  5f45afdffa56d1382764f860f529eb5dde33efa5d192f58286ec6ee106471e0134f55570c7a0cbdfaff146b82681572efbfd587a37c7ec7f52d2507539f6acca
║  006c5b65e21e58fd70edd21247ab4998ad5211a7dbf91842840f96645d9e5aa9095119455840dd4c9e0782eb758a19765a1681969693aa3fa8e4260949f86500
║  7253d1b68e244919cd9bf87d032e3b3b4195df1661761d4b6ec6d677485789d62ed072506b23f4583fb0ed06b1b374aa46db7e05e068a0502fb5907cb5c2e065
║  0078a6ba7a034f5f798074a25e4fd739cef39eabc1131ae5a3ba05b41e4d24cef619049b599c54dc262dcc9fddb7c5839e566ab26ddbcedc52d5fca0bfea7c6c
║  47e5584125593fb48cce18016235b7ae08174ea6414ea02605b34c10cf15a43ce10f6fd98ecee71be45239bf61636d7c681e5b1cc97f88d94db81aef55f6ed30
║  a3680c6ea87b61b5e0a1223f12ee76d0f54865c16b033097b329d9cb2e9d93d5485b2591c32a89c3c6be01da01943e4c1f1d3234bfdf4f44b6450e95ebda4e4e
║  9c26f0dbee31b7e39ea4e42045eb491e270ba1799fc50a77b61802756325d7df2ab8cfb5f0097f817dd1baee0dc96ef7c6661f58c941f3e750a776bddcfb8b9f
║  e981e50381b00eb473157cfb624870653e91f848bfa6dfac02f045e4ead783df33f8795ca9955486900241dffff714c8cd8276e278de5232c8b63e64e4527bd3
║  549c1bccc0ccd93397c31dd54730c4515bd4d85deb5bd6519f0cf784aa5cdf72f1d1a80e0d964b1bee328deb506c4cdf5bcf5d224fcca6a27f9ead418ed6ae5d
║  c0791a029f3529dfffb91f8fd6ba8903df507a18e06d102129afaf8da5e5d43b4754aaa031dd045872d26545c0bbd7fc1e6063f95cc0e81e5a96a08acef28b0d
║  291259298a70bd1e4d26bb3deabeefb5ecaf205b8d6d2e56be6589be8dd02f8e45d66c3308cf176c7b9ec555733e27b1d536a15cf4e0526a9a1fda52e7ce0ae8
║  c100b71d2d7449490c8a192a5ea8513eb110d0bd81a9cbfbcdb47f497b0f87016461e9998aa643a86e1fa2a5c0a3ece32cf43265732b83260f250299d1266de2
║  34dbc9bdbb74f52ed76392cf5be3f5bcb0ae2c13b4be55d250fbdba8ede1e6c4d3026c7e3697006bc00996c55538537c81cdf7367301d164bd40cfd1e5d80ffc
║  eeb79dcf753214545cb1fdd51001fed75ac29f9589b9774b2ac62eaf3b388c12927c22efd7aa0f8affb6ea7e0732d7e7bc33fd744b7a9f4f8ec393a73053a1ea
║  5f66c87b0ba1ffc7aa960f6c029691367713ab83ced78a2a25cc147639316aa37078ce823d548617f97b1751eb7dd6c1a297406f817a51f9a04522159dc28f05
║  61c981bd0e0e566615fc38898738e9d26a463bd8c30bb16262cdf3a332d3339fea54cf43b86191795edd54f4aabaaf40b6d2b40d191ac34cbc59c039436f084c
║  93a6caedd01305491737902b6d89aec747a54a7af55d76616aa35f508b7375f25890adb5abf036b4faa60af8b268d40a8502bc93cc73a1654eba13297d9af25a
║  4fe6feaa708e0570d3c6a7ddd1f44d09302bb4f8bfb1a6263d4718e1648b61f740b5876c595d174001147de6d3407c5f3ef59daf57e945e7a1ff5c534e6dda29
║  ee6ba9d1b6f8f122bc9af7aa4762dd0a474cf26565a1274477a27937a7aac163a1ab4be30e0736763bee9209f584fcfed88c89d507a3833a6895c7fec27667fe
║  15656afd4e1b4e80445691708e472a66af45a3aa9f70d1605c245bb39f640c75de60e0076b025250d1f4989e5988b3d4d607b48a495c4ae2b2de43bf6e286f02
║  d90b1a25d3ff6d8b1b34f67d74a26e036415026cf39e76d0021bb77f21049b7c089e2b0acbcfa1f2324aea7bbd587a039ae8a21dcbf08dd00c0ab84108300b13
║  fa481a607e218be8bbcb6f37a7c95bed39e86785cc16b5428fee0a7777dd24973683121f876027b7638c08f27cf3c610df5578aaffeded668c04ff46d2081881
║  942dab0749d4270f8eb9ac1031239aa23384cdec77fb464991e2170667d31500d25e4a8875b829f61bfa138eec4d0178a9f0603fcf04adbce33ba130003146af
║  ce321ffbdbdf092962cd2d430c65b438ec25958662ffc35fd18fa6a1793c2eb31a40575555f933acceeb8a638f5938f601e606d6a56449dbb9b20204cceb71ac
║  8bd4320753a65b0aae6aaf339ed251de60734080e024082143c522483fbfb159c779a95324cdb1ffc05ea6ebbab18c52758c3d4ef234927d7de98be838c03a61
║  3e1359216d249930bc5397c30e5ad5cc34ecd5f3e31b1d7ba0e93f70aa5fda33d257dc6d36dd9b2948da05ffde8de7a942f9124dad9a8281c8a56f1bc7b2d192
║  5f4935ca7bce08e77be09a9b835e5ba1b3c3ef22e3c5ec0b84af8826dd56118f46a9efbd3c36e9638c7ded0e4c4b4a32d2b1feeb4c4265f49d59101aae9028e7
║  cab72392d7fd779fc9ae911e1ad57e5c2a418c73a586601b8a83b138a331fb1de6e359665297d6f73b2f1daa3518ec54e3957156d0b48da0710629e406bf6148
║  1972f4537101da1c7c631b7e94899e9e3e2c9a0b5709b6daec79a29a063fdaaf647eef7583cf1e1cd063b89dabd7c4b56c7900d2fcd10f58b57c7a330ec0702b
║  9f37c00a4702c6a401bd1eb84eb48053b734418b27a86abde3383d486b09c580d7ff671fd7292224100c50389704e6c0bd2ca72cc501988415f772d4fc76e398
║  da924943f7b4e49a1367b3a1d5f7ff8f959db21d81a918d3a97774040b1adfca664a3f92fb4cb510815551d7f445aa0987b1448a98011a38941e6a0abd315cda
║  c9554f28c9d526bac20b9a1f1e70707c80fbc92c4622aea61f94e1842def12212f5086287faaec1eba4bb7d8a839b1fd5b4cb248b992e7cbb0a70d4055a7d7e6
║  6edc5fc89e11b728aa2bcd5879da97c6dedf5e3b8f8783790d68a6c6f762fb494ff91bda8bc52ed77945d4b13993409925ca54f3f9dce204a71c5478ad7e01cd
║  95e84c94ddf5e4b1403468442a562ced2753f95bc4ff67826cf18c66c5d6b40063e55a079b593c7046ca939faf9eba99eb5128c8af89c8dce5b46e39d367beb1
║  ff49aa40b483ff6bcf41de09e254696848f6e257cd6bec2c6b9b2703bacf65fe8ebf6d759cf25fc9c635c21729157caa1ca82e4b0a1e4f4e4454e1e41f39224a
║  4bb064a59e02981d1a689969550a564319244a358fbbed6473d8e49be288affeea74ab2b16ed5e2504298e5c738bf7a95026abd677741cc17fe63cc313a37dc2
║  b795bda5daf6b02e3fe1ba663eaa2ad7caa23456595fa8aeead65228a49e68c638a9e07f43f8b7f11301e836dc1bf19516bcd4ba7f92a3d0d36219f7a7d74ecd
║  2e5ba42f7eb3d1f925a29fdb82eafdf33b5a757d4e40b9785848df40e73eeab11be4bd647a87ec102baf0f93a88d8c69348938c60a45f801c9264bb5270729da
║  59973a7261ca5e714c39660406bb6c4d39de46c0b130184dfa24d2d6dfe2ebcc791ef37807068a8244111ff91a45c889dc2d0e481d4f204a7c839a9cc1584375
║  dd47c6508b2847d5fb24b2ca2c06bdeb69e23aae45d0e9c8b2e729eda1a00e89ad9627f04dcae70172b90249270ebf94e77df7d025bfc0d4c25bf3ad32fab44a
║  7bfcd7152096a4891ff6e62eaefd85fd491977e1055b3990e9cf0efd5cd06ad33a9aea66d50006b8e0990b141714fc079aa12f2ee254dd2db6ea32cd4c7e21cd
║  7ce06a14f52e1767c41b0b03842d9345e6980ed2725b207b3da29eb9977ca1c3e8a192fe522a855c7ecab151fd381f52034d6e0e2c40867c366b0817b6230c90
║  1aa34408a78f3c97031984cdec46d0bdb03375f5de358c5d21cef6a6fb03dad02b985d6e63ddaf7b52cbd11c73287ca112c0d302fa64928893c84b6184e2a931
║  8b9240854726778163334643f5b9f44a2c660ee53435cfb3206f688b4132d90b1bc92dd32ead48e1ca6e90475c1d67896df6a6923013ba5be176d82f3f3e22c0
║  0e36e8d425e01170a9b0fb963463b263490f67e9a98bcbab5f590e376340c4c44deaf2622383831f678603efbffce45e27e60b04e960abc0e06d7c45230da018
║  6d3cb4097ae66e8f32296b41324234ef4f93f18c4a17589243e0ebf5719528a7187dde9438216b379037a7a56fcfca0fe4bd953b62d2fbc90bb3142d0504b9dd
║  159ec77070f644ec76faa9dc8ad7ed710ceae11d53dab3db1ec7db37ec0a36c2ab2db2c197a541027efdf897b1dc11d0bf61edfcfb16dd0a754ac43880681b21
║  88664cc8cc46bc44395a6d19411bbe8c467b5a33e519e5e11f7d3583bb0d6f7dd2d95a38a9f8779312a476af082143988b4f352b506ce5d3cda34cfea5aa793c
║  a942440b88a3f1543c229da689b61b09b4aac21afb0564b304553ad1dce9c55085f2cefb6d8e0772ef549b4b39fd7cfa1070785a187eea6acb8951e5c94454a8
║  5d03967b0443fc5462bfd60822147d23e09f14bccb6c15ddbb589e687c30444d0cf20aa34f2aec289b337a8bca6245365d7fbd50a8b4f0972ce3f8305de25a76
║  0672247184d7273c12b1f22c91b387408367bd2931d47600a3c8e4bc560d8b5d7f55680521d8fba2b0899cf7e423b8039766332837e7565ec8d9aa13bec977b4
║  e388d5ec064e4591906c4d720e2b8cbc5c39d0cf9c3c97577e45787b58e2a3bc6330f6b4df443f16b635de39c2366b4f4547cee8435fa0a9c9d9cba3ef7ab26b
║  1f980edcc381381a8aac2ab113e21843205cec24ef4ac2ea2af2d958252859f0163ae578ad08245081d11e9f1a214ac85b3c284a5a6e5f4f5063f2a1aa99e43d
║  14959388a7d8d53e8967ee720401575ec6513b15f68f4faf888ffc7b15b316c3c43645a78f1cf2e1b1c33cc2e19dfd25cd8cd28fb9273ab4775a8c8eeffa3711
║  c0bad81bfed8b5d3af4cbf930296fdd55f7921cbc814e34c9909f345961ae605e01ded19f6c1583775fd9c13b9ac3ae1347d1032e4317bd6f7344363dbdca6f0
║  d4a514da88d44e6d03e73dd38077fe6057c62b11366d9d7ba5f6b4711f5f4b136cb7029901c07a2b1ba05707dd6cd4e2b4b629920d429135259d87433068f9bb
║  9438e8c8519b239796c1343aca894e51fddef924a1853624485de8885b2db25fbe9224c76ec13399187b2bf3238e2a87d5c17d0fa10237449a305607a69b0a5f
║  09248dfe82794042f97c24fe73f418d113ed4d22e8b7a38f499dca1aceff53dcb79c0ef6b9073634c4bd2f37b9c696910eb34571a01750661a441e58028a12f4
║  0da95b1390299c5793542373cc3aceb2a578798d9bc0420b2515b3fa108e467ba998a28ee4670ed9bb09b7fc417f6d53706680e9a1d1f7f4c8d4e5fb91d5fd5b
║  8adc3cae48d432d5f2b6b3186609c2e4200320ba0f2b7143d3107f2f0b306e8676f0bfd4aef737ec581215e90e6941dacf083371083cf4a00e4c3eb825174c0c
║  37f8876826267b69df62cf24b004edcb83a311e73bd2ad1e2352815d29e4a96c4ea37a4b0901fbbb320cd4c721733e7fc786adff3c0fa85f02c356950523223b
║  de898a24bc7b466b7c034124287ef08f37c786f0f47d1422d036abaa634e27f34531a8835454e80b6dbf34a6f7c3a5f3786590267440527277499f43aec4fec5
║  9c2c14f9532ae3141b189095cff981cfd1a7832d669b1fd802b27ed93128fc26c8f64ed3ccc407fdf061606b6c7b223b39913dc555ad8d2bb142df9b6df841af
║  c995a1b9d582a52e9604631f7eb9cd5c9805d3b6f17532509444f5c871794da7b0d37c0f18263553488942ddf94586e7d47fa61a5f55d30b6eeb1db7af919363
║  02318dbb0f15d835126d991eab734eb6e6fa145a3c4f53c276c067cfeeb818e38a64d1e30f40096513c0652a58022f6c4bde77b39c3dc35c6c9a221050a10e76
║  cd38b30cb55d7bf390df3c3210ad177df14d44d1b5f49dab5b12bd275e576e2ad15341b1ed34168d65c864653ffa9a08f516d9648eedd5b53e6742d93053a15d
║  20dea2f51f80ab92d6f95fb69082062af699437f2639590cd6d27a0f62177b48d861a454688b6df8fd46f6ece257bb554a42f5152f73a8d34b667781b752ce52
║  9bb0a7f42a34d5cce19440c1c2d5807d3a3511adbeac0f7de4fa86d6d9e1e6e9a1a9dd1b6d103e566e4fe53cfa158a141557c0aba5e0197bd2ba1684caab95df
║  3599b4fc23475a67717f89969aa8afc12a8389d3e0516f8697a5acc10d12188eb9f9042a3b5287a4a5a7c5caeb4e61838cb20a38414f799ba8b7000000000000
║  00000000000000000000000410151c222d323a
╚═══ 1 ═══╝
*/
