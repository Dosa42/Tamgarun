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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  50555e6852cb1993d013e1df02749348c57dfdb156b70d823d345bac737d5556a495b220e31483653690a3fd91e1dbddf3d4df54408dca244f3b0f4f4aca4e03
║
║  d52538313d4786cb32409aa788356d09368d7d0994c587d21dcc79520d327c440cac57f9bcbba42beb26e08a283950456375033fd642fcd92a10d631b259d5f7
║  8bb7bc4476fe7279de40c2d75b269c5ec8727ba7e96ddb72eef70a9cfe65aef0c8cf666b7a1aa9c8a57d745084ff3369ebb0b3b32dc465f85c1301766ff74ac3
║  6475e5b02a97f1cd60210d6a4dcfd092600182110cc035c2e77afbfd4c7849fe55b3c7192b9958b0929b41842305a730d3dd31a0558ff7bd4ca1764577d92f30
║  13e9f9385c9f6a9850e44fefd65448299261a7350485c7d2862970ba14b2789a50da36f1df4021e363d95981d0fdb3aed04a2473622f0cbe3a481a1df32c83d1
║  6774b2a41730c114d8e14fe55654ead48bc614a796e76abc4ee09106c7662d6c006e2a0917d0263ed138b7579e9a927144f16c9f82d358c13a610623f40763b4
║  2a5995f08b6b7287e6b9186f925f74dec00e6e5ab40ab8864b9b6cfb0c55d9af22f296874b304249b7e75abd299f370a5fdc6ec5c36fc320fdfe61d625a38226
║  4aa3a2e09222322525ca6b8fdc2457dab8f37a5ad91b9913418a9c4f5adff2a10a31d148d8d632ad42a950a2fe87bc9ca701749a0a9296c7fdedfa1762b923a8
║  d4f20073a188d32ef60c8d24deb8df472a4f917aa2bcba6eea02682069ec9ef77eb3590ac50a7cd8b355b1e77b8ce93a631f2ae613fd33768bc8d5cc3161238d
║  b990fc9f1382c32abc608855a0af4845edf542f938b2c13298e282633b767f9eb704881916444796a2794bc738fcdea7e6af53a9cd091758d1df62fff6f8a2a0
║  f3a0ca95e179e456d71864b11db0158ee6dbb09d99fefd7340aa0c49e2ccefab3a08c68968d1a4dcc22563f75d290ec48765f743be8c274e4f9579229616d9db
║  769da1cd91d832b1a7f10b9ff69710a71a4c82054fdb19553bcac9f5a4c0274b766bad3a5ad2fa8b3d22ddf36eea302ad23bd6141aba92702762e07469f1fa78
║  a60ea39b08b411153d7b1b77f1eaf391dc5f1802710a3b52b1f3bb33e7d7b2f04d09871127aaee627bab1962a35d18d1985b3d04701d983460f658935d43344a
║  9ae1f211e7cc04335d2605ed87007c2820fff78b87c00c27479bce04119a50d1c7de7d7bb213a2416e00977ceab57a090c3901ccc509e8b2d5837b7f5cc0d416
║  cf95d1132df7ac01ce0e8f82bf9ed5967addee8792b63b1d18b0f6fe3d575f57c7a3405f7df97dc0c4c2a59b034da220caeacf92677ed909863059bc48fc0f05
║  18a10f5235e9fac92a9492324864844b5b1c9b67d5a3b9f54abd5ae32c8f2832e7ff8ebce0ce595bb41f07ca3b3aa5ae218c47245fc38e1b72e68be8ba144f60
║  8035187c26d2d1b97019aea4504658fa7f83d62e0efa2a3c5dd3a3ce16d6c82cc7700e7220186b6c7373c2e5db4f2e4814a65e005eefa6f16770f7d7ab0ef168
║  4b35a9e76d0acfc447fdd06e7ffea6e75a6e56192e39efb1eb4bb55390d4f8e2ef21502695e5e17bf594dd3f9372ceb86a539ced004a3eaddd8f96187d3c3908
║  38e5b573a261c768834a8a3406f441b9f75a391cad6566e40933c2e9048443a977a3e0e6c39fb110f6f6f3aab45a47e7f6f40c692a91ce6db9d26e0890c49a29
║  09483e48c57017d42e352293c0a67d577c6f912d4363c650f1d7661a6f1f00a7c9cc9a7928dfd7e8ffcdf564f3ce1ac1a7f79e1a0075420e39f71bd119aa167d
║  07d3df30fca87d664cb48e6ceaa1042f533e1766759a79567e53a59fc4577fea0bc15e2c426203f96a437345108e583279e7d8a5b8941addb256088d7a6a450f
║  63d74491d4c8147e0e3ae6285bec72579b139f9fab6fe592fa1e5eccd068640c03e6919f3df7536d56fbdac2e93b78d58217ef856460144091955d5b326d1f59
║  730c881e4024a07ff360a38e668269dcde69d7802e97c789866079fcc7559e88af3da8ebe090fa2d6928ff3836d16bfd8b48233c95d94e01074dc2b85bf3b8ec
║  64b799f4141cefc1b6ae49ccf6faf9e901b9c8fef76658e752cfbb35b4e87ea32c68835be1af2905ff63dad5c522ef915e0d286fb0e07f5e0b2d5df79666d1a6
║  7264aa5439a1a1167ca4beae1b2787a2d7602f7985f6f1e64b611a8cb7e565db47e664790ad42d13fa6186f012317cbb0b784ad5168bad8897e2dc6c2e77580c
║  f9d37589f5d4493f038f411acc4c914d7d39c9140377a4850170bed1c690743b96862c6a0844bf674278b061f682239042afd06eef06a06aab50c533b97ca362
║  8edb73da7f5c40121fbae2d0e01697ef7ec56199ed9dc5aff776fb04d5ada4eadef1b33056ff88d6c107a4b49c2d76949a268a6c9bcc377112f0c5ac9dfbbdb4
║  45752dfa535b51de2a4888d2e72d8e5262a29d2285ee600e9050345ee8b9bdddcac01e4606f4f07af5b6d3829ff06446efdd07d8f00a33c7f31404f1b885ffbe
║  07746436aa669202e81b164fa4f7c6325694b5bcffa0e8f74c7ff5c3b63a102bb19978866e6731a5fbd67a31cf746392b9fcf981000c46d3bcb43e4e2b269456
║  2b21564473f879ee1c3fb7da3dae270a46b87373c70807749e3b47abf4b606c68b67fc8fe7be6c2360af69aa490c29809f9acfca62adaa2d57c6c8e23df18d43
║  a917d4bae6ebd93ab8c1a2713a6d3fcc70acbd6ecff52f1018652ea334bd5518bdf6fda19cc84390cdfcebbbc860720d5f07fdba422e6710e52325c61ed99975
║  07c6e926bb854887ad2def426b6fdebdd2e4a82599ba951d73fe86476b5ee620ad1777561a353c9080fb081fb3aea62de75a03a2deeab4f2394942d504cc1405
║  a7ff4d337174200f773fc965148611fc1d263fce37aad7ddd0538c1be0a23dff05926abc3cecb95543a994a100d15d9fefe67303c554d342dea0435a67582e57
║  fd22d66a24c04363dba0621c4d25f203922bec063132458c31b23b406b5b6dfd0f5e9bc7902254acff44152ae35eaae20801763e7368a5399cb922e24821b3e0
║  702780316e79dde157678081def3863ec9b8fb0374e1f8630dadf74295663457cf13d3d8a8549125bd48c9dcc7f8f92ac031ab59f8e536a76c5997d3258408af
║  c9fb18175eb7e852f733ad45f369180e4bbc57bc819b7ff842d1a13bbbc23975c73925ad5fcc3972bae933df05ff2d9f0c5d0051a479a73627e8efa3583a5577
║  538e02eafc277c2a257fe13754a5f8c272719543e7a7d35f74365ea9b0c7fc7ddef821b6bc217a271bc0aea921c16ef778ff959bf082fbdec8c6382843e797cb
║  f37e8925aa87065a5cb59fda3d6c00d32cfa1976262e68ce1f3b38385dc213b7b4689635832803cf3cb5fc6ee8890d3414da150b6863e461b8a7f84ebec55192
║  00ac46a2010cbbb694e28cf6ea49b08c95a3f8c5b7fb1a46f499e24fa9ab4af6edac30e7104db40007cacbafb3a33513748c68f9cd072b2d0910a12fe1dbc238
║  f201d83cb4d7552bdffef32b0eac43a2587bf238725c7007a5c6a975bbe9be393b4fd9adc244ef60c2e74e5c77c32223bd9fa48a4b1228cdad5516af3e4dfc52
║  5691c5a8660a11432b9e00e736dc5c2d4ed3f19f05191cc2313d9d04b6e07622c4d279a4b7e260a313038ca11d5b84a552e88828e447a10c6c4e12c79737b0af
║  8373475fc333e7150239afa22da96e590a65754ac741acd2ffb0f678ed9db9c2f33be3a242d93676407a203de9fc1f07500d7844c035a7d179ae57adb1caac75
║  796227396bc65c4a175beede257bef91ec28217e88ff23937a0f7dd051739717e161f764a9239a6088c7594f5362d89c71e6ee049c5bde45c7361619c67f2da1
║  b163c568ba435b00f165cc061f5658bc551e68b9ae1848c4038942c45c9848aa7a1f62ee9ec4c6cea2eae858216fbfd92e17607bffd84ce9680e9bb66513e65c
║  52c22e234bdfbca79d765a1dc9f532cc66c0622bf11d2e9f72acfff7600d5e48bb0ed8175a54c29c6e187207186a6bfabd3c216a0333a97b91a156a03ad9aa10
║  c597bbe96795adabe07b65910944dba40f3e5281164b62c6d3a7a2642dd0aa63a66f746ca0a603c7306f56b938367c81880ce2c1e6c9705ced7faa6a2c1e5e51
║  4ada32090636227cf2519092cdecce9f952037ff7842937d5c4503077558439a2cddf10c932f73e9a8d4424c5884d204703b12f373c299d22dcdabb0a23a7248
║  ce44e2b5cac0a8c0a117fd179dbe610c19dbc7435fb1d8a567829efcdfd6a943b3aeabc84a4eb045d0ac1eeba5ba1b75e90b660d46781c7b9fb9ae408b022405
║  0b7f5823f09e0f874600ae986cdcb8dbd84b5c5b7c12d9d58a7b70e115cf2fe049bee5957fa88ea60a4df6e353a9cb9bfee5e68f6d874b147b22cf5fb8cf9a42
║  87bb0decf485dc0900763fdc420e3973d816924e19788460bc7ed2a56bdd0373cc2b48aefcac72109b0cac6abff3b666c68058bf1d75afab7ab5eb13286a9ab3
║  37b20cf586be19cfc16a8899651990598ba1c08065d97dd92db35a7a679e507f3e0a086f66e52c9f904c3e4933a5c43577e6005780a2dcea354127ef2bf2a0af
║  2390d26ba1965db4d6dbfa145ea66cad3250d2af2fa67e5ac7d3d4f539c895454980cf088723ca2abb3c9800365158da423c59f408d5060104a502d369a9ffd5
║  5948a510c3c3acb1c3a5ee5af0749527fb71d3c6e668e18b4b8fdaad2384e63d4d74a08921140aaf481d196da9e60fc1841e628c58a49108ff7705419367e0ec
║  2c51ec7199c6ca19f648db3ce65337aa76c4c8328ebc40dff1897e70277dc529c61ffc7d4c07c445cb9fcc89a5051faee1169a079e638a55f4717285c8fc75de
║  11a92e425ecb3b8b2e5c3f2cb1825c5ecf88277615cf3db78220b2965c834df60f6b519acef4676bd89fb6c221cb0bf3d2b91d172924944bd61aada84fbdc527
║  b23cf13a8dceb022518f5d2859489a2b543ead1e24b834b260afbeec7ceee871530ebc138757a5a270d7057bb65ec25dee5708cf8ff3fc4e1b166fffc261c28f
║  ec64c79257f4c0e356149536d5db405ee2102ecf45e93da9d8d734b644cb71d40b1f716797c31e96f9e9c4c8035b25f4ad5022ff96a5168f6517cad1d503a7d6
║  8d942459215c1b3dfa159d9c91510f7a7c1348824d508d57057382716997436f6f13bf0dc279260270cd34b65db70895e3a34d52771f52d1168e6b919842155d
║  70047708aff8c52d34d344f93c8e7bf4c6e530ab48fcb43af34f56467f1541852a917475d913ae6b11a2cc9c79c8f79562bd883baf762ee3c78f42e6834850ac
║  c03773365d992a6471c6d6f06dd798994087575286d20e4cd231787e8b3203b5ce7fb4d8a3278287126e3a3bf5d33f37dd47917d213816304bdb45f75327608a
║  87b075c265dd596ee10e0c698e63c85fa4e91e717c817df481b3bd52444dd1f8459e9c9f8f1214ed69b91502f6764addbdee3a9f12a03353970704f6de1fb75c
║  53b8f510a500107afed3d362294accbb5d886bfb17a15550f6d84cc3da89be3cd5d612561720db5df85e5519bced6aa167d93ccadff1764dac291caf4866661c
║  6e5c2d4eb7baa7e840701e8fbbb12b33e30526accbe728d3f162fc1e4bd002f5caff90ae0047de0673f787e2c73ca67245fb7d819f8e8a9b9ad90e0169b5f44a
║  e82ddae73bef11e6ffc81924b2e009ff7f494c53dc600deefa133ac3be6733fbe7f87f0292bbca9c40f798c101990e906384e6776b3618583d92603a2d0c2cdd
║  13a994e912527a2efe9683c2342ffe43866893f85998ccea3891ba5cf40251995af5b6fb8313fd310cbce2471d5dd9491f02c537845f5e671eebfd71fe4b1ee3
║  a5e19861408706f2936e953cd1d3a8b897ac668e19d8d10cedd05bb7779e1699e0ede8f2c71630316254aaa5670b8eb8e1a5ee8e2c5b402495784ef7de4cf085
║  36fe3c3ebe3e2d3357667ccca82d08ce1075ddd8523241453204cd116aae52d6edf55199c2d0bf882cf74cfbadf0505fd2e74e04d95f0717c38bfdc152d34689
║  5a11ab562a14eb98a8540126b20c6eb4c8aa77166fc7d5d94a75ea29760f606564e9c201ad0f20809acd0739aaaaca829e3d6c2d11c3931f4e38b8aa1523a797
║  4480adf99dba626db4c3cf52b1594017d5877ba0c8dd63ee1bfd70f997e41f0ca330662d269af9b0a789731241adc0103322d96c6d94018b7333b1824958e592
║  9f98885ce769eb6091af768d1f619bd0978b6ca056abe8d3f88e46d782e0ecb58b9bfbf63cc2f1528ee70b1fa086d991a65b83f1a6b564dad2294edd10338a31
║  cedc3a6cd29666b9f334f2dbc823f2df1ca66d4d824df577e94960a1cb8eb39db1946ea3ab793296b36a6fecf45272a4e63d09691341a940d4d33eb3bc169bf7
║  6870473fe2cee7c8e6c9f7cd3284e68111770e608df12c1fe71aaf627749e04ca4ab41f0eb9de693dc7fa9cd7099ecd3d183d8e420b63871afd856329b6a6f3b
║  0e212a44cd2242539bd4f708519cbddeefff3a5485c3eaf1f303013a9cbfc108102534373f5ba5c3ebecf70413345de8f9000000000000000000000000000000
║  0000000000000000000000050b12191a1f2b31
╚═══ 1 ═══╝
*/
