/*
UAGL ─ expr.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Expression codegen — a faithful port of `_operand_aarch64_type`,
//! `_emit_struct_base_addr`, and the large `emit_load_value` dispatcher.
//!
//! `state` is modeled as `Option<&FuncState>` throughout (see the doc
//! comment on `FuncState::label_counter` for why a shared reference
//! suffices even though `emit_call` bumps a counter deep in this call
//! graph).

use crate::call::emit_call;
use crate::func_state::FuncState;
use crate::helpers::{
    aarch64_addsub_imm_lines, drop_first_last_char, has_top_level, split_binop, strip_outer_parens,
};
use crate::tables::GLOBAL_TABLE;
use crate::types::{elem_log2, field_offset, field_type, struct_field_elem_stride};
use once_cell::sync::Lazy;
use regex::Regex;

fn re(pat: &str) -> Regex {
    Regex::new(pat).unwrap_or_else(|e| panic!("bad regex {pat:?}: {e}"))
}

/// Best-effort type inference for an operand string. Recognises
/// params/locals via the function state, globals via `GLOBAL_TABLE`, and
/// array subscripts (returning the element type). Falls back to UINT64.
pub fn operand_aarch64_type(operand: &str, state: Option<&FuncState>) -> String {
    let mut operand = operand.trim().to_string();

    loop {
        if !(operand.starts_with('(') && operand.ends_with(')')) {
            break;
        }
        if !has_top_level(&drop_first_last_char(&operand), ' ') {
            break;
        }
        let stripped = strip_outer_parens(&operand);
        if stripped == operand {
            break;
        }
        operand = stripped;
    }

    if let Some(st) = state {
        for (pname, ptype) in &st.params {
            if pname == &operand {
                return ptype.clone();
            }
        }
        if st.offset_of(&operand).is_some() {
            return st.type_of(&operand);
        }
    }

    // Bug #44: struct field subscript: obj ─ △ field[idx] — element type
    // from the field's type.
    static FIELD_SUBSCRIPT_RE: Lazy<Regex> =
        Lazy::new(|| re(r"^(\w+)\s*─\s*△\s*(\w+)\s*\[[^\]]+\]$"));
    if let Some(caps) = FIELD_SUBSCRIPT_RE.captures(&operand) {
        let obj = &caps[1];
        let field = &caps[2];
        let mut obj_t: Option<String> = None;
        if let Some(st) = state {
            for (pname, ptype) in &st.params {
                if pname == obj {
                    obj_t = Some(ptype.trim_start_matches('@').to_string());
                    break;
                }
            }
            if obj_t.is_none() && st.offset_of(obj).is_some() {
                obj_t = Some(st.type_of(obj).trim_start_matches('@').to_string());
            }
        }
        if obj_t.is_none() {
            if let Some(t) = GLOBAL_TABLE.lock().unwrap().get(obj) {
                obj_t = Some(t.trim_start_matches('@').to_string());
            }
        }
        if let Some(ot) = &obj_t {
            if !ot.is_empty() {
                let (elem, _log2) = struct_field_elem_stride(ot, field, "INT32");
                return elem;
            }
        }
    }

    // Struct field (no subscript): obj ─ △ field
    static FIELD_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*─\s*△\s*(\w+)$"));
    if let Some(caps) = FIELD_RE.captures(&operand) {
        let obj = &caps[1];
        let field = &caps[2];
        let mut obj_t: Option<String> = None;
        if let Some(st) = state {
            for (pname, ptype) in &st.params {
                if pname == obj {
                    obj_t = Some(ptype.trim_start_matches('@').to_string());
                    break;
                }
            }
            if obj_t.is_none() && st.offset_of(obj).is_some() {
                obj_t = Some(st.type_of(obj).trim_start_matches('@').to_string());
            }
        }
        if let Some(ot) = &obj_t {
            if !ot.is_empty() {
                let ftype = field_type(ot, field);
                if !ftype.is_empty() {
                    return ftype.split('[').next().unwrap_or("").to_string();
                }
            }
        }
    }

    // Array subscript: return element type (decays @T or T[N] to T).
    static ARR_SUB_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\[([^\]]+)\]$"));
    if let Some(caps) = ARR_SUB_RE.captures(&operand) {
        let arr = &caps[1];
        let mut arr_t: Option<String> = None;
        if let Some(st) = state {
            if st.offset_of(arr).is_some() {
                arr_t = Some(st.type_of(arr));
            }
        }
        if arr_t.is_none() {
            arr_t = GLOBAL_TABLE.lock().unwrap().get(arr).cloned();
        }
        if let Some(at) = &arr_t {
            if !at.is_empty() {
                let at = at.trim();
                if let Some(stripped) = at.strip_prefix('@') {
                    return stripped.to_string();
                }
                if let Some(idx) = at.find('[') {
                    return at[..idx].to_string();
                }
                return at.to_string();
            }
        }
    }

    // Bare global symbol.
    static BARE_SYMBOL_RE: Lazy<Regex> = Lazy::new(|| re(r"^[A-Za-z_]\w*$"));
    if BARE_SYMBOL_RE.is_match(&operand) {
        if let Some(t) = GLOBAL_TABLE.lock().unwrap().get(&operand) {
            return t.clone();
        }
    }

    "UINT64".to_string()
}

/// Put the address of `name` (a local struct/array, global struct/array,
/// or pointer param) into `reg`. For a pointer param, the spill slot
/// already holds the pointer value we want; for an inline struct/array
/// local we materialise the address as `X29 + offset`; for a non-pointer
/// global we materialise via `ADRP + ADD :lo12:` (not `LDR`, which would
/// dereference).
pub fn emit_struct_base_addr(
    name: &str,
    declared_type: &str,
    reg: &str,
    state: Option<&FuncState>,
    out: &mut Vec<String>,
) {
    let is_pointer = declared_type.starts_with('@') || declared_type == "PTR";
    let off = state.and_then(|st| st.offset_of(name));
    if let Some(off) = off {
        if !is_pointer {
            for ln in aarch64_addsub_imm_lines("ADD", reg, "X29", off, &format!("// &{}", name)) {
                out.push(ln);
            }
            return;
        }
    }
    // Bug #42: non-pointer global (struct/array buffer) — materialise its
    // address, don't dereference.
    if !is_pointer && GLOBAL_TABLE.lock().unwrap().contains_key(name) {
        out.push(format!("\tADRP\t{}, {}", reg, name));
        out.push(format!("\tADD\t{}, {}, :lo12:{}\t// &{} (global)", reg, reg, name, name));
        return;
    }
    emit_load_value(name, reg, state, out, "UINT64");
}

/// Parse a UAGL integer literal's numeric portion (already validated by
/// the caller's regex to be `0x[0-9a-fA-F]+`, `0b[01]+`, or `\d+`) the way
/// Python's `int(s, 0)` would, INCLUDING its rejection of an ambiguous
/// leading zero on a plain decimal literal (e.g. `"007"`), which in the
/// original raises an uncaught `ValueError` that crashes the whole
/// compile. We panic in that same spot for the same reason: this is not a
/// "fall through to a comment" situation in the original, it is a hard
/// stop, and silently doing something different would hide a malformed
/// literal instead of surfacing it.
fn parse_base0_int(s: &str) -> i128 {
    crate::helpers::try_parse_base0(s).unwrap_or_else(|| {
        panic!(
            "invalid literal for int() with base 0: '{s}' — the original Python \
             raises an uncaught ValueError at this exact spot (unlike most other \
             int(val, 0) call sites in the file, this one has no try/except), so \
             this panic mirrors a genuine upstream crash rather than introducing \
             a new failure mode."
        )
    })
}

/// Render an f64 roughly the way Python's `str()`/f-string formatting
/// would for the `// float {f} lo` diagnostic comment: unlike Rust's
/// `Display`, Python always shows at least one fractional digit for a
/// float value (`100.0`, not `100`). This only affects a comment's text,
/// never the emitted opcov des, so exactness beyond this is not pursued
/// (this codebase does not currently use float literals per Bug #6).
fn py_float_str(f: f64) -> String {
    if f.is_nan() {
        return "nan".to_string();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf" } else { "-inf" }.to_string();
    }
    let s = format!("{}", f);
    if !s.contains('.') && !s.contains('e') && !s.contains('E') {
        format!("{}.0", s)
    } else {
        s
    }
}

/// Emit instruction(s) to load a value into a register. Faithful port of
/// `emit_load_value`; branch numbering in the comments mirrors the
/// original's own (including its incidental duplicate "7." label and a
/// "8. Function call result" branch that is reachable in the original only
/// when branch 6b's identical regex already would have matched — i.e. it
/// is dead code there too, and kept here purely for structural parity).
pub fn emit_load_value(
    val: &str,
    reg: &str,
    state: Option<&FuncState>,
    out: &mut Vec<String>,
    result_type: &str,
) {
    let val = val.trim().trim_end_matches('◇').trim().to_string();
    if val.is_empty() {
        out.push(format!("\tMOV\t{}, XZR", reg));
        return;
    }

    // 1. Immediate integer (decimal, hex 0x..., binary 0b...).
    static INT_RE: Lazy<Regex> = Lazy::new(|| re(r"^(-?)(0x[0-9a-fA-F]+|0b[01]+|\d+)$"));
    if let Some(caps) = INT_RE.captures(&val) {
        let mut n = parse_base0_int(&caps[2]);
        if &caps[1] == "-" {
            n = -n;
        }
        if n == 0 {
            out.push(format!("\tMOV\t{}, XZR", reg));
        } else if (0..=0xFFFFi128).contains(&n) {
            out.push(format!("\tMOV\t{}, #{}", reg, n));
        } else if (-0x8000i128..0).contains(&n) {
            let compl = (!n) & 0xFFFF;
            out.push(format!("\tMOVN\t{}, #{}", reg, compl));
        } else {
            let bits = (n as i64) as u64;
            out.push(format!("\tMOVZ\t{}, #{}", reg, bits & 0xFFFF));
            if (bits >> 16) & 0xFFFF != 0 {
                out.push(format!("\tMOVK\t{}, #{}, LSL #16", reg, (bits >> 16) & 0xFFFF));
            }
            if n > 0xFFFFFFFFi128 && (bits >> 32) & 0xFFFF != 0 {
                out.push(format!("\tMOVK\t{}, #{}, LSL #32", reg, (bits >> 32) & 0xFFFF));
            }
            if n > 0xFFFFFFFFFFFFi128 && (bits >> 48) & 0xFFFF != 0 {
                out.push(format!("\tMOVK\t{}, #{}, LSL #48", reg, (bits >> 48) & 0xFFFF));
            }
        }
        return;
    }

    // 2. Named zero/null/bool.
    if val == "0" || val == "NULL" || val == "false" || val == "VOID" {
        out.push(format!("\tMOV\t{}, XZR", reg));
        return;
    }
    if val == "1" || val == "true" {
        out.push(format!("\tMOV\t{}, #1", reg));
        return;
    }

    // 3. UAGL ─ ─ (add/increment): "a ─ ─ b" means a + b.
    static INCR_RE: Lazy<Regex> = Lazy::new(|| re(r"^(.+?)\s*─\s*─\s*(.+)$"));
    if let Some(caps) = INCR_RE.captures(&val) {
        let lhs_e = caps[1].trim().to_string();
        let rhs_e = caps[2].trim().to_string();
        let lhs_t = operand_aarch64_type(&lhs_e, state);
        emit_load_value(&lhs_e, "X9", state, out, &lhs_t);
        out.push("\tSTR\tX9, [SP, #-16]!".to_string());
        let rhs_t = operand_aarch64_type(&rhs_e, state);
        emit_load_value(&rhs_e, "X10", state, out, &rhs_t);
        out.push("\tLDR\tX9, [SP], #16".to_string());
        out.push(format!("\tADD\t{}, X9, X10", reg));
        return;
    }

    // 4. Outer parens — strip and recurse.
    if val.starts_with('(') && val.ends_with(')') {
        let stripped = strip_outer_parens(&val);
        if stripped != val {
            emit_load_value(&stripped, reg, state, out, result_type);
            return;
        }
    }

    // 5. Array subscript: arr[idx_expr] (idx_expr can be any expression).
    static ARR_SUB_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\[([^\]]+)\]$"));
    if let Some(caps) = ARR_SUB_RE.captures(&val) {
        let arr_name = caps[1].to_string();
        let idx_expr = caps[2].trim().to_string();
        // Special-case `mem[addr]` — raw byte-address dereference for MMIO.
        if arr_name == "mem" {
            emit_load_value(&idx_expr, "X10", state, out, "UINT64");
            let wreg = if let Some(rest) = reg.strip_prefix('X') {
                format!("W{}", rest)
            } else {
                reg.to_string()
            };
            out.push(format!("\tLDR\t{}, [X10]\t// mem[addr] MMIO read 32-bit", wreg));
            return;
        }
        emit_load_value(&idx_expr, "X10", state, out, "UINT64");
        let off = state.and_then(|st| st.offset_of(&arr_name));
        if let Some(off) = off {
            let arr_type = state.unwrap().type_of(&arr_name);
            if arr_type.starts_with('@') || arr_type == "PTR" {
                out.push(format!("\tLDR\tX11, [X29, #{}]\t// load ptr {}", off, arr_name));
            } else {
                for ln in aarch64_addsub_imm_lines("ADD", "X11", "X29", off, "") {
                    out.push(ln);
                }
            }
        } else {
            out.push(format!("\tADRP\tX11, {}", arr_name));
            out.push(format!("\tADD\tX11, X11, :lo12:{}", arr_name));
        }
        let elem_t = if off.is_some() {
            let tname = state.unwrap().type_of(&arr_name);
            if let Some(stripped) = tname.strip_prefix('@') {
                stripped.to_string()
            } else if let Some(idx) = tname.find('[') {
                tname[..idx].to_string()
            } else {
                tname
            }
        } else {
            crate::types::global_array_elem_stride(&arr_name, "INT32").0
        };
        let wreg = if let Some(rest) = reg.strip_prefix('X') {
            format!("W{}", rest)
        } else {
            reg.to_string()
        };
        match elem_t.as_str() {
            "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => {
                out.push(format!("\tLDRB\t{}, [X11, X10]\t// {}[idx] byte", wreg, arr_name));
            }
            "INT32" | "S32" => {
                out.push(format!("\tLDRSW\t{}, [X11, X10, LSL #2]\t// {}[idx] INT32", reg, arr_name));
            }
            "UINT32" | "U32" => {
                out.push(format!("\tLDR\t{}, [X11, X10, LSL #2]\t// {}[idx] U32", wreg, arr_name));
            }
            _ => {
                out.push(format!("\tLDR\t{}, [X11, X10, LSL #3]\t// {}[idx] 8B", reg, arr_name));
            }
        }
        return;
    }

    // 5b. Unary minus prefix: -expr → load expr, NEG it.
    static PLAIN_INT_RE: Lazy<Regex> = Lazy::new(|| re(r"^-?\d+$"));
    if val.starts_with('-') && !PLAIN_INT_RE.is_match(&val) {
        let inner = val[1..].trim().to_string();
        if !inner.is_empty() {
            emit_load_value(&inner, reg, state, out, result_type);
            out.push(format!("\tNEG\t{}, {}", reg, reg));
            return;
        }
    }

    // 5b'. Bitwise NOT prefix: ~expr → load expr, MVN.
    if let Some(inner) = val.strip_prefix('~') {
        let inner = inner.trim().to_string();
        if !inner.is_empty() {
            emit_load_value(&inner, reg, state, out, result_type);
            out.push(format!("\tMVN\t{}, {}", reg, reg));
            return;
        }
    }

    // 5c. Address-of: &var / &arr[idx] / &obj ─ △ field / &obj ─ △ field[idx].
    if let Some(inner) = val.strip_prefix('&') {
        let inner = inner.trim().to_string();

        static BARE_NAME_RE: Lazy<Regex> = Lazy::new(|| re(r"^\w+$"));
        if BARE_NAME_RE.is_match(&inner) {
            if let Some(off) = state.and_then(|st| st.offset_of(&inner)) {
                for ln in aarch64_addsub_imm_lines("ADD", reg, "X29", off, "") {
                    out.push(ln);
                }
            } else {
                out.push(format!("\tADRP\t{}, {}", reg, inner));
                out.push(format!("\tADD\t{}, {}, :lo12:{}", reg, reg, inner));
            }
            return;
        }

        static ARR_IDX_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\[([^\]]+)\]$"));
        if let Some(caps) = ARR_IDX_RE.captures(&inner) {
            let arr = caps[1].to_string();
            let idx = caps[2].trim().to_string();
            emit_load_value(&idx, "X10", state, out, "UINT64");
            let off = state.and_then(|st| st.offset_of(&arr));
            let elem_t;
            if let Some(off) = off {
                let arr_type = state.unwrap().type_of(&arr);
                if arr_type.starts_with('@') || arr_type == "PTR" {
                    out.push(format!("\tLDR\t{}, [X29, #{}]\t// load ptr {}", reg, off, arr));
                    elem_t = arr_type.strip_prefix('@').unwrap_or("UINT8").to_string();
                } else {
                    for ln in aarch64_addsub_imm_lines("ADD", reg, "X29", off, "") {
                        out.push(ln);
                    }
                    elem_t = if let Some(idx) = arr_type.find('[') {
                        arr_type[..idx].to_string()
                    } else {
                        arr_type
                    };
                }
            } else {
                out.push(format!("\tADRP\t{}, {}", reg, arr));
                out.push(format!("\tADD\t{}, {}, :lo12:{}", reg, reg, arr));
                elem_t = crate::types::global_array_elem_stride(&arr, "INT32").0;
            }
            let log2 = elem_log2(&elem_t);
            if log2 == 0 {
                out.push(format!("\tADD\t{}, {}, X10\t// &{}[idx] byte addr", reg, reg, arr));
            } else {
                out.push(format!(
                    "\tADD\t{}, {}, X10, LSL #{}\t// &{}[idx] {}",
                    reg, reg, log2, arr, elem_t
                ));
            }
            return;
        }

        static FIELD_IDX_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*─\s*△\s*(\w+)\s*\[([^\]]+)\]$"));
        if let Some(caps) = FIELD_IDX_RE.captures(&inner) {
            let obj = caps[1].to_string();
            let field = caps[2].to_string();
            let idx = caps[3].trim().to_string();
            let obj_t = state.map(|st| st.type_of(&obj)).unwrap_or_else(|| "@".to_string());
            let (elem, log2) = struct_field_elem_stride(&obj_t, &field, "INT32");
            let f_off = field_offset(&obj_t, &field);
            emit_struct_base_addr(&obj, &obj_t, reg, state, out);
            if f_off != 0 {
                for ln in aarch64_addsub_imm_lines(
                    "ADD",
                    reg,
                    reg,
                    f_off,
                    &format!("// .{} offset", field),
                ) {
                    out.push(ln);
                }
            }
            emit_load_value(&idx, "X10", state, out, "UINT64");
            out.push(format!(
                "\tADD\t{}, {}, X10, LSL #{}\t// &.{}[idx] {}",
                reg, reg, log2, field, elem
            ));
            return;
        }

        static FIELD_NOIDX_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*─\s*△\s*(\w+)$"));
        if let Some(caps) = FIELD_NOIDX_RE.captures(&inner) {
            let obj = caps[1].to_string();
            let field = caps[2].to_string();
            let obj_t = state.map(|st| st.type_of(&obj)).unwrap_or_else(|| "@".to_string());
            let f_off = field_offset(&obj_t, &field);
            emit_struct_base_addr(&obj, &obj_t, reg, state, out);
            if f_off != 0 {
                for ln in aarch64_addsub_imm_lines("ADD", reg, reg, f_off, &format!("// &.{}", field)) {
                    out.push(ln);
                }
            } else {
                out.push(format!("\t// &.{}  (offset 0)", field));
            }
            return;
        }
    }

    // 5d. Struct field with subscript: obj ─ △ field[idx].
    static FIELD_SUB_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*─\s*△\s*(\w+)\s*\[([^\]]+)\]$"));
    if let Some(caps) = FIELD_SUB_RE.captures(&val) {
        let obj = caps[1].to_string();
        let field = caps[2].to_string();
        let idx = caps[3].trim().to_string();
        let obj_t = state.map(|st| st.type_of(&obj)).unwrap_or_else(|| "@".to_string());
        let (elem, log2) = struct_field_elem_stride(&obj_t, &field, "INT32");
        let f_off = field_offset(&obj_t, &field);
        emit_struct_base_addr(&obj, &obj_t, "X11", state, out);
        if f_off != 0 {
            for ln in aarch64_addsub_imm_lines("ADD", "X11", "X11", f_off, &format!("// .{} offset", field)) {
                out.push(ln);
            }
        }
        emit_load_value(&idx, "X10", state, out, "UINT64");
        let wreg = if let Some(rest) = reg.strip_prefix('X') {
            format!("W{}", rest)
        } else {
            reg.to_string()
        };
        match elem.as_str() {
            "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => {
                out.push(format!("\tLDRB\t{}, [X11, X10]\t// .{}[idx] byte", wreg, field));
            }
            "INT32" | "S32" => {
                out.push(format!(
                    "\tLDRSW\t{}, [X11, X10, LSL #{}]\t// .{}[idx] INT32",
                    reg, log2, field
                ));
            }
            "UINT32" | "U32" | "FLOAT" => {
                out.push(format!(
                    "\tLDR\t{}, [X11, X10, LSL #{}]\t// .{}[idx] U32",
                    wreg, log2, field
                ));
            }
            _ if log2 > 3 => {
                // Bug #43: struct/large-element field — value-load is
                // impossible (struct doesn't fit in a register, and
                // AArch64 LDR LSL max is #3). Return the address instead.
                out.push(format!(
                    "\tADD\t{}, X11, X10, LSL #{}\t// &.{}[idx] {} (addr)",
                    reg, log2, field, elem
                ));
            }
            _ => {
                out.push(format!("\tLDR\t{}, [X11, X10, LSL #{}]\t// .{}[idx] 8B", reg, log2, field));
            }
        }
        return;
    }

    // 6. Float literal — compare as integer bits.
    if let Ok(f) = val.trim().parse::<f64>() {
        if f.is_finite() || f.is_nan() || f.is_infinite() {
            let bits = (f as f32).to_bits();
            let lo16 = bits & 0xFFFF;
            let hi16 = (bits >> 16) & 0xFFFF;
            out.push(format!("\tMOVZ\tW9, #{:#06x}  // float {} lo", lo16, py_float_str(f)));
            if hi16 != 0 {
                out.push(format!("\tMOVK\tW9, #{:#06x}, LSL #16  // float {} hi", hi16, py_float_str(f)));
            }
            if reg != "X9" && reg != "W9" {
                out.push(format!("\tMOV\t{}, X9  // float {}", reg, py_float_str(f)));
            }
            return;
        }
    }

    // 6b. Function call (must come before binary op so `f ○ a * b` parses
    // as a call with arg `a * b`, not as `(f ○ a) * b`).
    if has_top_level(&val, '○') {
        static CALL_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*○\s*(.*)$"));
        if let Some(caps) = CALL_RE.captures(&val) {
            emit_call(&caps[1], &caps[2], state, out);
            if reg != "X0" {
                out.push(format!("\tMOV\t{}, X0", reg));
            }
            return;
        }
    }

    // 7. Binary operator (precedence-aware, paren-aware, with register
    // save/restore).
    if let Some((lhs_e, op, rhs_e)) = split_binop(&val) {
        let lhs_t = operand_aarch64_type(&lhs_e, state);
        let rhs_t = operand_aarch64_type(&rhs_e, state);
        emit_load_value(&lhs_e, "X9", state, out, &lhs_t);
        out.push("\tSTR\tX9, [SP, #-16]!".to_string());
        emit_load_value(&rhs_e, "X10", state, out, &rhs_t);
        out.push("\tLDR\tX9, [SP], #16".to_string());

        let signed = lhs_t.starts_with("INT") || rhs_t.starts_with("INT") || result_type.starts_with("INT");
        if op == "*" {
            const NARROW_TYPES: &[&str] = &[
                "INT32", "UINT32", "INT16", "UINT16", "INT8", "UINT8", "BOOL", "CHAR", "BYTE",
                "S32", "U32", "S16", "U16", "S8", "U8",
            ];
            let lhs_narrow = NARROW_TYPES.contains(&lhs_t.as_str());
            let rhs_narrow = NARROW_TYPES.contains(&rhs_t.as_str());
            if matches!(result_type, "INT64" | "UINT64" | "S64" | "U64") && lhs_narrow && rhs_narrow {
                if signed {
                    out.push(format!("\tSMULL\t{}, W9, W10", reg));
                } else {
                    out.push(format!("\tUMULL\t{}, W9, W10", reg));
                }
            } else {
                out.push(format!("\tMUL\t{}, X9, X10", reg));
            }
        } else if op == "/" {
            out.push(format!("\t{}\t{}, X9, X10", if signed { "SDIV" } else { "UDIV" }, reg));
        } else if op == "%" {
            let div = if signed { "SDIV" } else { "UDIV" };
            out.push(format!("\t{}\tX11, X9, X10", div));
            out.push(format!("\tMSUB\t{}, X11, X10, X9", reg));
        } else if op == "<<" {
            out.push(format!("\tLSL\t{}, X9, X10", reg));
        } else if op == ">>" {
            out.push(format!("\t{}\t{}, X9, X10", if signed { "ASR" } else { "LSR" }, reg));
        } else {
            let opcode = match op.as_str() {
                "+" => "ADD",
                "-" => "SUB",
                "&" => "AND",
                "|" => "ORR",
                "^" => "EOR",
                _ => "ADD",
            };
            out.push(format!("\t{}\t{}, X9, X10", opcode, reg));
        }
        return;
    }

    // 7. Arrow/field (multi-level + optional trailing subscript):
    //    obj ─ △ f1 [─ △ f2 [─ △ f3 …]] [\[idx\]]
    static MULTI_FIELD_RE: Lazy<Regex> =
        Lazy::new(|| re(r"^(\w+)((?:\s*─\s*△\s*\w+)+)(?:\s*\[([^\]]+)\])?$"));
    static FIELD_NAME_RE: Lazy<Regex> = Lazy::new(|| re(r"─\s*△\s*(\w+)"));
    if let Some(caps) = MULTI_FIELD_RE.captures(&val) {
        let obj = caps[1].to_string();
        let fields_raw = caps[2].to_string();
        let idx = caps.get(3).map(|m| m.as_str().to_string());
        let obj_t = state.map(|st| st.type_of(&obj)).unwrap_or_else(|| "@".to_string());
        let mut cur_t = obj_t.trim_start_matches('@').trim().to_string();
        if let Some(i) = cur_t.find('[') {
            cur_t = cur_t[..i].to_string();
        }
        emit_struct_base_addr(&obj, &obj_t, reg, state, out);
        let mut leaf_t = cur_t.clone();
        for fcaps in FIELD_NAME_RE.captures_iter(&fields_raw) {
            let fld = fcaps[1].to_string();
            let f_off = field_offset(&cur_t, &fld);
            if f_off != 0 {
                for ln in aarch64_addsub_imm_lines("ADD", reg, reg, f_off, &format!("// .{}", fld)) {
                    out.push(ln);
                }
            }
            let ftype = field_type(&cur_t, &fld);
            let mut inner = ftype.trim_start_matches('@').trim().to_string();
            if let Some(i) = inner.find('[') {
                inner = inner[..i].to_string();
            }
            cur_t = inner.clone();
            leaf_t = inner;
        }
        let wreg = if let Some(rest) = reg.strip_prefix('X') {
            format!("W{}", rest)
        } else {
            reg.to_string()
        };
        if let Some(idx) = idx {
            emit_load_value(idx.trim(), "X10", state, out, "UINT64");
            let log2 = elem_log2(&leaf_t);
            match leaf_t.as_str() {
                "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => {
                    out.push(format!("\tLDRB\t{}, [{}, X10]", wreg, reg));
                }
                "INT32" | "S32" => {
                    out.push(format!("\tLDRSW\t{}, [{}, X10, LSL #{}]", reg, reg, log2));
                }
                "UINT32" | "U32" | "FLOAT" => {
                    out.push(format!("\tLDR\t{}, [{}, X10, LSL #{}]", wreg, reg, log2));
                }
                _ => {
                    out.push(format!("\tLDR\t{}, [{}, X10, LSL #{}]", reg, reg, log2));
                }
            }
        } else {
            match leaf_t.as_str() {
                "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => {
                    out.push(format!("\tLDRB\t{}, [{}]", wreg, reg));
                }
                "INT32" | "S32" => {
                    out.push(format!("\tLDRSW\t{}, [{}]", reg, reg));
                }
                "UINT32" | "U32" | "FLOAT" => {
                    out.push(format!("\tLDR\t{}, [{}]", wreg, reg));
                }
                _ => {
                    out.push(format!("\tLDR\t{}, [{}]", reg, reg));
                }
            }
        }
        return;
    }

    // 8. Function call result: func ○ args. Reachable in the original only
    // when branch 6b's identical regex already matched (in which case it
    // would already have returned) — i.e. genuinely unreachable there too.
    // Kept for structural/textual parity with the source being ported.
    static CALL_RESULT_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*○\s*(.*)$"));
    if let Some(caps) = CALL_RESULT_RE.captures(&val) {
        emit_call(&caps[1], &caps[2], state, out);
        if reg != "X0" {
            out.push(format!("\tMOV\t{}, X0", reg));
        }
        return;
    }

    // 9. Local variable (params are spilled into locals at function entry).
    if let Some(st) = state {
        if let Some(off) = st.offset_of(&val) {
            let ltype = st.type_of(&val);
            if matches!(ltype.as_str(), "INT32" | "S32") && reg.starts_with('X') {
                out.push(format!("\tLDRSW\t{}, [X29, #{}]\t// signed-load INT32 local", reg, off));
            } else {
                out.push(format!("\tLDR\t{}, [X29, #{}]", reg, off));
            }
            return;
        }
    }

    // 11. Global symbol (ADRP + LDR).
    static SYMBOL_RE: Lazy<Regex> = Lazy::new(|| re(r"^[A-Za-z_]\w*$"));
    if SYMBOL_RE.is_match(&val) {
        out.push(format!("\tADRP\tX9, {}", val));
        out.push(format!("\tADD\tX9, X9, :lo12:{}", val));
        out.push(format!("\tLDR\t{}, [X9]", reg));
        return;
    }

    // Fallback.
    out.push(format!("\t// unresolved: {}", val));
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ expr.rs ◇
║  kapsam ─ 30464 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  674c5588e39fc6ac91f12cc79116f131a02081b5c1dc2e88af288e2f42c6067a77699bfc1e2eb1845241fb61f6d28b32349f69eb646b3c048b3a7885ba477f06
║
║  64b7f4c97bda3858e7ca7e74118bcf7b36cc11c4682fd9fb7176471d3e3e1a717d5a7820aa65e83b7852850fbb54d7528d02462298f217c860af2630871d3ded
║  95c2ffe6d630c55214faa7f9068f0ecfd5b42c93c16f795af75ae33cd229f056247d7560781811cab1fa98ca244fce26a17673ea58ce2d5fc001f43add23e969
║  d85e3be84b43c53658743528c1474cc22b7e16d0118d3f278ce4074cc64b7880b4f339321d02486784e9e9ac38dc917fc88eebbb020231908edc39cba90e1d54
║  c33d560f5b73a55da1f41339c7135d56698e6aeaffaa1d8742d9a463f0ee7b0b83cd6dc51c288918729d147e7cb9cd25be2e38dff943c6cf346493c2eecd1ac8
║  6f067d824f200a89e5a6fcd4b1b233f1dbcece0e2ae385082104542ab5b3a20685fe9efc56a461db4ebddb861d1e05a1ff65ee1932a097bf4eea2057f2b5a982
║  cdb8204780640ad1078b795ab6820a16698994e26bb8f3d7ed842f627d145baacb3d6a86cd0411067a0840199b71cc9c91f6f0655bd7899cab6a9ded4891cab7
║  22444b234d2cfc98e2d71beec0e51155bcb486e66792d65049beeefc8249e154e515d9bf0db8182965a44c515d663e3d70f6650361a96f6677481104bf3e5545
║  70ad071c86b7a242068f0d2e8db28adea601203f3ad535fdcb45687f609f4432255b2f3ec64390e8eb1bbf82285b7bd0268666293f7232e1abc0405d780313db
║  923d9f12e7502746150b01bd2fb2ae0e8b2176197c2b313a0188c646aea73bf6eef98d6f3f24a0228a0b9629c4b2cd2d1b2b844d40c6f46c01362c77de17f065
║  0fed46ece8caad1171cd55db48637d6648badf9500bf962619b32130d4ae0dcbf7afe16fc608c4afbff091549384fa45a0014d85dc6d52be2f38a26b8e849166
║  313ce4553d51cf9b15bac49583b05c5d11884b00b6cfb95d9e74b624596d3af75016c8f9ce71da9bca76af7c0b5a5f618f1a0db57edc3afdce28eac78f31272b
║  e477e2efb2d74796b91b11764759660aff541e8d6a9b45ce9ae94eb5eb191c165e7abef7b21f7526492f4f5691a1a9b4a23d72cca24c4f3da0cb9e6c86f3d57c
║  849de0a5919dca52389f1fd3641bf3b1c86fe7d905c82e173aea11f4b6b8152a854ddae8ba72843a69bf265c63ca57e204fbc28cfa6e7e2fe5e0733381395b5d
║  8071c4f62cfb6488a19e5e92150e467a4968b68388594dec3c60e13a53ac58fffa11192763afc1682e6bbf2a4878668d3018155addc1e9a8441f987d956ef9de
║  db477f49739234f2a086219880f0795edbfc2b7377133983298d1609048a0be5e737df3832b752949ba36d874fcb21c14b500a8821d93f5d89e404b3ef934937
║  bcd2deb20aaaadb110f3d9697e2bbcc861d23fd15125644678a080fdba5406edf402f2c2e0dd4d4ef04cd2ac8b99ac5ac07a03a06862e01f9495d5baf78bd4e1
║  8b677acbde61344b62927a04d54463c4eb4d955caef335839c56e9122d52bbe9a3eab631033fe996e0ecf552e926f7a84732eee9de87e3c0ec18d92e68d794d9
║  294e080e7326f7195dc85164ea1a8c1f3da6d207efab06bf3af3164f08ca9c9bfdd4b71cbb0fd64fe9133cb297ff63cb421ddde4592065d9d89cae9590ac808c
║  8fda6dce6be41afba9a550d98e79762a9cd23972391369384759b659d9b67fd593abe660bd9281270bb5288a6ddc08857ecbb1f11cb351af78d02ac569aa84f5
║  e1ce6708650ac99bf9b8fa4e1edcede22f4837ad752b1e206820227c5d1200899439d750f434f17252956df02a20ed43cfd36842e4e8b8ad3e4484a3fc79f4e7
║  98b0ed182ea6e9c50b1a2161c47435a1bacff3ec17224bdf3ca5f8aa2565cbe22cf1f2af840caf026badd9b033756bab767136088eb869d5bce4c2660974a330
║  09085f7122dcb245b1cbe38231130666af2e6749354bdaaf57bffb99e4d20ec73802ec6b57691cce97f3a6e4833f6424d2f5d81e4f3be101c859b64b0decd00a
║  d62593457b2b01ad720b9a83195076e52280f6e395cb431ba6d1b0b3a74f2195402f92fa2f97a81750f72ef04e3a0fbe2b93fe058242502cdccee52b451c487e
║  953a39e896cf74c0b6314e8342021aa449045d80c10f0d0e8efdaf0dec7253bc8a72e6bc222d755dc8e46cebea75b07b1b8bcb68241718f2b2061dd1dfcbabde
║  cc536a0ee910b60ca2481f12832109e3b70cfc76ff3fcf75541d952dff1e4d5912c940f22f7b297dce62c9a6f5f6e3dd393fb838ce07f726ef21269ab9819bb3
║  a98df29b519f963487028cb4770e30c1f76e0f3accebaa73653f5af0828ebbb643ef9d8f598c8a0a5c906874884fa8d1d87e0e5e0174b21599b082d3aaee106f
║  e50b619364ff53e0c67da4028e683160160156255115aa8287a8d68fdb43e51d43059e8ba72d3bd65acf813ede9a376f1ed8fc675f25401a0dd9e7fe960eb203
║  5721f5a514866275a0bab9e74ec5a3796f98301d70e06cefb994b5ce700b0170595d79875985b04e39ee3a47a75c258f12b0f3771d643e3b6f5b24706ba86a05
║  bb25420566e6b5c883e3eb3d362b6c4a497947875cbc36f0954f79d25472eb8c1adf3d3beb906aac5ce459c966c815baf8c6298e062e5a9cd6381cb68d4be865
║  94045e9f0d7f5af974dfdf895c277bdd728722dcd22dfd57d9ddd8de49c656806a89959f0e76d7c6e372c9480bda160696bb52121b654530c205d6ab9a5c565f
║  ffdc3a3da0bc437062f2f8fefe09b31904665c464e4c1200a00ead44ad99410fea17aa3d0789b08614ed179f14f4b526c51ecb5bd804453e6ee18d2e3b851841
║  fac5cdbfd52ee535c31fc5ee3cbb0b47491df9b1c4a5cc0ab4a7054205c16061a06c4fecf280624cd880bb6a4c55210f6675fc5befbef080b0fbd5ff77c9904a
║  0ea6fa30941da405c3dbf995857596460f7445551bca5e75b5454b77282d54993245122dfb46babce49b0d9d8b3d5855925cd87875ee8c2bbec448c256cc2bd1
║  5a3deee00e06feb9fa68e2a5a51df12c5338997d89e9a3493fddd5ffc6e744c383ec65d4c76fb6e6450a9994b97bf69fa84e67af6c5fd8b6066993d2e52e0b32
║  178a3825196fb542de97ba7e5bce8fb823886adf951fde112946003594d015a395ddedd18c15fb5519ecdd3322039337be477c0049a89006353164a04b9daeb0
║  05a3d2f564784b64b7b069cbe67bfe1e1642f0d946a96826713e35bd584a115f49f92813b0970c968737e675c067065c3e325c5be2bbb6b4cf019d4a081228d2
║  b40155055a59b98cfbc96a6f78d65e1491258643f811c1613e542110714898e231389cbcff58abd63e38c6aa4de8250044417da75645adbea35378e1cdb9c63f
║  0de3542a4098fc3dac2b608513d75f37efcbf79f98264e99f8ba621f17c2cc0425da4eecc020f7b511f0440144670681fb34d8b114a2fe7fa2760e15b7ada449
║  47bab3f66f7182cff2bf510879ed216d5f9b39eb649f2a0a506d8b433fdca9a7ad81d9d9c075dc3b5372654ae6eb2269e96e27272613347475dc4e9c91b88c76
║  b184fa5bbdc0f21477c8a64a571c63d73643994f541ffbb8124927eaa2884b08cf5fd40fda59e6a56dfcab39b9bd9eaaebcb86e809464174a130ca87a50135d8
║  64b01c50e60a1dcbe1947fc284772b7f21fad72dc0d3086f672c968a59ad37c7afe7e97700f93a3e827123f3ea7268a37f76be2fba60f1d78853bd3a580ec1a7
║  b12065a15681f1ee8768480cbd4edc29127abe6bf07887fa27919ea0dcf7b804723efbaf589c84d6f6d44a20babf169c0215f2187bd752b597efe2ab6523d5db
║  e436742fa7466d82b5a6973fc58db784f2873710a183a3151c72c5618dc781b13535e465bcd226beca8025680429fe9cd4abf5f59d5ebe27c80344585216a7fb
║  fef3a5f798eb9166dcbf5931a003bc0a7f649bd41866fb2d3e107b3279dfaa3dade9bd6e36809097c986491eea77c7286edaa9446356ab44cecfdd9dff9e7b20
║  e2aa52e7db710b56d13630b91abf59b05b0632b3ea23be02e8c07696b6da582137e1adf1acef2b6a4302c2976b9a5631da18e7c0a8b0950bbfa37f1540e7ef35
║  ac76d10bf763e45910258fddd7932381bd12f08f20106cd10c1a480212ac6949f855edda7329dfc99cd1a901719b87c58590fefc469b32d277e48987a003381f
║  e28d59982542c80dd15bf58739628b691a53afc4c8e39810989c19e3ad64a47a420f5cb732cfd41b62b453c31d8da8f50a37f0a6e3b001228fb0bc4622bc92ad
║  d5f56c48204b4677ae81b721fafa04805cb37b73b014fa8f6b96eb7e6d0eaec746c5b9439fdfc8b979e254b7e04f52ee9821aae29782ec0d1f1cd16934b8e97d
║  9e40f0a5ac7a956c654bb74aa9c16cc84905ff3c35ae1e88ae7f6fd2162d08bcdb5c2d1471c55ebb578412a618366d502f351290bbb0873f53a366d1f33e67dd
║  f9d209ce38af697baea25774132959f9c42723503ee27466798781078d514dba7861c21946864199a68607812632dadda35eda370b6cffce844fd76f17fddd8d
║  1c5a74f807a06088f581d1a4137532c32a7fa5d55b52fc4bee4182a87269d7b5661db767ac63699d87873d71fe945e794181df4f4cf4c7e530bd0b5fd57a6f1b
║  41f8061e6646086e1234cdc2b196423bb8ba7bf489b47642e4ae14942fe916bc6571d2b726fec10f7eba5249a7fdc22f81f616a3f813bf36682d77e4dc47f8ce
║  70dc8a952c91bff7be98cd1d93b58b6ea4e0192367e1d1b7d62333fbf3bea7f723fb73a16cb9fcec9a954f356884daab298d39fdb61ee108e31aa0e1c58cb01b
║  b10595c8efdd22d16018fc3725c6b63167f326bffed563775127d821cad357d1c1d84bfc09824708671edd58aec09274fb95c9b4e080b0da7476ac8c0589acc7
║  48765547155968b33381e0271c23579e3611c1f4fa2acb3df867b846a0ea06fa7cc6bf6180fefe5d6229332e52a8938eaba29b55764a9007bb7fca49e730eb53
║  7db8f588c97facb8ae742b84b0e2a4ecc5517f9566cc5a53de4fa2f122ea285eeaa858ab5a2c98371f0d6a5ce4f041c07b6b637d41b8985d472b37a629a10ed7
║  dfe3358d5a4ad3abcc604fb8d6b11db87eeedc7ff7e2a86852790f7521e50b6f48dcd5c31d5e71cedfbdf5dd5a78cb11ddbad30e6b33d5cfad3ca299cc0e0c56
║  3f2fead3ed2076a59afc2a2e73f4feb9667a1d0d54822f3e8ead89e8da930dc6755b0daad8459a63b648d67cd57b8432359e59466410fd8693231266b07f210a
║  f44c9e2b07de361a38dc65947128af5f6b0549b25d97168455d4c25261a9f0ec695eded2a65728ba8dc8e01fd0afe5e0368edadd17709db7dc6f6ad5776ee950
║  6de981ee4af974fc3867aaa0b5fa86160c17ddf8598a495cecb2390c2d72dd68683e5a437e3aa1e90e51854e75870597efcc77b9f7c45aa399b7309f9d8dd796
║  d479cf6feed5d66b41725a9397fafd20f46bcc523f11264008b204fc564ade84213cdf7dc94809caba789bbe4ff87b52366a9860e49876c2c543c7c6e87a1333
║  fcab5fb6602b8d4997a6f5a1ab3fdf9bb973381edb1dae668ebe10e4087b047b27d2c570aaa366a4ed956bb8a08440fc778a6bc115f527fae355f66466ec9c17
║  b1755dea8a329466cb9c43b978d3026b37614968759155eaceb65d3520a7fd8aeb8de59ce72c56bfe6038d5722b927033461cbf7e60c973309435e9ad01df9fd
║  9f6932c13ebd8fadd3da3d56401f52fabe375da36878ae7526c3c9c357793619cc72856e4ea194fb7a1ccfb65205c9dc9800ea96965f7783910ef361a9bc50ed
║  1f1a4b547b4452fcc28a1d77242da47c27a054db1996770a376d9fe4bf063edd2b128c4c355d3bbcb7a1844131d91193cecde205114a1d69f702b0ebb29baed3
║  c9d8279cdcfd21c8aa2d0ea4534d0d5f04c1812c5d0c0894225bd99410a13988c5dd743e734c596eab169aeb8516c2efde7cb3cf4b18ce083f35c948b8680dba
║  bb3c7299c3bbbbba1deebbba7bbbe83bdafb0bc01da17e07e68ee2742fa3904c9d13e49b8c065021b451cf94f70fe8b190c50a84d16f9dad66042526160c6cf1
║  e46a06376d69ac8a18e7ae284dec73524ae1ddc9d4817d9636b136fdacc6a45bd15b5cbd35c3b2533977bb9eeff27bb276052bf18155aa5012806bcdf26db7cf
║  e9697531e7d01e07b350a713c2aec0e35ac3a1e77edfad1355872d42549d26a4e568b0bb053a32015a4843dac93778c36feceea271158a04d4c30323534be5b5
║  7c51fed0236e0a82460c03ca8447212a900b6089f53da6030e1f9dbce7583e758d6abc6d64b373ec3eff490c4eeb6af173010b95a79f883cfd74a97096aca6db
║  99752b47adf7826556537676659c981cd918678a066859721d5698c9aa41d966220fda6cd210132c4b625fc9820310be5a3f279f619b8b0c2baccbe2d02e51a7
║  104a4e7e84b2ef315990f82f3d98fe0a325a5d769ad80f2332628697b3b6beda5f6ccf129bb9d0dffa0b0d3d467882daff000000000000000000000000000000
║  0000000000000000000000070b0f1620232931
╚═══ 1 ═══╝
*/
