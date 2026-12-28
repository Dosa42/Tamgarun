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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1a5497775df03bab73cfe79ddf500f1195d5a033c679caee518cbd0b6f03b2440f10e270be727a6c6d112785cc8e3c2d154a784df73a826562b08e104c073f09
║
║  171678562d542ca52bc95364efc6cf89cb4d6149f29a6a94d887ca0e1b41dd53dd9802ed916604d3bea07e86b778c0f7440bde24cc15f1226082769210e327f4
║  b5ac3db060dafee77ca602bd9359ae7dd4a3bcf504c789bc45da6490156ef4f2fade1506873a457589c8052e3b4eb351b12c13d3c00c4b79dd49799eecf6757f
║  1567aa12b78b7889d6c4b97daca63a38906af41786319db16660ca5323b511bd09e01ea1f0c259e8a3063e348e401e2ff692b248cda127aa64432b494586d804
║  adceb0cda9c4ff8a062236845b44e2a61e31cd902dca56366b9492fbe43de7c10116d2111a5aad0fd1815cfa70b56ad57a2271b566cae17a4c55047920e7da7e
║  5541a76d074622249561641d94183ecb43f9b77f3f25d19eff4c8606b1be19ab8704b2d7a541a5e549c6a0645c536f5718a1d42bb248d85b169426c12426278e
║  f8905c3619ff309d8481889253f4ede2018dd76237455ef93f73a10ab95183999af18c3c31ac185f3b0b51db1dba5dcc75448a74b2c99c3e9c177f582606a42a
║  665afc38f6390bb738cc5c62d6063ff3bb49a4afa8e94deab1236b3d1e6ed6c051f0b900d70ca617a434a9211e30ee8c26eb24bb1db79a3e55cc8212e8020270
║  29d72b7e6dfc727f7f9d3d8ff35e0403a447f7622fa9e5e09b26be8519e3c5e22a3f1d78b070a180596ffc85a9867e98ba8dbfaef06cfbc15d01c4092038dcc6
║  efeac018958569f6a8db049e5f4f74a4f2d7e244a8683504f7f02d52e4e13d64cbd7ca5c3c037695c821683ec7412458e5bd7f54f0c8d15c48fca63f476c0462
║  8739d76c5780d35ca7df25a2ccb78cd9b61f90d1c750321d5d32bdbd53daeae1219a5f132d3d966c11547ccc95f9cbb46cdf38539786a2b070c702e674a5b2cd
║  f143e259498b62efa2594a57b82612eb98319360034f4aa3cbcfd94b40496dcb3dd9de77cc420239e1efa8d66af8454ffa8dd6cf37bedf7984e3f149e905a4a7
║  45699aa1ed7eace3e402b3576cd8606f1a8eb4f275da2260d2ff496210641db79dbfdc26a2de2f8980c382cea8a93eca990644491aa4207faf20c494b9a19be9
║  34d6ca8b0a1274b509aa228c16dad969d503cf5a44b1a8fe232ef52538c6d015d8a3c1271615288b37f831a8fbb89e5ab4120224073f12a8ad41128ae8af2399
║  b15fab55dad5f87cf0a4fabe8def7de7076d11caa738aaba06e4c65bf084721176df21e33dffd02d10b51e03b57ed66043eb248b45eba0092feda06487b6e565
║  8e330f41f532881bf709a31fa4fcbb8294986efb9309ff34ab5800e3bea8b25b5bf6b52b3f89a6c5e042a3fa6af12ade2332418918ed40f5525c74f8c3d27f29
║  ee713da564f4d0bc6a43e8153a09badffa76aa021e2b82213009397642c59cc491f523daf190e04ddb5d212993887640d8664c26f80f4c920ee421e2369cc7b6
║  d9cf556098048d6039ac84abd696197877aa02cd99af33f89080456d4af9b0cd5ad4a97f2ac2294f443d6764327df0d02e6098266e399ff00142fb2969e2cac9
║  71a835887cf2bbcc39abeb18b2647f683a0f583654a793d7a0babdfeb4f4c7255d8ad266175dff3c21407e7b06c25139176d9ad2b1ccb3ab1cf91395a16bcb19
║  e18347b5fd7641fb33d3dd36dba7d028a8e6e74e9fc9486094ddba82bd4b9b84618f39991f8c5586953b8491785a43b5b7f01c48dd94c23b8c1beda0ca3f8704
║  2f71b8331c6b80afb6d6f804f3017988deebb03afd533bff31b4d51e6847f9c15b6db5b29abbbae2801ee8e00009b0d37eaed7efa1174afb2b00002980538911
║  10e39342566345bec18393c8ff1f44c46b46c5eca3a6ecc6122479063b55d2ff775928e1c45580ffd8a3e0455376d8c1dc2e4cb5bc218020abb43d1c0823b0c5
║  a205de587b46f5df7aa566d1dafef600539f65ef437179397270acd07d2f80a736fcd44d9edfbcbfa2f54edebe4ee2e7438a68b401daa98558bb10fdd3d51259
║  82a6b782a543ea30f0f8175be9c3209522623b1d5dd72389e97b1048075125a398c90c41bc2d8ddefda08af99d228f38c175e834033da0a985e0801b38f95f57
║  029f51cf8c7cd102920f8f01d3b80ce722473f55adb31841649dda56d982cc33500258660d35d091b74eabd5d3a304a96b0fbd8c50abe7aba145a32aa8838494
║  752a8da3583056f7f33a9b51540b9b7cc3841e5554543265502fffb9ea8708fc43558806cf32f8d0663ace82fd6f1904c7e4a0b9a76f949d02a87d74085191a8
║  d1ab0758afe0b99c2b0f4071265c9ff953ccec0905d6769250ea0bf6c3e2cab3452c65e6bbd5b3459352dc94bd23b38008cbc46c53ae98f1f292b4fd2262cbc1
║  6f6bb204c784e16144a7f1e341144f45bfff5e5b0ba412212df0ed7fa2e78ba6feeb8ed6f937c4b25ba339b5ee50ac17b702c30d4714d9860ddec71ad52762cb
║  9d5570a2e564168f220448d0f95bc241a9cbd7f04a1d79254e24af9773998cbd047de6cc967341ed9fa47a7980594c72f9eca1ad49801e292cd857be4951a951
║  030485dcf1623e24b3cb99053b1fb494238fd5bd64705f08305a88767fab310f29f52416f1d9a2dc1b38e4ff80e33b4ddf181d6aa96da84bd587805dc76e899f
║  bf1abb294fa77f16c702887f9d475ba7655144dd294531866174a7780f080019f363e92fb7e6491c61212a53ae6b97eeb03eaec5038799303d67fcea5074bcdc
║  ab38039a914d4c17afa4fd6106fe159b54d6485835ef68c444ff1cc9928b0078e9a2e27942924cbf568b5daee8740802e2cd3f0c6578c2b687e52e280599a9bd
║  fa6fbefdf781436be0da55a46ca580506bf1a2320bc894305ccd8f42fbae07b388b709abffa45bf990f7d0fe31452a39e3283014df12c37aebccfa7fc6fcdca1
║  ce53453a33c4ca39cf03ddd17ae40f8b8917eaf0ba1f4541ea008ba735e98f62a94ea81c97147766cdc0c906a51bcbe6e8cbcda645703c910ffe62acab6fbb74
║  e96b0e3a7db2a781e2e78aa25a141f952de96d068ace38400ff11895374e47756618356b095082b174d492b22e9a143ba31e442259c9eefe5b2afbf37e1d8f3d
║  30ede60aeccaf785f13e6ffa7e8c4e5abcf3f29b7efd64a643d0d2d3708963c6383dd062b63489c1bec4d0678f8e235728373610071844be7d88b209a810ab8f
║  7978b47e037f7d51caa38e871d59d2adfa6bbe391f02b7b37e0ffbe8b56c7f03be4b64293f02a5832cc618db533ac32b2d5287e386536630011e30a62b3ef91e
║  5328ccf55cd74378501b8d9c18c3d9700944200226b14632feb511376d5685589063910345bc8733786a8c2405417868619a08a9d4154eb39ff4592cdd3a312f
║  13fc18ecd5fbd9cc365447713b69a048e85d1f9eef77b75f29c4bd4387e15e719bc58c7d3ad8866dc819e2fa1a49770e29df86c694bb23c47b13b22189a8f11c
║  43f2c8f523d0eb91856a3c6a5512efabdda12913c5fe7fe6d9bd7df447cd577a88a62916ed462c1be24d5f372b552b025fd19e03b4a277fe6136fcae5dee21d5
║  a1433fbd4ab495d2bce275b5b1d827207ff78c26f7cc5469534783ee0d50dab9a9a0cb7825e51d6ea35b65baa1be5387e0f209593f1e837da381df308bcede95
║  60fd94a61e51658820f3daf4f9f83b84bc4dd9b03fcde33fabeedc7234f0d9ffa38819e152db21fd427d2c3384a00b0dce3fbe14c4cb6d4777d6812f51ba371d
║  49fa6640d99dcd7eb57a9a69c0487e3d06472e1247b189f67e7658d20396da3c2885a7f98d62ae93ebdd38b206caf67fdc740ba892390c5b259c8d7271342d99
║  95887da913c8847d5323210eda19afabed0c16e8a722f8a483e27a002d0cac0477ae55ba3f79b3515b9682686fa3575f55f6da9e5ea114f4fd63f7f871e6a509
║  974c029771ffb9b41a8cf34ac707ddae6f0f092c3ab51f11a65b12a431f6258f4bfedb3d04af0289ad4c39a19a683e7d5a9b8a2cac0cde5648ce607287c5756e
║  60adb7bf6ef901c6d012a1f691da581adece0722d6df5c5771b2954ebdf88aa46ce584a6538318fb8d4c363c1cf41fe1cbb4a44de8d55118d336eaadc34eb16f
║  cbdb31c133ce56a4cb7f8f81a8e429201c7ca22b5a6534793a9bc3d7e53d7be98f2484c04de3a8d592e199e4301a5e985aa8de1e6b20f0b8ea4aaffa02f269c2
║  8a69a9baa9535d1deb44e8c3e5c4ac4e03a74e865ce3a87c654f43ab3fe53dd6eb1eb604d30a8f9fc8a6bad898d672865962f802237be32ed62fd364c1a5a737
║  178ab45e6d9552035d29aa647800110267b1e747a6231211bbb1eaf8e89b551e85e67fb9afe482c61af9caa4b160abc892b219a84a7547fc62da1a29bdb5a0d6
║  a62d2ee5d4233e5a5d8f3e7c9a5c7aada4cd9ee7605873d22c6ad65a4baa6fdfb8384383a7fcca14bfffdc08bdfedde2f2fbf8e9fff20d64d19a56735264c5a6
║  8964d098988358588f569f6b661b077bb6d42ae43d22d4957db78e2cb140a0e756413a299b36d23b085c4bd19a907b8e2003e1b133e8ee07abcb8738d973bde3
║  244e3afc346a183f0736f30a23d04c27ec236a29533154b6d7dc91df181a02ff37a360d447684753270803ec7baac65c0d1fbcbbecf900aa64bd2daee2d22550
║  1de7cccb2972b597279dab45d741748eb718c6cfe5a922d568ba892ebff06e1cb8eab408be53fdf040a0fffad5f9fd90f591797bc306514514afabaa2d28eefc
║  96f5363a0b5ecbdde7bacb2333df6fcd08b40c0305b4a210163e6b6b874d52a28ec3d3095c6d2afd67534839e4a2b0722e7c545c83f4653d53648c83d0f94e1f
║  745947cc43b8826c1dad8c4d82b800fad06e35fb31a928a1c803387bfc9a86f8bd6a0655abb487db8ac3253b3cdf8681955ebd91c85e6a5acaa2ef93298505a5
║  4bbf58c68305ed9fcc8f7627d03b3e33a159f0cf1ae3d94ed66ed878767be11dbde12224939ff9f2022333edbdf4214bc285f1a0aee61d3c3d6504d772744e7a
║  c7898286cc3aba8b82ebf9932cbde9f38915986f66e1f5e06599c50a33d6cf2aa366ff5498354df8c05a9d7b96b2fdaf0d44357559d0c1d764e1bbf46444927a
║  228fd27f7c51b7dc8ae23088253e07fe88b5299b8f0570e48a6189d4878df26c33abc310d19a02a0899b02cb21eaaa50e6d71d454e9e3dba23af5dd17c3c8673
║  46c409ea92a78553812ace61c984b1eb368d9e3573fd98379f855ec9d99de19aa2365656de7598613eeedf5a773f44609b7d03e82540d09b2fcb3e1ecb02f9e4
║  9008ce78b535a8a1824571bbe7b3b545d3a2694cb3e44e54f444b61d9e6fb6118f55fde0e38c53162ee5ad614e4c95812ca305d41bd21e464965352d0773a7fe
║  621628fdc307ce74c4926715d8caca54da1ce04dc982c4e31ea09554ca0b861c5a35ffe40f42df75b9683c3c2edd6e1ddb57d6cebcd21d9bd3352d34bb157dd4
║  cfec649da554b0c48f65ee9824bbb6bff37da0258be3a6d406ce50a54a553875292d1448314a75615a98a8e72b1c5255b07ad8ba7b26df53ed3a452d7bfda89f
║  bda91a3100b9c217c1d9ec4673bf9c2a67e1acebd615dc7f7a4115666ec092f0f9c848ec9a020f117d129f18e931a37c5778d13f57eeab2ce646a01f50bef5e2
║  e13ed86ca5e66337eb3362d72ce846b08b2115f1b6f01417585a50d521d6762a869121da28e77da1542d4560e802adbd6aeaafbcc6a33d79075de1b0c3979d76
║  f62969ae23888b1c986f64e41e25e32818e64709b72e1c7d64253fd29ae10ef645f34d0bda5f97ed5146429f64e2db3439be0cd7d32ca09b9c986382a6106062
║  89d301f5024a8d36ec4c60fb3ba4a1114aef2b0c845db44873dce53e6a9c25a85369e5accb91b5d28bca62b4954f7c0fb75ca07fc370fa369b27125f9ae0681a
║  2a36b8c348df6d6cb9b09cd63be2ba8c60a676efa2ed07eff372cb7da48ecfa0458ef2220526051be8e194fb36b25fe3662df24fd6ba02febee747d0f07ad087
║  12c73670711e633bf4c296305f48c2e4ab16c2836cc0ada13f3abc7b293c6cc8940b5211288aeead948d0f5ef12e63cdadcef50b1bf5575dbb9981a856b52ed4
║  c65bfd36929b97a6ee34317b4b3dd7d90273b58e013624d06830fab1b6c29c5f1ee9913d201f057dd9188244fd6f435e67cbd6197d883af774ce30e2767b84e7
║  f166cd2c0b3940dd1622399c2023315cd80b3392939c60dc978c77887225a9c85335a3f86dca1c16fdd99668c8acef9d9fdd7eb3d46b52f5cb60dc30b7f73e15
║  d381519fe371a9e0bf8120a13bbe411c1b11c9c2a837232ea8d813357f3f1b02450072ccd600bf094abae2337dbad88238ba7f770d89b95b01d1a85da038ebb9
║  adf7d5455fc2c02765d15089aee4f4e4934d9c89cf92deb0f01457ab20a67b4cd1a0d453efd8cfcf9cef1c127059061fbe96a8983db2e4d40ca2b2ad63c1475f
║  03152145465381040a0c111d25607c8a98eef5516369768caae5e7002734a4ad085e6883b5c0dee3f00009238bb5bbc0ccf4f80735415861878b8fceea181ba8
║  d3fa00000000000000000007131b2029333d42
╚═══ 1 ═══╝
*/
