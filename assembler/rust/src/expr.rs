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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b3acf2004b24c69528dc946eded01d7f62d04ff8579358c8253a661ea467b1fe2990ecf028e89f8c8b9ca372596be63650d4246161718439ca8c28440da39d04
║
║  67a0c91e3f6619b6f2372c2ecb000d99ec45d1aa238f810f62c7cf6d7ec126ca774c1e34dfe1d3966c20c3f29f568a7ecd06e8e630df8191ab5563fba976afdd
║  c0a0e16b9f824b5b30658b2112ddb2c40e23c9c0dbb6fcf1bb6c21c5bd725f4ad48521b7b80e41b7edbc758853b6026d9d92d2ae512bab3d2b8eaabcb8474665
║  787595c9d4c5d8f9a7ca6c090a85049aaa78dc320ef6d6e7fc38317a8b7402b460516c5d3cf973e1c4f25de5c215b24009c45c6aedab01e2fae97fd066cf19d2
║  7bbaf526b0f0862009a0bad0b89d703c54f94ce7080618fe11f465795d1ee083af6068e1ab85443fa4e8842662f29e7cae48e4a691d3f0e46a674a26a30379d1
║  d8553b3f3578692053c6618f07c9179a47236a5917c155270dcc6e070391e299a1d1b37f484a69b234af99a4ec78d8e764679974f4e2fc5d60b84b723fd75aab
║  7dd41b1cb23684bbaf4fd445b2183ca3a1de212cc8a24b9cc48b63c6ddd005704d5a39cc7bbcae29131e954488c52fb53188012d6d9ed052e2031442ef0c0590
║  fa8bac6e778023bcf4b78b29c7f6f979c7688e9a8994f9e3a50f5c747982b333898eddab4fb5e6e1a4031ff91be2a99ddf0b9bb281a793724f19166f75d95579
║  ba32b04f5ab43b14d46a99a3f0294227341db63c4796e6d0b4ee95dc2018effa233fdb68ddb3c1bcb62ab8df3fccd036d9f4f4fb34bba406230eef4a113451ef
║  55ad2a900252e013cd08d6f5c35c10cdcd3b0fd3dd58cc5e3fb250b91242f93294d2a295e3de35b47c38a7c15d78ca9468f6344f9b2a1be265f911e717fca593
║  4f516a9bfde27edea44fea14126f6ee99674b231180b94b3ce36c842d64b41af093797136e283f3624157d61f92f5a0917b291d71379a3f0bb6529004451819a
║  90c5eaf6a1d3259352f7b9d7429c44c46b2a186ca9ee12380efc3069a25f9cffcada74fafc5c5f63729b6742f7a3ef29734ddae008bbcd26812ad434c8acf4d4
║  e6be128157fea1fdd285cf7d8c990a0cc32f96d3eb6542e23201c3d2a05af90d162bc78739b9ec134361cd1cf65ff8fdaf8eb64a4b875ee0fe116b1e7eee5485
║  4e66c83d5432cf51aaead970c06bba5ab6bc4fc331d47b58c30538d925e32f4a86b4a03f0fbad14499897ffd5f90bf51e8fe63c8b0ce1fcf69b703ef7a02972d
║  32ea7a348d0206c4e0f9f81f4916526b5d66760c2d6151d0c8ef3a787d13f97d9e7ad39e2bc60613ab498d828e5f7d865fdd2f4d0b7fba9a753c3a16b97d0fd5
║  29032ceeec60c576133e0ddb68c844e2d3269532d8692f4882d3bc76dd4cc4c7e4d42ec93efea5d762ccd6222d90fd717abf2b1ad720515188730bf1a35ef259
║  30f9c128ca8092649b6523e5c73194c5310fc76e5d775ad87adffb4bdc8d45a967ceb3a570a11983978cdc1cdc0fafd3e1960d683565a158aeb569742817ce0c
║  ef3083be100b7ae014fc2c253fe406db16226dd10555256fca3ee79cec329bbaa21377f7559dd5f63d4b28005ae95f68f042e23015ec8e7020b8b2e54062f52e
║  7507a96e979d6a4a2dcdffca874538fb72d640df6d2c1c2e75a1f3c30e0f9a40280ecf5d0ffcf0cfda8413e9bcb67f6e05a65ad7aaf1585fe4cee69f7afb98a1
║  c15838386741116b98f3c80f05ed38f015d0e081af2341480dc3e587500b58f1d5b02c7ee33ef56b3fc284056e54013e089b070cd2c6967161b3d03f459c8149
║  55ddf4890b10a313b531fc4c9d3a9628c3bacebdedbf05e527d58b3cdb3f9b5d9d8b04d53af865f1892d438b89608fb45839359224e9fa1f26d1ac8c40dd948f
║  fa46d574e8c949445fc8e5b7504a75ad8389d72f226dcb3c83bbb38324ec91d0103404f19769aeb9a6e92473425de76254d19f1ff841661883d55e5896ff6309
║  94a04a34bd13794d698d877d08680cc6c9920506246d6d0d48311a289aa90f1f3674708d425e28e909ff2bc669d3aeadfd203cbed08beb26ba6bf6a4069b49dc
║  35b1939c16535f75adc4ef848206d2b6b96dbbdcb0df23fb30a73d06ede2c5857db09c604e84be824954b27b6a13004e4a2f7913250496d561a55ecf539891c6
║  03bee84bdf91c76553c1c924585ca8354e3c2c1dcdc37f71a62fd5fec632df9055909dd4f11f35ab9502be018733af333f903bcc5ad804d8f02e696e5227b950
║  6609a76b5bb7672b602f1c56a81e5b130cf1de28d77af28fbce509b98f94b8645a202104fec679e31914e7a0d10913e914e6d92dd6c55554d76043d0589348d6
║  1c1d5ba4b8e91297a3a22f46639705c33dd1144072c6e5693e8a88d498c1abf0a307bc8675ae3d5847c7b60dc6574bff88b97440acceee2bfaeb67a57743c0a6
║  f79755f9f93869614f077823b2715050325b923415a641d12eda65415e121ffcd6801ff21cd5eadbdd99fff7c06c0e6f3265d4a5b8b91446ac5747d5ba4e573d
║  1019b840120c9c7797d639d6fe1ca9428febd91d7b9c8ea5d62115de68c98c7242041e4a460595e503cdc0cfa687c1dd963f0b7aeaf34161f9eb478c84bcfbf0
║  d666bf5f96933de24c07f0015e05b1fca1d591c0f06f75770bec52dcbc2090c9cde1d171fc2a150b70aad8dcadce69a2ca614ede58c01b754c122fdaffb57c49
║  9b4d1e36a826d96410f747fdba21e65afc578af201d216362b4cf6104d250a14c5e892cecf29799e2b2f03c24a1f58fb74df764fe66ae5165925c736fc3f0445
║  20a2e6533e36072cb445108ee52d18901f619df30d11d18102e68c3322f5e4afa9c8bab0c4604bea08640a303a9330f67df6932af958622487be76aef30e0f0b
║  09b7659538ed791c9f6c3bf0446fdb76ced351ae38c67bc87f4888dc10ac935453c4c17aff1be6a4adad0b770cb4ea3e6c23f96d71d33912dda1c43a3bb90087
║  7c6ab93ceeb1ec148a0da7fd500109b0b2991b9a43025a1c1053d299f8a48738181d95fa4557ddef721c76aeee3f82664a078b19ab34d35086b88879cf68114b
║  f8d4722ccbdfeecc04ec22e271ea11d0e09bac710f2f8c3d9937580eacc553040750d9ff373c2974e0465b6a2c5373f8aa9a395ec68f7f7095d19fc498c7dddd
║  7a81408082313744a0e189d023fcceab2f48f56ab5f0cb1150b7e4c9ff71d8c07e84b10b9b9a383dc145a0b049c78596044f7f78972f69ce263e7dfb63220259
║  81cb9f310e0c211e1315163eed8ace7601d9ce909ba86208e4e8ea25595cd7c56447717c57e2f0374d40bc09ed720b6c9acbad3b659905a09146b892aacf6ebc
║  a15ff23c54b3ef94694ac082728cac96a9f1dee6f2cfafb63156623642d87fc59cd5828c2d445b86f17559b82e8cb284fb076195f51a84961c8d587972a1122d
║  250b024674504d82802e7264190419da10811ed5153f9f7fe182a77522d6e65be22b7a50fd3855567b8dd8bf520a3d2e1b010dc0463242e8a83a97408f58dd9b
║  9092de025f546947999a9a32a4ba11280d53a8692ba312fe1efe1234e48b98cf5c9f647039ab8f04636c48babd5160731680f3053740e79469bce113e414098b
║  a465f64a4997cc9d9677e51489fa0e00f566b2bffc5c435301d018540f73d8d43307fff7f5de320972dc7cc6575fcbdbefbbd5c9749149f2ffc937bb59542609
║  42cfc7610ffb88228b57b49e65e0a7de0ae17afae198e7614b8871865f1e8d0a102695d8287b3069b2fdd5121037da8e2b9b1c0326a624268746180c7f4d4c5f
║  687a7079d99cd2c2cec7a19fba40c5aabfb60a1fc947afd3801803f12d969a0c0278e7f88db161387bda0d57dde1bbc8b1a02c800f1970f13f4d335d67dae1ce
║  60b64df7e529a5a92a60df43872151ded7ecb0e140b88af983fe9e601a62eff4d8735cc38214f33b7a8df47bae03f497d8849bba99a1d9a29053c8602ef95b0a
║  e4e35f8e68d12effe1f6925571830a444327277f5ca5c52a90c030f170269744372b58971b309d9dd1d482ba1bf0d33eaf890725981f4fff2533a0e855fd23bc
║  354bf97d80cfc4f28c0c805d418b1ca9291a61634f0512254b64d8b23322855e635979c8c48759cdd8b268b600678befda4d30db9259bcbbe22edfa6e6092885
║  de24956c57e674ba2057e5684e27eb171f91ef5fb934724c81216ab4a5eaee53f693529fa860fbe9a50818a96808830033f4489bc4066453247b76fad73f5c6e
║  282f210e5c66507c08654a47d8431e87d04836dfbecc90fd816b4b55cc4ea4cdea7902b76f6b2d733466ca45323be319f0e866e3721882415871fecba03e5484
║  175c61bf2cdf2ede15aa5ea08d154b2108e16d7520322d383b7b1cef984959bee053fac168d69b59bcba57bd277bf0a0e1f104696fceb3bf024c41b717e6256e
║  25bf9a32be2cfa247a62c68d6b709ff7ad6c8b94eaf2dc193f5e7ff084023e954ab93cc61d9febfe69552eb4dcda279b48a4f8afb050628f78647eb9c908fb78
║  7489f3cd50046bec4223187af28a29f280c6dd191ecfc71ed738985f4e998b17ece9117090b242a4ebd4da5f139eb846a3f88b91a99061478add84a2a88541af
║  93a93f7f416b7f8343489b9487452e71ec7b20d6666b6c21ae9a710caf472d2a5a486264054d05f9a451263c6139820b33f73cc60f07932f7ab054fb99bd0f6e
║  da1f78866cdbd253aeb6f052c2261ea79d1e877dc64b439969877b3321c1f468dbd507db5ebf9b6ef99811bc9a34e0efb978e61058915ea4d51946a9978d5eae
║  69912120866c4a18aa1e2981e2f2fb801a7d2fced5869e3d686291e190b7faca5d214c2a4b3c7abb1eb42d01d6acefe307cb19581276355fa8d68f22c039ed8d
║  a85bc227407f0199117b064547ab3c90ed9658252974a85829488fe60dc0b081091ebdef892e993774b1bbd3659263262f5271c09ce16b53449c6596c54bc3a7
║  413ad62f97eb1fe48b4a818b8e8e6a8ef54f32dab115c50829cb259788da4f71dd3c9792b49e940518d3db26d18198bcd6e6a73fcd6face8e204d4fa242820c0
║  4f4796b93e1aaecbdfde96e9654d8cb5f326d9ff8dc67cab2286745b204f76c97be4c527b2a0d47faf48588ac560da724b2cc5696c941c6affb7d596f4ca801c
║  8bf99674fbf9e71f87316fbcbad088dd0526ce8553cfc582a462cce456d18d28bab60f7ab0a7b7426ea639dc53ba245ae601cf6b3abddba3bebdf159793d0759
║  a9fd130f601db109f4961d6a14047743ef13952a4a7f42388aefbae8ac3eae1a027532a6ff8dca82e8471b63cbdde2b6fc96adf40c8a6872cdf9dddd11bc8299
║  d5aa8d0ccda5833bc0e4911b15eb287fe506d32e48ca1f6cfd30ed42a2055ab96ee8dd9ac27e063d12c340e6405b6dcdeced7a8f1fd2399b90f8542dd6d1851b
║  98d5d5f06122519e003c1826083c126d2070826a6c60372f3cfd56be39fdf33347fa96f5a7721d427cfed0335205d153a0464648a3cbddd07162cf23fb735860
║  b0663bbe9c42c2347def7c1b54269685c30b926ee3a5694792ebab9f338f5a87c12a4bc78e0e88e0f5082547b510df7a60b33cd0790ef35ee85d44ba8a1086f2
║  279b5c757cc6beaf198739ddff51acd517ecce6d77a6c719c2543f0e87e48b95dd4f421e2582d221fe21bfcd57be819ab4634b4d7aeb8ad3c31d2e018e06a292
║  30f21a3196d0423c38590523437651e91555b2c55da9e454c184e832c4c68f565f39f541f9aa297e78795868e40b542d20f635cc87f5f001cc91f126a2b8301c
║  17abcead73eb9acf212083a589230fc07f1ee7967af01beb0a8338c9a03b1076e4c524c7e52679d2cc83c720e8d986d376129a872773f932e74268503d53ee8b
║  36613db900e986c99ab4f020712903b4d9a407aa8ab5e8e8a2a35f85c0a7d222eef977ddcca7b27309a594933ff22ee2dd31841fe3dbf1ea3e662440663a0f3a
║  1e7feaf700679c27bf68c063ea097eeebdf51f97c8083c583b056f9e5c6ef388ca25a386c11f1ae925cbd7bbf86c2a0627d8f00ad83c7eedcccc61097cfb638b
║  2622b26052f0bca0aad2784fd465b193b417539b6979e2ed02b147dec2a353a9cfbfd9ab14d96ff2fc27827689f9131fa60362dd14d5d5e350ec20d9095507a7
║  c1a7d4e93e9d6de16a3af8b389c26021998c086607d4caf67b38fb2466f548999f88bb98976001a4ab3a4bc0d058dafc894acda94642c7951d6c6c77fecbc655
║  698d96ee77bd7bcac484acab97ef5b3cef738ff99e7234e01c94ef99f0b0e4f2052034f3c673506b5152a85134b7705cb442f98102e7fc8451d9f85a4b71703c
║  9a70aac34b400c80d66136a2cc60348a8e09fa3b48b99f5dad672a838843eb5f952258763542b5b3ac356badabdc676a5d8e83d3a5f4dbcf3c9f6c2cbf4d1572
║  5318722bbcc871aea6990c20d38d3258912bfec334d181971cd416feca7caefe34d775a4bceb2146d79ab874d4cf08b1324434cd4587ae5162b9d10d0ddd35b1
║  83909499e4081b203b4f526484f6f8565a81a3b4cdd3d40d2470adb5cd1b2146acd9ecf10e1522305f98d90a6571767b8990c5c61361629091b3cfe700000000
║  0000000000000000000000050f171d242b343c
╚═══ 1 ═══╝
*/
