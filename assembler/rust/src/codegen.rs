/*
UAGL ─ codegen.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Main code generator — a faithful port of the `AArch64Generator` class:
//! `gen`, `_dispatch`, `_emit_file_header`, `_emit_file_footer`,
//! `_global_emit_shape`, `_emit_global`, `_begin_function`, `_end_block`,
//! `_emit_local_decl`, `_emit_zero_block`, `_emit_assign`, `_emit_return`,
//! `_emit_tuple_recv`, `_emit_simple_cmp`, `_split_top_level`, `_emit_if`,
//! `_emit_else`, `_emit_loop`, plus the two unused-but-ported helper
//! methods `_struct_field_type` / `_array_field_stride`.

use crate::call::{emit_call, emit_scope};
use crate::expr::{emit_load_value, emit_struct_base_addr};
use crate::func_state::FuncState;
use crate::helpers::{
    aarch64_addsub_imm_lines, decode_uagl_string, parse_condition, parse_params, strip_outer_parens,
    try_parse_base0,
};
use crate::tables::{GLOBAL_TABLE, STRUCT_TABLE};
use crate::types::{compute_struct_layout, dict_set, elem_log2, field_offset, field_type};
use crate::token::{Token, TK};
use once_cell::sync::Lazy;
use regex::Regex;

fn re(pat: &str) -> Regex {
    Regex::new(pat).unwrap_or_else(|e| panic!("bad regex {pat:?}: {e}"))
}

#[derive(Debug, Clone)]
pub struct GlobalDecl {
    pub name: String,
    pub r#type: String,
    pub value: Option<String>,
}

#[derive(Debug, Clone)]
pub struct StructBuilder {
    pub name: String,
    pub fields: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub enum BlockCtx {
    Function {
        name: String,
    },
    If {
        else_label: String,
        end_label: String,
        else_emitted: bool,
    },
    Else {
        end_label: String,
    },
    Loop {
        top_label: String,
        end_label: String,
    },
}

pub struct AArch64Generator {
    pub source_name: String,
    pub out: Vec<String>,
    pub func: Option<FuncState>,
    pub in_struct: bool,
    pub in_module: bool,
    pub block_stack: Vec<BlockCtx>,
    pub globals: Vec<GlobalDecl>,
    pub structs: Vec<StructBuilder>,
    rodata_strings: Vec<(String, Vec<u8>, String)>,
    pending_if_end: Option<String>,
    #[allow(dead_code)]
    spill_idx: usize,
}

impl AArch64Generator {
    pub fn new(source_name: String) -> Self {
        AArch64Generator {
            source_name,
            out: Vec::new(),
            func: None,
            in_struct: false,
            in_module: false,
            block_stack: Vec::new(),
            globals: Vec::new(),
            structs: Vec::new(),
            rodata_strings: Vec::new(),
            pending_if_end: None,
            spill_idx: 0,
        }
    }

    #[allow(dead_code)]
    fn struct_field_type(&self, struct_name: &str, field_name: &str) -> Option<String> {
        let sname = struct_name.trim_start_matches('@');
        for s in &self.structs {
            if s.name == sname {
                for (fname, ftype) in &s.fields {
                    if fname == field_name {
                        return Some(ftype.clone());
                    }
                }
            }
        }
        None
    }

    #[allow(dead_code)]
    fn array_field_stride(&self, struct_name: &str, field_name: &str, default_elem: &str) -> (String, i64) {
        let ftype = self.struct_field_type(struct_name, field_name);
        let elem = match &ftype {
            Some(t) if t.contains('[') => t[..t.find('[').unwrap()].to_string(),
            _ => default_elem.to_string(),
        };
        let log2 = match elem.as_str() {
            "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => 0,
            "UINT16" | "U16" | "INT16" | "S16" => 1,
            "UINT32" | "U32" | "INT32" | "S32" | "FLOAT" => 2,
            _ => 3,
        };
        (elem, log2)
    }

    fn emit(&mut self, line: impl Into<String>) {
        self.out.push(line.into());
    }

    pub fn gen(&mut self, tokens: &[Token]) -> String {
        self.emit_file_header();

        let mut cur_struct: Option<String> = None;
        for tok in tokens {
            match tok.kind {
                TK::StructDef => {
                    let name = tok.data.name.clone().unwrap_or_default();
                    STRUCT_TABLE.lock().unwrap().entry(name.clone()).or_default();
                    cur_struct = Some(name);
                }
                TK::Field => {
                    if let Some(cs) = &cur_struct {
                        let fname = tok.data.name.clone().unwrap_or_default();
                        let ftype = tok.data.r#type.clone().unwrap_or_default();
                        let mut table = STRUCT_TABLE.lock().unwrap();
                        let entry = table.entry(cs.clone()).or_default();
                        dict_set(entry, fname, ftype);
                    }
                }
                TK::BlockClose => {
                    if cur_struct.is_some() {
                        cur_struct = None;
                    }
                }
                _ => {}
            }
        }

        for tok in tokens {
            if self.pending_if_end.is_some() && tok.kind != TK::Else && tok.kind != TK::Comment {
                let label = self.pending_if_end.take().unwrap();
                self.emit(format!("{}:", label));
            }
            self.dispatch(tok);
        }
        if let Some(label) = self.pending_if_end.take() {
            self.emit(format!("{}:", label));
        }

        self.emit_file_footer();
        self.out.join("\n")
    }

    fn dispatch(&mut self, tok: &Token) {
        match tok.kind {
            TK::Pragma => {
                let value = tok.data.value.as_deref().unwrap_or("");
                self.emit(format!("\t// #PRAGMA {}", value));
            }
            TK::Comment => {
                let text = tok.data.text.as_deref().unwrap_or("");
                let text = text.trim_matches(|c: char| c == '/' || c == '*' || c == ' ');
                self.emit(format!("\t// {}", text));
            }
            TK::ModuleOpen => {
                self.in_module = true;
                let name = tok.data.name.as_deref().unwrap_or("");
                self.emit(format!("\n\t// MODULE: {}", name));
            }
            TK::StructDef => {
                self.in_struct = true;
                let name = tok.data.name.clone().unwrap_or_default();
                self.structs.push(StructBuilder {
                    name: name.clone(),
                    fields: Vec::new(),
                });
                self.emit(format!("\t// STRUCT {}", name));
            }
            TK::Field => {
                if self.in_struct {
                    if let Some(last) = self.structs.last_mut() {
                        let fname = tok.data.name.clone().unwrap_or_default();
                        let ftype = tok.data.r#type.clone().unwrap_or_default();
                        dict_set(&mut last.fields, fname, ftype);
                    }
                }
            }
            TK::Global => {
                let data = GlobalDecl {
                    name: tok.data.name.clone().unwrap_or_default(),
                    r#type: tok.data.r#type.clone().unwrap_or_default(),
                    value: tok.data.value.clone(),
                };
                self.emit_global(data);
            }
            TK::FuncDef => self.begin_function(tok),
            TK::BlockClose => self.end_block(),
            TK::VarDecl => {
                if self.func.is_some() {
                    let name = tok.data.name.clone().unwrap_or_default();
                    let utype = tok.data.r#type.clone().unwrap_or_default();
                    let value = tok.data.value.clone().unwrap_or_else(|| "0".to_string());
                    self.emit_local_decl(&name, &utype, &value);
                }
            }
            TK::Assign => {
                if self.func.is_some() {
                    let target = tok.data.target.clone().unwrap_or_default();
                    let value = tok.data.value.clone().unwrap_or_default();
                    self.emit_assign(&target, &value);
                }
            }
            TK::Return => {
                if self.func.is_some() {
                    let value = tok.data.value.clone().unwrap_or_else(|| "0".to_string());
                    self.emit_return(&value);
                }
            }
            TK::TupleRecv => {
                if self.func.is_some() {
                    let var1 = tok.data.var1.clone().unwrap_or_default();
                    let var2 = tok.data.var2.clone().unwrap_or_default();
                    let func = tok.data.func.clone().unwrap_or_default();
                    let args = tok.data.args.clone().unwrap_or_default();
                    self.emit_tuple_recv(&var1, &var2, &func, &args);
                }
            }
            TK::If => {
                if self.func.is_some() {
                    let cond = tok.data.cond.clone().unwrap_or_default();
                    self.emit_if(&cond);
                }
            }
            TK::Else => {
                if self.func.is_some() {
                    self.emit_else();
                }
            }
            TK::Loop => {
                if self.func.is_some() {
                    let cond = tok.data.cond.clone().unwrap_or_default();
                    self.emit_loop(&cond);
                }
            }
            TK::Call => {
                if self.func.is_some() {
                    let func = tok.data.func.clone().unwrap_or_default();
                    let args = tok.data.args.clone().unwrap_or_default();
                    emit_call(&func, &args, self.func.as_ref(), &mut self.out);
                }
            }
            TK::Barrier => {
                self.emit("\tDSB\tSY");
                self.emit("\tISB");
            }
            TK::Scope => {
                if self.func.is_some() {
                    let args = tok.data.args.clone().unwrap_or_default();
                    emit_scope(&args, self.func.as_ref(), &mut self.out);
                }
            }
            TK::Validate => {
                if self.func.is_some() {
                    let args = tok.data.args.clone().unwrap_or_default();
                    static SEP_RE: Lazy<Regex> = Lazy::new(|| re(r"\s*─\s*"));
                    let arg_list: Vec<String> = SEP_RE
                        .split(&args)
                        .map(|a| a.trim().to_string())
                        .filter(|a| !a.is_empty())
                        .collect();
                    for (i, a) in arg_list.iter().take(4).enumerate() {
                        emit_load_value(a, &format!("X{}", i), self.func.as_ref(), &mut self.out, "UINT64");
                    }
                    self.emit("\tSMC\t#0");
                }
            }
            TK::Nop => {
                self.emit("\tNOP");
            }
            _ => {}
        }
    }

    // ── File header ─────────────────────────────────────────────────────

    fn emit_file_header(&mut self) {
        self.emit("// Generated by UAGL v3 → AArch64 Assembler");
        self.emit(format!("// Source: {}", self.source_name));
        self.emit("// AArch64 GNU assembly (AArch64 ELF)");
        self.emit("");
        self.emit("\t.arch\tarmv8-a");
        self.emit("\t.text");
        self.emit("");
    }

    fn emit_file_footer(&mut self) {
        if !self.globals.is_empty() {
            self.emit("\n\t.section\t.data");
            let mut current_section = ".data".to_string();
            let globals = self.globals.clone();
            for g in &globals {
                let name = &g.name;
                let utype = &g.r#type;
                let val = g
                    .value
                    .clone()
                    .filter(|v| !v.is_empty())
                    .unwrap_or_else(|| "0".to_string());
                let val = val.trim().to_string();

                let mut want_section = ".data".to_string();
                if utype.contains('[')
                    && ((val.starts_with('[') && val.ends_with(']'))
                        || (val.starts_with('{') && val.ends_with('}'))
                        || (val.starts_with('"') && val.ends_with('"')))
                {
                    want_section = ".rodata".to_string();
                } else if !utype.contains('[') {
                    if let Some(n) = try_parse_base0(&val) {
                        if n != 0 {
                            want_section = ".rodata".to_string();
                        }
                    }
                }
                if want_section != current_section {
                    self.emit(format!("\t.section\t{}", want_section));
                    current_section = want_section;
                }

                let is_array = utype.contains('[');
                let (mut elem_sz, mut directive, mut align_log2);
                let elem_t: String;
                if is_array {
                    elem_t = utype[..utype.find('[').unwrap()].trim().to_string();
                    let shape = Self::global_emit_shape(&elem_t);
                    elem_sz = shape.0;
                    directive = shape.1;
                    align_log2 = shape.2;
                } else {
                    elem_t = utype.trim().to_string();
                    let shape = Self::global_emit_shape(&elem_t);
                    elem_sz = shape.0;
                    directive = shape.1;
                    align_log2 = 3;
                }

                if STRUCT_TABLE.lock().unwrap().contains_key(&elem_t) {
                    let (_, struct_sz) = compute_struct_layout(&elem_t);
                    elem_sz = struct_sz;
                    align_log2 = 3;
                    directive = ".skip";
                    let _ = directive;
                }

                self.emit(format!("\t.global\t{}", name));
                self.emit(format!("\t.align\t{}", align_log2));
                self.emit(format!("{}:", name));

                if is_array
                    && matches!(elem_t.as_str(), "U8" | "UINT8" | "CHAR" | "INT8" | "I8" | "BOOL")
                    && val.starts_with('"')
                    && val.ends_with('"')
                    && val.chars().count() >= 2
                {
                    let inner = crate::helpers::drop_first_last_char(&val);
                    let mut decoded = decode_uagl_string(&inner);
                    let mut declared: i64 = 1;
                    static COUNT_RE: Lazy<Regex> = Lazy::new(|| re(r"\[(\d+)\]"));
                    if let Some(caps) = COUNT_RE.captures(utype) {
                        declared = caps[1].parse().unwrap_or(1);
                    }
                    if !decoded.contains(&0u8) && (decoded.len() as i64) < declared {
                        decoded.push(0);
                    }
                    if (decoded.len() as i64) > declared {
                        decoded.truncate(declared.max(0) as usize);
                    }
                    let bytes_str = decoded
                        .iter()
                        .map(|b| format!("0x{:02x}", b))
                        .collect::<Vec<_>>()
                        .join(", ");
                    self.emit(format!("\t.byte\t{}\t// {}", bytes_str, val));
                    if (decoded.len() as i64) < declared {
                        self.emit(format!("\t.zero\t{}", declared - decoded.len() as i64));
                    }
                    continue;
                }

                if is_array
                    && ((val.starts_with('[') && val.ends_with(']'))
                        || (val.starts_with('{') && val.ends_with('}')))
                {
                    let inner = crate::helpers::drop_first_last_char(&val);
                    let elems: Vec<String> = inner
                        .split(',')
                        .map(|e| e.trim().to_string())
                        .filter(|e| !e.is_empty())
                        .collect();
                    let mut declared: i64 = 1;
                    static COUNT_RE: Lazy<Regex> = Lazy::new(|| re(r"\[(\d+)\]"));
                    if let Some(caps) = COUNT_RE.captures(utype) {
                        declared = caps[1].parse().unwrap_or(1);
                    }
                    let take_n = declared.max(0) as usize;
                    for e in elems.iter().take(take_n) {
                        match try_parse_base0(e) {
                            Some(n) => self.emit(format!("\t{}\t{}", directive, n)),
                            None => self.emit(format!("\t{}\t0  // unparsed: {}", directive, e)),
                        }
                    }
                    let taken = elems.len().min(take_n) as i64;
                    if declared > taken {
                        self.emit(format!("\t.zero\t{}", (declared - taken) * elem_sz));
                    }
                    continue;
                }

                if !is_array && STRUCT_TABLE.lock().unwrap().contains_key(&elem_t) {
                    self.emit(format!("\t.zero\t{}\t// struct {} ({}B)", elem_sz, elem_t, elem_sz));
                    continue;
                }

                if is_array {
                    static COUNT_RE: Lazy<Regex> = Lazy::new(|| re(r"\[(\d+)\]"));
                    let count: i64 = COUNT_RE
                        .captures(utype)
                        .and_then(|c| c[1].parse().ok())
                        .unwrap_or(1);
                    let n = try_parse_base0(&val).unwrap_or(0);
                    if n == 0 {
                        self.emit(format!("\t.zero\t{}\t// {}", count * elem_sz, utype));
                    } else {
                        self.emit(format!("\t{}\t{}\t// {}[0]", directive, n, utype));
                        if count > 1 {
                            self.emit(format!("\t.zero\t{}", (count - 1) * elem_sz));
                        }
                    }
                    continue;
                }

                match try_parse_base0(&val) {
                    Some(n) => self.emit(format!("\t.quad\t{}\t// {}", n, utype)),
                    None => {
                        if let Some(sym) = val.strip_prefix('&') {
                            let sym = sym.trim();
                            static SYM_RE: Lazy<Regex> = Lazy::new(|| re(r"^[A-Za-z_]\w*$"));
                            if SYM_RE.is_match(sym) {
                                self.emit(format!("\t.quad\t{}\t// {} = &{}", sym, utype, sym));
                                continue;
                            }
                        }
                        self.emit(format!("\t.quad\t0  // {}", val));
                    }
                }
            }
        }

        if !self.rodata_strings.is_empty() {
            self.emit("\n\t.section\t.rodata");
            let entries = self.rodata_strings.clone();
            for (label, payload, original) in &entries {
                self.emit("\t.align\t0");
                self.emit(format!("{}:", label));
                let bytes_str = payload
                    .iter()
                    .map(|b| format!("0x{:02x}", b))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.emit(format!("\t.byte\t{}\t// {}", bytes_str, original));
            }
        }

        self.emit("\n\t.end");
        self.emit("");
    }

    fn global_emit_shape(elem_t: &str) -> (i64, &'static str, i64) {
        match elem_t {
            "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => (1, ".byte", 0),
            "UINT16" | "U16" | "INT16" | "S16" => (2, ".short", 1),
            "UINT32" | "U32" | "INT32" | "S32" | "FLOAT" => (4, ".word", 2),
            _ => (8, ".quad", 3),
        }
    }

    // ── Global variable ─────────────────────────────────────────────────

    fn emit_global(&mut self, data: GlobalDecl) {
        let name = data.name.clone();
        let typ = data.r#type.trim().to_string();
        static LEAD_TYPE_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*\["));
        let elem = LEAD_TYPE_RE
            .captures(&typ)
            .map(|c| c[1].to_string())
            .unwrap_or_else(|| typ.clone());
        GLOBAL_TABLE.lock().unwrap().insert(name.clone(), elem);
        self.emit(format!("\t// global: {} : {}", name, typ));
        self.globals.push(data);
    }

    // ── Function ─────────────────────────────────────────────────────────

    fn begin_function(&mut self, tok: &Token) {
        let name = tok.data.name.clone().unwrap_or_default();
        let params_raw = tok.data.params_raw.clone().unwrap_or_default();
        let (params, ret_type) = parse_params(&params_raw);

        self.func = Some(FuncState::new(name.clone(), params.clone(), ret_type.clone()));
        self.block_stack.clear();

        let is_header = self.source_name.ends_with(".h") || self.source_name.contains(".h.");
        if is_header {
            self.emit(format!("\n\t.weak\t{}  // header decl", name));
        } else {
            self.emit(format!("\n\t.global\t{}", name));
        }
        self.emit(format!("\t.type\t{}, %function", name));
        self.emit(format!("{}:", name));
        self.emit(format!("\t// params: {}  ret: {}", py_repr_params(&params), ret_type));

        self.emit("\tSTP\tX29, X30, [SP, #-16]!");
        self.func.as_mut().unwrap().stack_alloc_idx = self.out.len() as i64;
        self.emit("");
        self.emit("\tMOV\tX29, SP");

        self.spill_idx = self.out.len();
        for (i, (pname, ptype)) in params.iter().take(8).enumerate() {
            let off = self.func.as_mut().unwrap().alloc_local(pname, ptype);
            self.emit(format!("\tSTR\tX{}, [X29, #{}]\t// spill param {}", i, off, pname));
        }

        self.block_stack.push(BlockCtx::Function { name });
    }

    fn end_block(&mut self) {
        if self.in_struct {
            self.in_struct = false;
            return;
        }
        if self.block_stack.is_empty() {
            return;
        }
        let ctx = self.block_stack.pop().unwrap();
        match ctx {
            BlockCtx::Function { name } => {
                if let Some(func) = &self.func {
                    if func.stack_alloc_idx >= 0 && func.stack_size != 0 {
                        let aligned = (func.stack_size + 15) & !15;
                        let lines = aarch64_addsub_imm_lines(
                            "SUB",
                            "SP",
                            "SP",
                            aligned,
                            &format!("// alloc {}B locals", aligned),
                        );
                        self.out[func.stack_alloc_idx as usize] = lines.join("\n");
                    }
                }
                self.emit(format!("\n.{}_return:", name));
                if let Some(func) = &self.func {
                    if func.stack_size != 0 {
                        let aligned = (func.stack_size + 15) & !15;
                        for ln in aarch64_addsub_imm_lines("ADD", "SP", "SP", aligned, "// free locals") {
                            self.emit(ln);
                        }
                    }
                }
                self.emit("\tLDP\tX29, X30, [SP], #16");
                self.emit("\tRET");
                self.emit(format!("\t.size\t{}, . - {}", name, name));
                self.func = None;
                self.in_module = false;
            }
            BlockCtx::If {
                end_label,
                else_label,
                else_emitted,
            } => {
                if !else_emitted {
                    self.emit(format!("\tB\t{}", end_label));
                    self.emit(format!("{}:", else_label));
                    self.pending_if_end = Some(end_label);
                } else {
                    self.emit(format!("{}:", end_label));
                }
            }
            BlockCtx::Else { end_label } => {
                self.emit(format!("{}:", end_label));
            }
            BlockCtx::Loop { top_label, end_label } => {
                self.emit(format!("\tB\t{}", top_label));
                self.emit(format!("{}:", end_label));
            }
        }
    }

    // ── Local variable ──────────────────────────────────────────────────

    fn emit_local_decl(&mut self, name: &str, utype: &str, val: &str) {
        if self.func.is_none() {
            return;
        }
        if !self.func.as_ref().unwrap().locals.contains_key(name) {
            self.func.as_mut().unwrap().alloc_local(name, utype);
        }
        let off = self.func.as_ref().unwrap().offset_of(name).unwrap();
        self.emit(format!("\t// let {}: {} = {}", name, utype, val));

        static ARR_TYPE_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*\[\s*(\d+)\s*\]$"));
        let arr_caps = ARR_TYPE_RE.captures(utype.trim());

        if let Some(caps) = &arr_caps {
            if matches!(val.trim(), "0" | "{}" | "{ 0 }" | "") {
                let elem_t = caps[1].to_string();
                let n: i64 = caps[2].parse().unwrap_or(0);
                let total_bytes = n << elem_log2(&elem_t);
                self.emit_zero_block(off, total_bytes);
                return;
            }
        }

        let v = val.trim();
        if let Some(caps) = &arr_caps {
            let elem_name = &caps[1];
            if matches!(elem_name, "U8" | "UINT8" | "CHAR" | "INT8" | "I8" | "BOOL")
                && v.starts_with('"')
                && v.ends_with('"')
                && v.chars().count() >= 2
            {
                let n: i64 = caps[2].parse().unwrap_or(0);
                let inner = crate::helpers::drop_first_last_char(v);
                let mut decoded = decode_uagl_string(&inner);
                if !decoded.contains(&0u8) && (decoded.len() as i64) < n {
                    decoded.push(0);
                }
                if (decoded.len() as i64) > n {
                    decoded.truncate(n.max(0) as usize);
                }
                let label = self.func.as_ref().unwrap().next_label("strlit");
                self.rodata_strings.push((label.clone(), decoded.clone(), v.to_string()));
                self.emit(format!("\tADRP\tX10, {}", label));
                self.emit(format!("\tADD\tX10, X10, :lo12:{}", label));
                for ln in aarch64_addsub_imm_lines("ADD", "X11", "X29", off, "// &local = stack base") {
                    self.emit(ln);
                }
                self.emit(format!("\tMOV\tX12, #{}", decoded.len()));
                let tag = self.func.as_ref().unwrap().next_label("strlit_cp");
                self.emit(format!("{}:", tag));
                self.emit(format!("\tCBZ\tX12, {}_end", tag));
                self.emit("\tLDRB\tW9, [X10], #1");
                self.emit("\tSTRB\tW9, [X11], #1");
                self.emit("\tSUB\tX12, X12, #1");
                self.emit(format!("\tB\t{}", tag));
                self.emit(format!("{}_end:", tag));
                let tail = n - decoded.len() as i64;
                if tail > 0 {
                    self.emit_zero_block(off + decoded.len() as i64, tail);
                }
                return;
            }
        }

        let u = utype.trim();
        if STRUCT_TABLE.lock().unwrap().contains_key(u) && matches!(val.trim(), "0" | "{}" | "{ 0 }" | "") {
            let (_, total_bytes) = compute_struct_layout(u);
            self.emit_zero_block(off, total_bytes);
            return;
        }

        emit_load_value(val, "X9", self.func.as_ref(), &mut self.out, utype);
        self.emit(format!("\tSTR\tX9, [X29, #{}]", off));
    }

    fn emit_zero_block(&mut self, off: i64, total_bytes: i64) {
        if total_bytes <= 0 {
            return;
        }
        if total_bytes <= 256 {
            let mut pos = 0i64;
            while pos + 16 <= total_bytes {
                let cur = off + pos;
                if (-512..=504).contains(&cur) && cur % 8 == 0 {
                    self.emit(format!("\tSTP\tXZR, XZR, [X29, #{}]", cur));
                } else {
                    self.emit(format!("\tSTR\tWZR, [X29, #{}]", cur));
                    self.emit(format!("\tSTR\tWZR, [X29, #{}]", cur + 4));
                    self.emit(format!("\tSTR\tWZR, [X29, #{}]", cur + 8));
                    self.emit(format!("\tSTR\tWZR, [X29, #{}]", cur + 12));
                }
                pos += 16;
            }
            while pos + 8 <= total_bytes {
                let cur = off + pos;
                if (0..=32760).contains(&cur) && cur % 8 == 0 {
                    self.emit(format!("\tSTR\tXZR, [X29, #{}]", cur));
                } else {
                    self.emit(format!("\tSTR\tWZR, [X29, #{}]", cur));
                    self.emit(format!("\tSTR\tWZR, [X29, #{}]", cur + 4));
                }
                pos += 8;
            }
            while pos + 4 <= total_bytes {
                let cur = off + pos;
                self.emit(format!("\tSTR\tWZR, [X29, #{}]", cur));
                pos += 4;
            }
            while pos < total_bytes {
                let cur = off + pos;
                self.emit(format!("\tSTRB\tWZR, [X29, #{}]", cur));
                pos += 1;
            }
            return;
        }

        for ln in aarch64_addsub_imm_lines("ADD", "X10", "X29", off, "// zero-init cursor") {
            self.emit(ln);
        }
        for ln in aarch64_addsub_imm_lines("ADD", "X11", "X10", total_bytes, "// zero-init end") {
            self.emit(ln);
        }
        let top = self.func.as_ref().unwrap().next_label("zinit_top");
        let end = self.func.as_ref().unwrap().next_label("zinit_end");
        self.emit(format!("{}:", top));
        self.emit("\tCMP\tX10, X11");
        self.emit(format!("\tB.HS\t{}", end));
        self.emit("\tSTP\tXZR, XZR, [X10], #16");
        self.emit(format!("\tB\t{}", top));
        self.emit(format!("{}:", end));
    }

    // ── Assignment ───────────────────────────────────────────────────────

    fn emit_assign(&mut self, target: &str, val: &str) {
        let target = target.trim().to_string();
        let mut val = val.trim().to_string();

        if val == "─" {
            static SIMPLE_VAR_RE: Lazy<Regex> = Lazy::new(|| re(r"^\w+$"));
            static ARRAY_ELEM_RE: Lazy<Regex> = Lazy::new(|| re(r"^\w+\[[^\]]+\]$"));
            static STRUCT_FIELD_RE: Lazy<Regex> =
                Lazy::new(|| re(r"^\w+\s*─\s*△\s*\w+(\[[^\]]+\])?$"));
            if SIMPLE_VAR_RE.is_match(&target)
                || ARRAY_ELEM_RE.is_match(&target)
                || STRUCT_FIELD_RE.is_match(&target)
            {
                val = format!("{} + 1", target);
            }
        }

        self.emit(format!("\t// {} = {}", target, val));
        emit_load_value(&val, "X9", self.func.as_ref(), &mut self.out, "UINT64");

        static FIELD_SUB_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*─\s*△\s*(\w+)\s*\[([^\]]+)\]$"));
        if let Some(caps) = FIELD_SUB_RE.captures(&target) {
            let obj = caps[1].to_string();
            let field = caps[2].to_string();
            let idx = caps[3].trim().to_string();
            let obj_t = self
                .func
                .as_ref()
                .map(|f| f.type_of(&obj))
                .unwrap_or_else(|| "@".to_string());
            let (elem, log2) = crate::types::struct_field_elem_stride(&obj_t, &field, "INT32");
            let f_off = field_offset(&obj_t, &field);
            self.emit("\tSTR\tX9, [SP, #-16]!");
            emit_struct_base_addr(&obj, &obj_t, "X11", self.func.as_ref(), &mut self.out);
            if f_off != 0 {
                for ln in aarch64_addsub_imm_lines("ADD", "X11", "X11", f_off, &format!("// .{} offset", field)) {
                    self.emit(ln);
                }
            }
            emit_load_value(&idx, "X10", self.func.as_ref(), &mut self.out, "UINT64");
            self.emit("\tLDR\tX9, [SP], #16");
            match elem.as_str() {
                "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => {
                    self.emit(format!("\tSTRB\tW9, [X11, X10]\t// .{}[idx] byte", field));
                }
                "UINT32" | "U32" | "INT32" | "S32" | "FLOAT" => {
                    self.emit(format!("\tSTR\tW9, [X11, X10, LSL #{}]\t// .{}[idx] 32b", log2, field));
                }
                _ => {
                    self.emit(format!("\tSTR\tX9, [X11, X10, LSL #{}]\t// .{}[idx] {}", log2, field, elem));
                }
            }
            return;
        }

        static FIELD_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\s*─\s*△\s*(\w+)$"));
        if let Some(caps) = FIELD_RE.captures(&target) {
            let obj_name = caps[1].to_string();
            let field_name = caps[2].to_string();
            let obj_t = self
                .func
                .as_ref()
                .map(|f| f.type_of(&obj_name))
                .unwrap_or_else(|| "@".to_string());
            let f_off = field_offset(&obj_t, &field_name);
            let ftype = field_type(&obj_t, &field_name);
            emit_struct_base_addr(&obj_name, &obj_t, "X10", self.func.as_ref(), &mut self.out);
            if f_off != 0 {
                for ln in aarch64_addsub_imm_lines(
                    "ADD",
                    "X10",
                    "X10",
                    f_off,
                    &format!("// .{} offset", field_name),
                ) {
                    self.emit(ln);
                }
            }
            let mut inner = ftype.trim_start_matches('@').trim().to_string();
            if let Some(i) = inner.find('[') {
                inner = inner[..i].to_string();
            }
            match inner.as_str() {
                "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => {
                    self.emit(format!("\tSTRB\tW9, [X10]\t// .{} byte", field_name));
                }
                "UINT32" | "U32" | "INT32" | "S32" | "FLOAT" => {
                    self.emit(format!("\tSTR\tW9, [X10]\t// .{} 32b", field_name));
                }
                _ => {
                    self.emit(format!("\tSTR\tX9, [X10]\t// .{}", field_name));
                }
            }
            return;
        }

        static ARR_SUB_RE: Lazy<Regex> = Lazy::new(|| re(r"^(\w+)\[([^\]]+)\]$"));
        if let Some(caps) = ARR_SUB_RE.captures(&target) {
            let arr = caps[1].to_string();
            let idx = caps[2].trim().to_string();
            if arr == "mem" {
                self.emit("\tSTR\tX9, [SP, #-16]!");
                emit_load_value(&idx, "X10", self.func.as_ref(), &mut self.out, "UINT64");
                self.emit("\tLDR\tX9, [SP], #16");
                self.emit("\tSTR\tW9, [X10]\t// mem[addr] = val (MMIO 32b)");
                return;
            }
            self.emit("\tSTR\tX9, [SP, #-16]!");
            emit_load_value(&idx, "X10", self.func.as_ref(), &mut self.out, "UINT64");
            self.emit("\tLDR\tX9, [SP], #16");
            let off = self.func.as_ref().and_then(|f| f.offset_of(&arr));
            let arr_t: String;
            if let Some(off) = off {
                let t = self.func.as_ref().unwrap().type_of(&arr);
                if t.starts_with('@') || t == "PTR" {
                    self.emit(format!("\tLDR\tX11, [X29, #{}]\t// load ptr {}", off, arr));
                } else {
                    for ln in aarch64_addsub_imm_lines("ADD", "X11", "X29", off, "") {
                        self.emit(ln);
                    }
                }
                arr_t = t;
            } else {
                self.emit(format!("\tADRP\tX11, {}", arr));
                self.emit(format!("\tADD\tX11, X11, :lo12:{}", arr));
                arr_t = crate::types::global_array_elem_stride(&arr, "INT32").0;
            }
            let elem_t = if let Some(rest) = arr_t.strip_prefix('@') {
                rest.to_string()
            } else if let Some(i) = arr_t.find('[') {
                arr_t[..i].to_string()
            } else {
                arr_t.clone()
            };
            match elem_t.as_str() {
                "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => {
                    self.emit(format!("\tSTRB\tW9, [X11, X10]\t// {}[idx] byte", arr));
                }
                "INT32" | "UINT32" | "S32" | "U32" => {
                    self.emit(format!("\tSTR\tW9, [X11, X10, LSL #2]\t// {}[idx] 32b", arr));
                }
                _ => {
                    self.emit(format!("\tSTR\tX9, [X11, X10, LSL #3]\t// {}[idx] 64b", arr));
                }
            }
            return;
        }

        if let Some(func) = &self.func {
            if let Some(off) = func.offset_of(&target) {
                self.emit(format!("\tSTR\tX9, [X29, #{}]", off));
                return;
            }
        }

        static SYMBOL_RE: Lazy<Regex> = Lazy::new(|| re(r"^[A-Za-z_]\w*$"));
        if SYMBOL_RE.is_match(&target) {
            self.emit(format!("\tADRP\tX11, {}", target));
            self.emit(format!("\tADD\tX11, X11, :lo12:{}", target));
            self.emit("\tSTR\tX9, [X11]");
        }
    }

    // ── Return ───────────────────────────────────────────────────────────

    fn emit_return(&mut self, val: &str) {
        if val != "◇" && !val.trim().is_empty() {
            let ret_t = self
                .func
                .as_ref()
                .map(|f| f.ret_type.clone())
                .unwrap_or_else(|| "UINT64".to_string());

            if val.contains('‖') {
                let parts: Vec<String> = val.splitn(2, '‖').map(|p| p.trim().to_string()).collect();
                if parts.len() == 2 && !parts[0].is_empty() && !parts[1].is_empty() {
                    emit_load_value(&parts[1], "X9", self.func.as_ref(), &mut self.out, &ret_t);
                    self.emit("\tSTR\tX9, [SP, #-16]!\t// spill v2 across v1 eval");
                    emit_load_value(&parts[0], "X0", self.func.as_ref(), &mut self.out, &ret_t);
                    self.emit("\tLDR\tX1, [SP], #16\t// reload v2 into X1");
                    let fname = self
                        .func
                        .as_ref()
                        .map(|f| f.name.clone())
                        .unwrap_or_else(|| "unknown".to_string());
                    self.emit(format!("\tB\t.{}_return", fname));
                    return;
                }
            }
            emit_load_value(val, "X0", self.func.as_ref(), &mut self.out, &ret_t);
        }
        let fname = self
            .func
            .as_ref()
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "unknown".to_string());
        self.emit(format!("\tB\t.{}_return", fname));
    }

    fn emit_tuple_recv(&mut self, var1: &str, var2: &str, func: &str, args: &str) {
        let var1 = var1.trim().to_string();
        let var2 = var2.trim().to_string();
        let func = func.trim().to_string();
        self.emit(format!("\t// ← {} ─ {} ─ {} ○ {}", var1, var2, func, args));
        emit_call(&func, args, self.func.as_ref(), &mut self.out);
        for (tname, treg) in [(var2.as_str(), "X1"), (var1.as_str(), "X0")] {
            let off = self.func.as_ref().and_then(|f| f.offset_of(tname));
            if let Some(off) = off {
                self.emit(format!("\tSTR\t{}, [X29, #{}]\t// {} ← {}", treg, off, tname, treg));
            } else {
                self.emit(format!("\tADRP\tX11, {}", tname));
                self.emit(format!("\tADD\tX11, X11, :lo12:{}", tname));
                self.emit(format!("\tSTR\t{}, [X11]\t// {} ← {} (global)", treg, tname, treg));
            }
        }
    }

    // ── If/else ──────────────────────────────────────────────────────────

    fn emit_simple_cmp(&mut self, cond: &str, else_label: &str) {
        let cond = strip_outer_parens(cond);
        let (lhs, op, rhs) = parse_condition(&cond);
        emit_load_value(&lhs, "X9", self.func.as_ref(), &mut self.out, "UINT64");
        if rhs == "0" && (op == "╱" || op == "!=") {
            self.emit(format!("\tCBZ\tX9, {}", else_label));
        } else if rhs == "0" && (op == "△" || op == "==") {
            self.emit(format!("\tCBNZ\tX9, {}", else_label));
        } else {
            self.emit("\tSTR\tX9, [SP, #-16]!");
            emit_load_value(&rhs, "X10", self.func.as_ref(), &mut self.out, "UINT64");
            self.emit("\tLDR\tX9, [SP], #16");
            self.emit("\tCMP\tX9, X10");
            let branch = inverse_branch(&op);
            self.emit(format!("\t{}\t{}", branch, else_label));
        }
    }

    fn split_top_level(&self, s: &str, ch: char) -> Option<(String, String)> {
        let mut paren = 0i64;
        let mut bracket = 0i64;
        let chars: Vec<char> = s.chars().collect();
        for (i, &c) in chars.iter().enumerate() {
            match c {
                '(' => paren += 1,
                ')' => paren -= 1,
                '[' => bracket += 1,
                ']' => bracket -= 1,
                _ if paren == 0 && bracket == 0 && c == ch => {
                    let lhs: String = chars[..i].iter().collect::<String>().trim().to_string();
                    let rhs: String = chars[i + 1..].iter().collect::<String>().trim().to_string();
                    return Some((lhs, rhs));
                }
                _ => {}
            }
        }
        None
    }

    fn emit_if(&mut self, cond: &str) {
        if self.func.is_none() {
            return;
        }
        let else_label = self.func.as_ref().unwrap().next_label("else");
        let end_label = self.func.as_ref().unwrap().next_label("end");

        let cond_stripped = strip_outer_parens(cond);

        if let Some((a, b)) = self.split_top_level(&cond_stripped, '∧') {
            self.emit_simple_cmp(&a, &else_label);
            self.emit_simple_cmp(&b, &else_label);
        } else if let Some((a, b)) = self.split_top_level(&cond_stripped, '∨') {
            let body_label = self.func.as_ref().unwrap().next_label("orbody");
            let a_else = self.func.as_ref().unwrap().next_label("orelse");
            self.emit_simple_cmp(&a, &a_else);
            self.emit(format!("\tB\t{}", body_label));
            self.emit(format!("{}:", a_else));
            self.emit_simple_cmp(&b, &else_label);
            self.emit(format!("{}:", body_label));
        } else {
            self.emit_simple_cmp(&cond_stripped, &else_label);
        }

        self.block_stack.push(BlockCtx::If {
            else_label,
            end_label,
            else_emitted: false,
        });
    }

    fn emit_else(&mut self) {
        if let Some(end_label) = self.pending_if_end.take() {
            self.block_stack.push(BlockCtx::Else { end_label });
            return;
        }

        if self.block_stack.is_empty() {
            return;
        }
        let is_if = matches!(self.block_stack.last(), Some(BlockCtx::If { .. }));
        if !is_if {
            return;
        }
        let (end_label, else_label) = match self.block_stack.last().unwrap() {
            BlockCtx::If { end_label, else_label, .. } => (end_label.clone(), else_label.clone()),
            _ => unreachable!(),
        };
        self.emit(format!("\tB\t{}", end_label));
        self.emit(format!("{}:", else_label));
        let last = self.block_stack.last_mut().unwrap();
        *last = BlockCtx::Else { end_label };
    }

    // ── Loop ─────────────────────────────────────────────────────────────

    fn emit_loop(&mut self, cond: &str) {
        if self.func.is_none() {
            return;
        }
        let top_label = self.func.as_ref().unwrap().next_label("loop_top");
        let end_label = self.func.as_ref().unwrap().next_label("loop_end");

        self.emit(format!("{}:", top_label));

        let stripped = strip_outer_parens(cond);
        let (lhs, op, rhs) = parse_condition(&stripped);
        emit_load_value(&lhs, "X9", self.func.as_ref(), &mut self.out, "UINT64");

        if rhs == "0" && (op == "╱" || op == "!=") {
            self.emit(format!("\tCBZ\tX9, {}", end_label));
        } else if rhs == "0" && (op == "△" || op == "==") {
            self.emit(format!("\tCBNZ\tX9, {}", end_label));
        } else {
            self.emit("\tSTR\tX9, [SP, #-16]!");
            emit_load_value(&rhs, "X10", self.func.as_ref(), &mut self.out, "UINT64");
            self.emit("\tLDR\tX9, [SP], #16");
            self.emit("\tCMP\tX9, X10");
            let branch = inverse_branch(&op);
            self.emit(format!("\t{}\t{}", branch, end_label));
        }

        self.block_stack.push(BlockCtx::Loop { top_label, end_label });
    }
}

fn inverse_branch(op: &str) -> &'static str {
    match op {
        ">" => "B.LE",
        "<" => "B.GE",
        ">=" => "B.LT",
        "<=" => "B.GT",
        "==" => "B.NE",
        "!=" => "B.EQ",
        "△" => "B.NE",
        "╱" => "B.EQ",
        _ => "B.EQ",
    }
}

/// Render `[(name, type), ...]` the way Python's default list/tuple `repr`
/// would for the `// params: {params} ret: ...` debug comment (single
/// quotes, `, ` separators) — this only affects a comment's exact text.
fn py_repr_params(params: &[(String, String)]) -> String {
    let items: Vec<String> = params
        .iter()
        .map(|(n, t)| format!("('{}', '{}')", n, t))
        .collect();
    format!("[{}]", items.join(", "))
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ codegen.rs ◇
║  kapsam ─ 46586 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  921aee01a0b1ac0d1664e45f9f06d059199c9f90d08f5f734a449b6e6021da47ec38fa99e37fc9aa1df3518237bec78c1578308d451e26e3988300a9ce7db70d
║
║  4cf749d343db0a77d5c5fcc92f6b439fc59ef86c5e40aef288c6029065e4d2507e824e4de00d36dfa25329c943b3ac256a2873fefa44e4027f2c7224e5a0ecc6
║  6ddee27314f8842f9b1ab9a2cedb197439d4d888a0ef1e4198ddb7bae6b86dc54df9b3d67e415e02c9f06021945563f920bdf09511e9bca648132f652ec76310
║  3fee308eb9f41c0e5367757efcb1861dd03b019d913a97406ac097965dd62f81f28db88572dab60267694f885844ae7b85116f49c83a492e8fb46a839a1c7d23
║  d7cf9c9bc41d37624ebc8389355c6f0d14458528411d90131ad81a933c8568116520419986e720d87e34f761e6083d67d12cc252da29cf660a4887e754e7f014
║  3c41e0c1e631f7e403dfe0b0d6c455c033a25647ede6fdef0e2634ea53f56d293208a6d987a4c9bd35c53dad84486a4e8fa61d8d7a5daf11f371e5f2a853b5ea
║  0f849ac6974c43ec77ec53ca6a352029bdd54f2ee8f6ebf586df76cd761fcbfeca13c5777746984c81e75bb19e983d99530bc66de0406c82ddfafbcbf4083add
║  035e1d65dfd18d3f3b3bc005aede3e149e3fd11b2538358c245e4e1e50d60df0f453b635592035e83030565f686f46f47ef10a14ffe228fee0d0677bbcddb855
║  f98a1902e2e6ed0d98c38b0da36a66758e45f31f298fe674925e609036341c5985849b1a27e41a88794cf28a8038fb296d6f44c0bb4aec9d9dd398666ca4e90a
║  9cdd051998a04e4ba41ed27082010047e96b3605f9945c7c8fd73035213e1388842a8bf007d8a8ccca85f3dd072ed8115d590455ab5cb8ea9af07b353b9dd49e
║  ae41ab28bc6a67c7060adc785283f252dcc724fe340283dfc67738afd815d9fc5b3e0c767aa33ed402062b7c4944c5ddb62999a7dd30192ed83e7f2e4fb20325
║  aebe2b52f2a8052bfca9a84b1360d032c6528896eaa6ff29a8214e4e4c469bb960b2e379f492607062f6bbb349e14da78fc1a8eb32b781a6255c650b52744657
║  4710ac755da8178b36edf4ff3662471f2e7e033efa56acc6845705ed891f6d8abecf5ebb67b39d6c4fb35a1f245038a888bea2956208927e7ad6e459057dfa49
║  70b18466c49b0146c8f50e2c84e3c0cec3cb8e0442aa4c1421488659ea1b1f77056b458982e79120fecbc51ed94e3ffb98438fa988c5019a73ff9017c7c1c057
║  b288622b68273040fd52def19f8f2c824aeda1c0158c440ca5867f9f62898a9e9a10fca6bed6b0905920f5f1686d05de706df58748fb836c8b8e689576a83d4c
║  d2979680bcaf2dac3c3aa245c2d5a6e5656240b901844b72417661759ef15088be28fef762e73e452a14e831701909cf4452f2353bce77af2ccd3334e5218db0
║  953395bb496d35976eb2836d327ea6e7e3efb9db06e74c6d7f70670b55be553734db2096a792e15f1f9744c12b4aa32c98f8dd0eb5749a88da7aca47d8320c56
║  20c56b7def74c101777d5dacbdab580300f34c9e813bbebe9064d6a527349d637cefc550135137edba282cb1f01cfb0a4d670130f78aa895753387d95d6ff9c1
║  fc3fe7764bedcb4a31497370ff6a431b5457e28536c41dd93fcba3365fdbc4d670e984b788175d1f36f52766ec91feb8092a020b4e55dbb06df9017eae3e2a37
║  b986cbd5a74a0bc804b875e55def66710ff1082bc70cc820b406a42a010b991c9f24e90b2993d9ec11abf3dc683cf4a4fa3ab91af7c66a3f2f42a7f4e2f25b0e
║  918624f966bb88d5fe245cb55665093c5e97af5dabe2f170e336b60a1bc5e606dba0bb91696de7f4b17e446eaa42d6fb0c59e716356b42f146df70fefffc30cf
║  64e9cce067fc6b0ff8032f02307d4706c078a856912c8946392ff7d029575d23b36d70b04abbe20382c85147843ee8c3ceee64f377dc40855edd68e4ab985948
║  e535c916707cfbecfa61bfb7ba4d8a0058bb95beed54453434d3a71f3be2a637cf28e492b292dce2cb245f84c24739ffc0490f0bed8cff8e8c511b71ff8d2f53
║  8b93710ea0acbb4ab29fdb389c61a9fc48f476e551918f346f6adcc9772c748141778c961fdee249ba5f51ed09f76bc5a2d35749d6a6537c50d36911c9990d1f
║  5ad24731b8ecf8e48fa5e4900abd06f4d9f240d528264ba347c64cb5f45b2b94aa5a6665a41b148cacc9efc0e16f46f9728320fc4e1be3b8d78ad4f0175ceb24
║  ada4ce9d76e864495817be522a0e15cba912a6299a9f1c0b976570e8ec6bf0ef30f405c545af2a4008823a7a281ecc92c3b98f19489497f2fd8c52b9d289d980
║  28dba1bbf4148fd847b4375b1978688ade9fc82da6bcaa5656dbcb3bddecb9eaeb6dd6bccad402a9549331af355303e2630382f7dc2768d1f39a4710c4a560d6
║  a16ad20f634d0e5361ae609eec1d2f2e1c87e26b69356302d3c475ab729226a761cae36017252e2ced43cae380a8385c0064cfcfc4c13d363458f69d4fe9e1c2
║  da591251f53056c7df135839493dad0e376e32309424318700b8145d63a905a96cf0673f867102ac782565617938d6afd4bcabd9ab00c14ba23b66224617fec3
║  7740bda534b1a0674888cb23a5c1ce487079627d0b96d6cabda91c764d22b5a71521411364e0e5c626858be3300a44388e3d37382327451bc51662b52936a26d
║  a6c184f17c96ba5413518fd1c3f5bd65785237c788183ff5e0a75cfb92a7f7d5917e04a3179d6dd023266a620d9b858d440ce1758cd8e31ce2161eb6daf13980
║  b8a6015f8096da62121d3d82e93708cf2e7fb3a3893c4fba18016c746f37dab661c62bfc45bfecd3b569dd875d207e382e99e90fd6cecb6ff878a00f5ec33f5f
║  21180ec0b501f57f55ae0b3cfce133a0fcb9712fa8eda940b338e59626cdfdb961626b0045c478e2c9cbf1393c7fe5c9fc43e227eae563503a7b28cc7525ef34
║  cce85a1a63da8292542defc3844db4ff238599f0ec63dd4ada09c3a2fa807fb09f8e38a5a8590a5b99f58f209d48a60c42a4e50acc43384e0cc138fff1104e2c
║  f9c3471855fbdda7eecd99ccc6e9cd4731973b5bae56da64cf321b9cf8318af5935669ee00885d0218e2a13248cae27253cc9ada0941261e53ebc917458cfff9
║  a29397102d01f5f8fc54071658d9a72117cc9b54dbf16a87917fcbc725e3a056c840262d9d8211864bea5f9b3e7982114e100511fef76751babfa9a8e9abdc55
║  8cc03fa8ce4b50c3245505811efb004bb56929781a544af1f28c900d8970912afe29c29d683d52e63a6baaf7410e987bc08a3b8d0385ed52190b10301f1e8ad8
║  3a393de381f4d1e0706791ab9d414f3eb91941a75aaca2a801ca541ad69245fcf34d76dea191415c89f3f99addc20144f3135d1e5f689df1e4700a81fbd7b231
║  381bca9666e55625c98581d0472efad3e783bd791a107a7fada705975660064255303d98f3c48c4baf972e36548c2c58ed13b61c3eabd6edb1c23cc8baf0982c
║  bf4a49fc33e82d15c71ed294430ea9564dd2ea60e79d92ca9191a7eb4e6dbfe460f8f52f17ce5b1c7be71344e2876456541e5dd5f7c7d0d56abaf5c98912140a
║  cd990fc5044b179c2a81a66f96c18ae3ac09ac01dffb3fb1cd1e54b73406433a6841900f4be4277b586534c15805cfe9feb05968337570d8c31c3685bb2c2224
║  ecf1d7489d6144060278e5b48b6dadcd3afe15468b2ef22c7ef3afec563701793a944d42f255cabbd6e05f5926886c308dd6c60db8dba06b87ce283b7363494f
║  50daf241e9c26cc0277106c24b201058ab859398771c767c8485532d8fcb829e4cee55a88a07c3d7615458d14b85a096c95710b53c2d5a3e981f1eaef38e37c9
║  fd69ee531ab7a45391851305920cf0149542d72ea491f3e0d9613d2035553fe8898d55664e436f48b4c623f6c83288a934402625312359613ede1140c194863f
║  fd71f0414443159911ca5bceba4f485e4063040ed706b701acce83a357fd5d91d531185997ee07639c979ade6ad6cebbe404b34e20e00f38945811bab6a98ead
║  b1225972f166b1295362f79dccfef8f53b16ddb039bc12af87fc9ac04ae4fb0e391e772ece58498767b39c57701644c4116ee774df1e9f4dccfafcf16f87728b
║  0cdfe300b0415fcd897b3038ee29feb478c27e20c2def18e67b2b28f418e7d7ab40dcbdc45423eb4216c30c9d324fe52dd3b192f4ebd54a999ec3a9680368799
║  134f868941ebaf86b582f8ddbf2641b2fc71b4792ea7872af09c7dd9ab3b12d08d62d8aac194085a08a7ecc1f3a9a9f8f8d29daa8320c5cb9d4e5d2baafd702d
║  c99516c6211be953c693a6e196adc9ef85738750668381b2173f64d772ec84af75398dbb6c403f9825a3c8461b307aea2b565f5c79132ec39ec60d050f28258b
║  fb0703958aec7e425f0e2997cddf3ec1f70aeeeb021b73796036da477ded68a79fbec04ce7db1d11ddada666c71451fb5543ba71e01845fc8856171f60a37107
║  c64f9c9518046d95e66ac3d8477e4635ac3404cb35d4cd5c93b771f72d5d83ac906693730d91f929656e1a41e5119a0e5f87d5ae93f2fb35322464dd254112a4
║  391865045167935fbc679b6d78f4cfc3b06bab9b876f5c2dd50c35dab7f3556afea600ded96b3d982e46fda975fc5b5629b036bd5669a49aa893a3b3303682d0
║  310d111552e1f20baf7129ba57f8562d79eca2b83e8172b943992717e7c524cb70e523a2adfeef6baf241077b56d70a7e7992255dca858d4939582f15bd00415
║  da440842c5bf1f65166ec9c5736551bab57938d6f4d4ea1774438f086425d6745ef67a1e7afe0ae4aa28dfd672fb0ba10d46cb470f527bb1065e26a26bb098a2
║  dd414f27a5ca641ea474645447b091475a318fc7f9b8c93577c16cbac4791d32cad6669f75442ef0406c85492599bad5f3c5ef79623ea7439e1c3cf148642240
║  e966a9f55def0285e7b5a00f8a850ca7269d4fa4cc06f1a6901e71cac54677222f40a2448d7a6c98b37380c32bb340abb42077e6b987e271d0582e2624d28517
║  2765863c770426819f1b4c0585321da154dd1266f4bdbcf784e0c55e68d8187c84808390659d30956cee752dfab9569c13b8ceb58bb7d458102b81bc2c5fcc6c
║  c11cc8d535ece1bee9d4a0dfc6757f68b41342dd1a03647acf4294fce765b35792d4f93eccbe1649e2418a09c2ef5201bd068c77a51e9935d999e1673a5dab24
║  35374be4b1fee29a78b93ce845bccda26b0e467ddd7c5885a13b2d8a45757b255e5a6cddbf427b148a5d26d4be1b1a7d7b883dc736f748ed799e0a612dce4473
║  11fad64b5d952533f55a576d6665b3f8239b6b891c2a5d4898ffbd7fc069f6e4c58b91752dfcdc0967154bc60602dadd51f155a52cb6b8ffd355901149fe4bb9
║  75980f74ad4fc98cb231e73401503eddd3e05c8d3894ed8be0f48f78e21344c75f262a9ce157fcf8dec4d091c60a7a0a5c1aa6414908798400b512780b06d3a1
║  9c2afd432882a8a0f86a09722e143d9f57508bdf6a782a203bc5d4ee768686abeb6a1985468ebaffe8314c3b8cda564159da1cd426d5b33403d477b489a95bea
║  d1be15c0fd576cd1c4574a03ba33f360d2fe2c1a16aa8f95c7dbe5198bf5f89dc6fd625653da688d02573c33b365497ced2daced6974c867a6970ae63646a6c9
║  35ea190b205f3b62552c4c4c9944f9ee22d6ea1d3a485b08bb2d6d38ceca13a17a243bbafe5dc5eb4032e38782bb29bdb40a93a5d193c06d2006b9f15b5aea59
║  913b21d3526fd5a35da08d27983a9e125f22bfaf402f86eb479460fc47a0a347ca00962fe96444de62846010fd5dadc6de05b48794cb1da9318adade81081d0d
║  8faabece4c3823d9b38c0ad09035595b341601cb93594620754515dc662a42b3b50a3700b90f64d94a006fd9a290a4288e997877bf9c128f634aeb7ebdbd095e
║  5326dd2d8f28aca46671ef634d24c248fa9d03711f616ea1353d53b642e5248a4a100c9db2072fc96f645b3f13e191f32facb48aee149cbfda4e5d0deed062c7
║  0b604bd5c2be8c1591577f88f432d490265b1b26aff4d5b5f2ce157dacc48cd797027c08d114f9b53f09a879202bef3a9f25b343f2c0df325a90acfe3a5c12db
║  7d019ebbbb9484fff8a82f1afd295c0a56ddfb8260b4d9f401e949b5ca2ccff59c2d69bf224b1fcd9406ebaec40fcaf511653af5121e10fcfd6e2e97ff27bd1e
║  a593e963d94d3e065f051445e1211a41e81051ab6088d073bcd09b40207fef800b8f520d36f004d53638fede637f42601cf1e45cd6e3e15ca30720e03e1298ae
║  8ff1aa52da1c4ea561b2caa183c7c51e8b85ca5d70b4abbd7c5ea58fa2c54028f4d5fd116c8c5bd0511b1f73412b2ad3e56d155cf8661a5b9bc4c3824df52954
║  01642867b3f441f9ba048898d345b722a29178dfaa3e87b18ed69acdd0d8eb05847f02de6d70ef3eeaadc5d38fb547b1b720e0ba697c5a0b17d7ebc5e0a7a58c
║  9bfa06548c9df4010a0b2241516f98e9ea0f276c82848ea0aac7f23049616797a6b3ba111a1e282e41464b529d14476d040b1e252a49575c5db9d5fd00000000
║  00000000000000000000000207111b232d303c
╚═══ 1 ═══╝
*/
