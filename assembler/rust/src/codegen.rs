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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fc0024b5b04e4d13b8258f47b0b33f0236db7d1e9ad95864a5b549004bd41c860ee59f9117ce39f5cd462d039601f37441e2381493224153d486e3d05f48460a
║
║  9a2961c6d95c9801397b4175307c600aa876799f2edb642ff5ae452ddad49e0607be96808778974da12eeccebd77668bd11ffb6693b4b386f00fc928d9c56ea7
║  0f33f6d4cc932785853ff9e42ea4292eb34f7064d8fab453a22ef4793de0a9c00d18f792d5f7069444eb5076a86fb04229488ceafdf3c0859ab2ff0c8c8f3f06
║  3a4e243d0bb8fb4f00524a85d7987812d4963ac32e1b5adb661df3843a8caf46a23d2317c90d91cd6c5362163ed202847e2209a409998ee535fb63c3997a0760
║  e3667a02d1002476902d72c7b15ffb45478b0804097e3de35f00bed1cc842f71ad468973b1b0af352c698708f79c664597b725486706028111dd399921b39457
║  bb54f04243e4ba03cd8b5c8eafd178846cf661483e6bf5f07603ee70a5fa9654e38c67f67638e8968693454683e9ec80ecbaf1c067820c4625432f11d014b7d7
║  7a27c52af9fca22e66b1a0216ae9ea91d9107c540212ac099d484727991e0dd71f5a08f50a5158139bc1afb697def638add546b72f20b9e47a9a5f426cf51f16
║  629bdfe34c0ed7262cd5dd8a07859ff60c7bc0eed0bfefba8c675692f35f637612cfbb1da88e74ad486f956d41cb0f22cd78a69ca7d37b7c2ce351f38e87fff0
║  e4d407988347d7daa852f60a363622262da1909880563ea7d68814d3f72a3da7bb21f249a2bfbb36c6e4e6eca07a7dc5caa544e00fb498a814bbbf3c15fe5827
║  882ad233a6b35e2d2d8372d3db8eddfdfa30be58b6963f211c3f8ac9899b61a7ecc27de05cb612fa90270df78f450e860fc6f07a81fb20891c50ed1209d198a1
║  d7258e33f620821b2a7c01e0fc9ca07211ff77b92d27fb9aeb0afa366ef61d98dcabe8d4b269bc2d69d9a6ef5595f519dd8e1bff3c383ac614d72f3f0c9e74c8
║  80e47e51a59d0a792e2a1802e2258c24d68c796f331a438e3f130c402d2f99884729f524d6e2d066b4221fd442eb8b10db0ddaf3f43a1827926d20b164b7621a
║  a6687b23a001a4532d9ac7aa9408e62750492b0e0b87e30e32ddad5e5d2db233ac34cc3db740cce687e363c78c52720986990aee7b04ce7a65cb4c98e70e9efb
║  8bc05f0cedb13b1f652fc691e7882ba1e7f3992c52222d28e13579942a2a53f5367adc66ee02f8853c47402b093844e5be5faefe96d2ee85922957a52108b1f3
║  83a064dd8d147e8c0e1404e2bd029113ada15ca6d89c01cc3b449e41f792346e5973ceebfa357fe2f611c9fed6ce501e3adc1aed835aa1ad06ed2813b133eedc
║  9589d329ff0ba1c8cdef76a3a8ede7e53071da0202753718fb67f2fdcdd7ff46f9adb37d6a1c04c105b2b9f40e54e1b15b42a41cbc8d4aa6068c86e376683b01
║  204be5d1919441534f95795aba5330a1dbe7393973a7880510540e8a3dd1b1a3928583a8e3d78951296c7df7e4d6cb0d310dfc61653398f7fc6bf611d75753f1
║  49f511a4fc0372036a27ea16803a19656b0f12b0e58a10641cbc6766ea95fb71301bd3b52dc2b2e49b312d723007caa86dc7b73fa3944c9d6a90bd16d0f390ac
║  6a84900b4c1ba5083834c23cb666dde7b5f8f839739dd0d920fe5eee05067b6f8c11fd64fe0ad5904cf8c7209b22e2e3b70c53c9087e1f5d726fb4edd8fc4b03
║  1d223b7bbbadbecdb2150d9b2b49ade86b33939f505446a9b973179b15c73559af22c4f7571abf8c2761279650f8f6888cd7f5c84bbf79b922d10642f45dec10
║  16a64c75c3e7afc34080239ee413eb225619af89c90e9591301dfd4c00e4057e3c701d0172b9d520fa60e6378cab5be1e4841d9f806d7afb91ed5f4cbe44d24e
║  59eb6afbcfbdb860b8f751781f873b93b371f1a63eb159ef3ab45f4ed6cb4ef594e0e12c1a5849265e7dd0fdbc3902a60f862e1af1954b72818cda75f22b79aa
║  20a7ff7a1338860a700294c21c21415fca751b5946ccdcd89d5602d8296c35696d3124bb35232f7be3dc0cf7fb1acde70d073e67416d0cb2df18c1bfd6b082ef
║  20c99dfdb217e77cdc358ffd04cba866c05df966342cbad88e8343f696f68fb10c0965d56e52f975b2b9545e8a39960e71bd82f754641501bd67d62bbda4bc4b
║  6991ed5317ef5ccabd04342e8c7449e1c9806cdd679e39f64225b96ddda374c9dfc2f8d09400b740e73037f098709fbe3a038b2207634fb5d5a3b6cf311de11d
║  4e620020ceb8fe3f73a50ae617ad3e0dc3a4aab7171956e10e5715b03d241580e2988909b3caf82a1bffc770dd67e26c27a25bf1c0cb500d7c618b028132914a
║  61d675d2276a4564927c3922c640f8e6c9a543b02e36885e069969fc53b4289d96ec31c0715ee0a5c996f54b05058ff350a1864059ac434161607cd0010426ce
║  9a09aafe5f08633ac9764fe7e7f0ef38083fcd1df17cbec55588a12e08246914229957c1a5d141e210be10ecafa527a3162ffeb2554cddbb9610075349dbd9bd
║  e56b7dce02f5e4da9a11b6cdfdd921b0deb00f4ef74b9a6f0dbcc0bebd766ba1cf4d743b60252c9723143a606261fc228c7bb9b12289c2592533c281755fe2f1
║  9e74891d35ac0323184eb0e7cff2a6491b5a58c38cb5e5ad2973d2b681c209342b6fd390413fd34a23f5de91f14238df3c6332be3a458796023ffdc95546b086
║  a33a014cebcaabab023f419d7bb0fffee7b6be92b4d1f41ace8b26d3468fec117a3f963dee81fbe42f3340a866682c5f49d7edea7f83957676674eda47dec43e
║  04b2529dad24e61fa7bf5f095d45cb5c81b7a7553cf210f2ab68c6130bdcefd64b2e3a44e5218f4ccf898c53b09b1ddd8c62e3c2986e51181595e6e3476706db
║  990a9ba9add04ed27c44c72ec6f8de2c080cbef6764e04977c55d21893f24b3699eb5b2e69da6fb3ff4b6ecb756172083c855d09a48a2632ff013c1d65ae186a
║  2786da5fb5a1eefeb21c643a7005a23aec68e745abcd770c41c7bbf9f72b629cdad5c7c5172e2d8cfc7b6725f318a099488aca5fac21f399cffee052d96430fc
║  b3daf1103e85881914fed7cec2e594bdc0aba6f1517e08794b95167af003aa69e6ec37f9cd4f6ecab759709e675c2cae20618606e127c13788773b87d54a57e3
║  9a6ba7b24ef12b98dfe1cc4ff8db76bfa032e5687cbca56279d03e48a3a1d1472cdff232b810ebcf51ab76ac85a4e74177061d2d366e2c2dd5ca41a176126fb2
║  f7c51de730a806fc0ea856ffbcafafda86716695d3ccd37fc8e5ec5b414290f764a95dbe1dad94c8de90e55942b205f9d1ef1c70950b149b576f4b6fa7e30587
║  f2be4bbf75fd97776636e598d29d27315cd5c70cb04c3557dbf87e499eddfbc90e194fe3d97461aa6e53ab649c524d217591d9c33f28b7d01443e8fc97d24366
║  19b2415970ee8111f8ab6725605ffbf22c442c4c15595a251194a93d22e162f345ffb8169f30ba178202f85032233778a84f225fb99a1ba4290ca8e7fb2f934f
║  be61c2bc9dc2b87b3610909530652c8ff041a73814e752db77da26609b3e26fe78103f4fd67f2132fad03a0ceeeec22a4b1d2decd097458524712c1c38e210ce
║  b36f363be135b9f40b4f1670f4efdef7441326936db64c36923aa30f8b34b993a4185bfc701dfa2575717606dfd3df0a9020ece9e10d025d7fed1ebf79ff7142
║  4f984d8d5206cbab6890a70aa0dcf69ba19e177e489c99769a9d28e09a901d46c39693d3ab6e21ea15e7c3fd997743f38fefb17c95ffd7c0d8e743466da92f4d
║  e46d6f48339a4d0922bdcda8be35951388f8311b952409295bfffda8f91e5d5e45dd34bd537f42c83384c51848e52c9c5fe49d2469b5b1e86c02b47c7002fb00
║  55c9b20237d83ce7576633d54fbca255513665f9b6b3fcdb0fe475e900fd8b43fc91543cfa206f2e9e41b97e5320de2bc2b82e8cb12c7b34f3cc519c9f6ee89e
║  0c6f624cc64fb30648a8a66f2e8674fc1fb61446413a27afe000721b8894c105e1eae273d6ba3b06dc3be242150bb08d26982499c997477c07c37d3812b01b84
║  2e66fc1df615b03a847a6514e9191679a6a07a0387bc4b5166937a1d8cd7152ece5902283d044f8b5d153786565aaa1ff82dc402531b609a2a780cc4f86486bb
║  47087a7e4c5fc0991c070df0a2f8ebfcbed931d472abb1bc8df31d39f95122a1d4e944eb986b0b3686ff8498ef8fe6c959b5e07f501757a1e66c7fe870f9675e
║  99ae30eb0bb8a777ce7250f6fc9dae20bc130fe96bfa6718d6bfaa418ccc4704fff00c6d6c6ada55ce5a3cad9e37740f6d29e23b1cdc445ce9e04068ad236762
║  c5a2cdd4ab2037f9486ea4617a28dcd5d3abcf16e77b49f776fc7694d6ad1e7ae0fb95a833362a16a1fed6a82f5352e74469e150c8ab1b4e297945f82d68be19
║  a5426a31e45276372c2b724a3843bb509ef7d0493e89617af1334042e59684ac304d9eb15301fdbf8e1763473d3a4429569c90f0ac962bbf2733a95629832758
║  db400a7c914b7e5ab2217ded09dc7d36d81112ec26c23e829fc6c4ffa64fde9df23034de5694059bddda95e7e7f45a05bf95fd31a9f4895e3875ac3a7f400bcf
║  44e6eef48fe974f016442f4bca2e24ab56f2727bdf1fcf46c6bae4710553666bfb3419fc077100e072b6b94d47594de01f67553be3306534d6e47f56b872b269
║  c4da44685c8818ce32d1b460c353f62d29a8d779835ecd58ef43b70bb66634d216d0dee94e967f26900c01296378b39e6edc7eba64c071c21dc290d6c932a5d9
║  5a3ab3803b0506c01166fe238b1b01b1b0ced8980ce2d8e61538a7453086cfd8e23838d78552954fd5d21052ca4fef72b1e49ce54018f84d244eed9a7add0311
║  6954f0c76081ae6dd9c19496c4ee510ad44f55ebe4020f11945bafbc0fbaee1593e0883c2d95a87f3531620c1d78e2f0c70994f27f84a6eef597d14767e98234
║  975bb30a4ea390b9f2412b4b07bb66b7a40f8cebbaf81dffb959566c3bfa64d617315cc0eab522e0a18b03877a27171d1c918127f638d788362c00977415b8ba
║  2b4fe763bbc6702af8d8c7c02cb4a32a176c6711cd7ff5ce743ea116c018f53687629aca672d500179a28ba79088d2c2a45d54be0774525aebded1b31983d42d
║  7f6d0895212b3c94646251cee3b8a2fbccc6557f6fd1bd33d779b624f6473c4b1c4457c15b89db2800124a00504d68dc9906a919bb7f28a138333ff51aac839c
║  51fca764aa5b99d123bd609548a0b9dee068f6fd840bc525dc74d74badef10c3cdfc26eafa8a2a448962bf23e0e4ab49074e2e4030bc1d36903dda79596c6ff4
║  6d784c8c6476a0804607d77630f759204e3562142f4f235fe47510193b7411c017d7a8907d5be43ac00e996d5c086bcdae148ed57efedcaa56f3837181a2434b
║  d4c1ee056d4a25701cd903ad594be3187f04e68374b358ad1c165207c79e971b8a6b6c535760b2c2d71a00cdfa0e4a0426d389bba36c7cbfbb0bd4df335ca699
║  9f33f07a179773a422a85dbb9413527bac63e5fc9577bb5d09c6d7b847c025177c43c3541347f4b0ccda60652d833eaae0a70367dde50c684b545ba43589ccc7
║  3ea35fd3352d965aee17b4c0a5e0bb4102765a282d5540303ab6e92c04f24bea7dd30e75d201ccf9ae2718bd161a193b359719f9ac38b5270efffa3cdc81bc65
║  97209fcb5966c8bb37eab3724b1cb9a08c36d65b2415a4356f2c7fff73573a15c95bfd66ea89819bb47c7cdd333ddbc3c02cf0b7d7d9264ed986be3a820c7afe
║  6649fe239dddae1c3145a6dcaf96a5cb58ff9a69609dafc0d335c0174f75b8adb65c60f5980aed3a2761e6535d92a108a7ca339283a26e71f43dcc7b745d1ad1
║  59074afb233ccf5db23b9048836df152e2bc89bc68f6af077f167094d50ada9e912c2d1f85bdbd40384b79605fec1f2134bd364a7a76e81aa580aec4191de268
║  83e62cc1ee1f14c5128cf2f3f23b91fe9d896711ce05310f09dcc20194dc0d04ba0911d6c4c97e1b3d2f78045439255a2211f5c81130ba456a8ce013ae135b39
║  0c273a7eb83eff2aa4acf0e2040e8c53d9df48c5bf388862351641890a9b8354bb532f278b2038742b227fd6308e01441b4ec57dbcc5f75b1a5712ad6bdbc455
║  7b82ec2c8414c61e7ac316f984cb843e008bbab42e7219e1e92b20ddc377a6b065dcf0bf85b2d2756f6e70678e8bd9c606b91713cec93d1f22de61875e2fd19f
║  958afc0cb92e0304d34b3345d0939209b2093b615ef5220771d2c573433120978a5493f1ad8f5934f89d7ee81aa3f2e82ac4752cfea9c826e5334dbdb85431c6
║  d33864def13ac464429852cdabde4f79a0e5dbfaafd0307047c8dfeaaef0d5d8619c2de432b7ac0cdc9874958c6a0e5e548cdea62dcb4596165d463730cb59c1
║  d2e0a3a34ffe8d2b87d775f4c293cc932bd05df70df2210580b71914ef078d89248f9f5130a395bef01fe718fdb854c116c1cd0bf797500929042b017aef6c97
║  4346596186aeb8d7283859a1a7a9f8ff0ab3c5cde85e688086aab6bd5184cfe55f67728c919dc9f91c445f6a76979ea1d30753628ebbeceff800000000000000
║  00000000000000000000000810151c20283139
╚═══ 1 ═══╝
*/
