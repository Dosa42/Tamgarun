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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b49f8f802f5b1a6df11926537730a9c62a2682e556eedd1e373bdea94712b6d58b7763b0be51c573f634c26abb3480df7a68194c8088d7da0f46de54aa2ee900
║
║  0083a04327854f146a44895e5a220d8cfc6878370155ec7160b7372945c3834f835936d17ad692de6a73a7bd1ca80e71785b8098d360ec0229502915172e3211
║  e9ae0b6ab23af0134da68986a8df7ac410e15a0e727322c948282a8eabfda253be1e767e6b05bcd6dbb6cdaa9504e58be668271abc7d00e97204b194b66bf8db
║  1f6576e0dc3fd0700d952baaf252e597d0f7037428808c7427e161df04d1a0fabff65e89c99ab763c13129cf8046d567076d358b5abfe80e252aa4d36046181f
║  c9390cae889e8f889de04f77126f5fe7e3374eb6e10bbe5c2a9f0236721e3f11353be2b283b57e10423ee5fad8340917d9bef43af8b97e2907984c766cf11c3a
║  9c14e60bb0195fbacd7ac3874dd9970286134b967b2d26d1716f089d8015aefd7629edfaef3b5c770429dc57c7bc74a14846e360815106c4950f9306f196c844
║  1661cb3aa066d077d606d802fdd5f37131e94df621fc0d9eac4091b1ac901e67b46ca9ce8f2105bbb43f5deddaf47d0f4c3b3054b0a9ba33eeadaf39322cad9b
║  a31480cc019a42cfee177bb3e23cfb9ecd4099e39469f48d1eaa7473473bd3678d79128d7971dbcd554c8407ef9fb5558c83b6386b84b3b935bfa52de66fa765
║  c4b840b9bca3078db680d3f8b1e2661145e9ca454b248dbc0c8ab9dcbd168b26b2e3904d52903daf403560cac92e865828145d532aa7c2c4d869069b42f841f5
║  ec882fb87b064af3e9685d76590c197b727944796aff09b4cdfaf965a2eeca9c25123f604eabfc7a093e99bec3371b75a35d3a98a57b7339baeb0f6e6ea60024
║  68e377a36af60e511fc11cf433bb2a1b12d98f98a50a8c953ff1d8e97317a0bdea4af32d9226e20556ce8ad8ae41f0c5b31fd0504957c64856161d2c1500d5ae
║  91fc2d3876cfc9d3a3390bc18d1efc0e5028dd75e3f290f28c6b886476dfb5cc6313e4fd9e32c1d9361bb262baf3f5385988838bb3c5fe1530c8f87a0cdfb45e
║  73720b6d150c90c1362518e0975e30e01ff821e299fc186a5fe8c1b3958dd593fc7ab9ffd5b1b8732f58d60e2bb793b77f51ea247f1ee9d65e367b18558d4cc6
║  f5cf36d5e570e199639a8ccd49140a83a5f2b9a1d6edc3e0b9e1c5c93f757806327d9f25339f383d0f1b86a66c54c94670d799bd6ad6459db2411010fcfafcbe
║  e90d3d9a0a6294f54750de6a78932948d00f8a991bd1062abfbec657e68af9992a78d79a4c63c1d082c7cf4e05864bae102ebabfe16eaabff26ce35675b9a8be
║  b7c3ee3935fc201119076f99f452d3fcd12a59e613cc2b41ff5a6906b7846fee3e1f872b47231dd69fe6c83ade3f6636421d82e570513a3f2dcdefaeb9ea7d84
║  8f4b8ddb5234da0168cf76f750fb0cfe203706d640c915e28c6ab921181b607aaf80b3eaea4bbcd248620a04287c197a8212f00153b6bc966ca347289deccf02
║  2395092da9144f93cfcd80e976c9fb0258160c7b2e639f80cc1229395b0c1e5b9ddbe270f861d77f128075bad0be2754d078b2097c5d8ab47b481c0e27bebb15
║  2420c849e382e48d29581b4448079d464c2eff4d8c5a93fe37024728e94ce2b9ee8ab92e34f010a13f40eb061a153d1f5e2f0f1db98a18ca574f129424546fe9
║  ca505bc2356a711bf45c572e6926f52d612eba6dc52da6cb31892b3932f731a4c4360ade693f922febe755824e1364d45b15366e1c736a3fcc0666c386ba7b6f
║  1cf64c2ca2012ebfebb58431b0c7d322e78b14537fb048a93bc62d40d060162d475f64ff87c2327975948fecebdc269fc2305d84bebe7f6644e687bc05799502
║  85ff84600463bae8ac8f2f9d4111ecbcc8dfbf42e97e28aee29c1f9a7dc70eb97c5834092ea210c5af425d5f698780d3d70fedd40bc996ff528ca66ba6946871
║  d37a35e57754a81fd7d2d28c8cc773e9661e99b87f315c78e713bb8145f93e9b470b1797ae9c3fcf61e513c76b6d97c5aa5f0cf9681eb9485fd8bdc45a2731f8
║  26f4782ad0ece4da106dd233f6fb7f1504ecef53a0b71f8823e3f24bed371927ceab3d320a67b42a9cc1e28f6abddbb0a4b02347983dc2e367df03bdbcb400e2
║  c0321893879ade326115d400ec7becc7930cafc6b3f8c281b19e4a7f52c48ca0cca1bd98ab906698ee700ff5e2e793e441d37c87b8009716bcbccec44cff08f4
║  81162ab71f4a4831ca26427e4e4b16dc557ef5bda7715c27ac3dafd7ca668ef6c12d6d6ce2c13c82deee29f54590000b67ac4ea0772e2b45c6cb58cb155e7f01
║  03c66540e75b50e4de5c7139af082945284f5f43ae1b7ed0af7b8dbe0ad422a09fdecc738c9b6d90c3cf15f32f6c658f822501820fdba67139031a69c0860b63
║  8b4bf84e3799819a281e53d509e72296c85949d964ed30ac383de398d278ae9a13d041b970f888a8fdd41bdf5e267d2ba0e48418de0514b28ac1213e72feea37
║  b6c8fa8fa1e2f43048742f45f0c45c10747e578b7ba5157af67ec5fd21fba28aef4374e3a39dd3387ba3bd46e92bf6b0e9fa04d0c50bc4aa0acf3cb58a8a9363
║  78e31102e3ecd561827ad64c5c03df8fcba284de8af1e826c14c63fad97154d1a676e9a90661155a9d36cfe1f3e356bc73b792ea0d703ce7d30c1f85df6e69db
║  4f2ea2875a18670edb9115d475fd9c5017195076700c31c9c11600b41d9a8a3476ba26f77e23b2a7a3a6c177c4a7fbcbe27039dc2dc3ee29ae1416ada32469a1
║  563a714004e242f42936a4cbd95618691ff96d1b3fc21b64dd0960190a20279d47e3482ad2460faecfc4b41383fe05dbdc3b590f70abe8170df3bee2538bf8e7
║  3c4d052bccbf2874cfcdd5abb866dd96dc170847307baf9c9686707a761ad5a5ac754ace74a990bec6824021ce258a999c2a0956626a949e07ddafc96700f7d3
║  ee30465508581e9892a69d7bb097a01e6a9f857ffb444bd3e425384f335104b547d6022ec329df402e1c3e1fee550e171908b723f139eb8fd40fb00b87b5942c
║  126979896c227406072a7243049b279aa7884e96163ca5d9edf5387b9f362f1207e727fb55022de8bd593da6ea94e9181563f5f8091054794d6f53a2ec6d1546
║  ef359ffbd232e60e89dcdbe0c705d2c1f483a40136d95e17c1e2d1a4acb73c27ddcb220cde1dd3c62f65bc4962e56b04741b92cab64781e4e5eaefa147db5203
║  7d8c792aa112e399e5c266dd4934d32a35c1e3c83b5ed996bf66057f78c6da0e2befd7538c14076c8e3eca5a36dccd08c2ed4cef430a775a11c739905a423b59
║  8ec8dc8319990abe806802059a8216bb1ba6d585a0475bbc152a872f047d467968af8e44592446727af39ce93838b4d65b343d6157ee4ba421d34c2845f9ccfd
║  a2891891e56d2f72030a03e6598f3a06dcb539464bc2f4ab84179a13e15b2e146da88c3d10898c731488d225f3800702eb4276222ea97c34ac829b046da40249
║  357d6f51d8f3d9289fc0209cb22bfdc8a1575f674c54a12174e01e46715d605dc4765dad88a413a6fcdc94bff519cd839dc1313d35a8f6899f433b95f31a14d6
║  84ff955a5c5cdaa9f1279830c89d835480d162feaed03cd75b62f1286b15c62745fa62d79f1bcc6378516e73dbda3e45e6249be8a613296e95beebd2b8658606
║  6f8d927b8104176d575065b772127f4d9fb054bf47b48119673a0f8502086c1dd6d71ddbfe61fd195f0348b043f3d3a1379218436772a99862ba8e0eef52c408
║  a5420baa91a99a77110b66fd4d1471c519caa6cd177fe80ee6d53a562876878f556c354cd9c05bc145332274ce38e77295712ad9081a6b5c7108cde99652df59
║  a1e6173829c379e7f51c3c57d75af3c4c0fcc944d35c4b15bbd320499c94c186cbcc8fdd1ba6af5ed4eac523bb183a2faf52babc18e8d5e6ad36f952cbdf7aa2
║  339e294ba2a8aeeaed2bd4fec9e480ec21000d80d5a7bc52ddf272850628a2f2b5b2384fc28f75ee935f4da610d88382a93f1db00eb1a768933313f8cc39c6a1
║  6c2ab296a1ceeba1844db372b71606241dd075e4d59fa84b5903eb4be8479fc9756a6bbe9852447779fed13cf1f6c9daa3d9be4eef193f3fa6c7a0260a0b4a77
║  c08a2a4486972ab77482890008940f2a960f2db7f3428c30f0032dda5fce07f95c375fe248660ee55a73d146b3e3b65d4d9ddccd6ddaf88ef9cab14025063de7
║  b31c9f22012297a3b913c471a976e560d6e6f5e2a053bbcda468bce36fd28dfa9f7af08a6529ac663f76b5f5ff57d191ff30e28b281eb653703de2fb9b33f884
║  9e9454df50451ff802c5cc786189e22e76f4d3a18b88b160a7c76f72ad1f13208e67c3822e71aef39c8364860d1355b68d00a7b0dcd7c69a70b2bf58e6418e6a
║  3bf53061d6ea94aa7e06fd4df38b83d72faf9e02451198f66e6f1ea44aa2733a0f37f6cda74e4ae39ae12fab5e0eee01851c1d2df808e287c20169865478c855
║  52f7dd164989b934e73a6debebb8df28609fa809c5fe7e63abb5dfa040ad93fc9f8509ca4e8a825a5b64f5b19c84a6daa7568be6a9ce0b0cd9b74c99a9823e59
║  8f1fb58c87867416842c78cc27b23dbcb17a27b048e3c81687dca64b0aa9856c2ef6f767d1d72c190d7d526eb604a01cd068c6c01f154f99993cc736bbd8ac61
║  fef1dd57c22620386233ded0680ca19aa637df1bbf1b06d76638b874484281dffc6c416de39791349533208aca38e7f39364b2bd69c3d1c88961583b702107fc
║  bfac414397397c3aa0a7708bacef4f9847808d425766d3876a1e2e534e3f85ea0c9b8eb24ccc71ec6262d32b3444475c95d792c0ddd82e071292d94c5be95e32
║  787787d13f830bc5c8c4384cb185c591d5607d5bead7d4ff91a8ae4b4417cd1a94fd76e6d7abf115e8a9d6b32d07997bce7a88aab2a726733051e491b3a0ef03
║  2cc4a93fe96a624d15d0758959735061efe5fe4b5e8e92f8ac904d7cfacbb81920f385f2e29e5e13e1f76b17770a0cc19ec65aaf65de4a8aa2d01f0c83241705
║  d46dc90ec86e37ae4d3ce6371548098e594015a9bf391058746ccb40383d0308ca5b0f467b0217d2bb7d94b26b67865e5e4f7b495b19346f7fca77dc2d3cf0f5
║  acd9c7ad6f78d0225998d3f1d35972189b597ead7a0ee742449af5c991a44e8174a72c450bc1b7af02f24739941f9cad850a146c8304a60aa76ed44f86f6730d
║  b27620fbd0fe98301d9062436cb80a5d1949c9b4000577c9529c3c7ee5260333d56e04670c67891302124aaee68f017d847cf341196a502ce0c5ed430fcb8ef7
║  f9dc0c65ee96175cc70cb5fda9dfb7d2e9cf5f55aef3796726654bc62b1827e4b83a18c6af37635b2e5c62bb02ea19ce1e1712f3792c551a38049b0943a699b9
║  34ac58376b3f31bbc6f719a5f20b43fcd6573460f4c1576645a65bada4b3beaa97bb5dd092e76625418226ab9a8ccc94f2b12c941adf648deb07f4a926353e94
║  c2b6d84176da2735e3a5039e887d3be56c56250917488e8922bfe9d90cb177274c84a3fc4cd80dc8c7fcb59e7b7a78bba916191ef0062b65e513e874d6b938e5
║  1e567e20ca78cfaa930feac5f159c4257e73f42768036a64744b3d943cf10853e8cd080be2972d283da215e963e902b463dd2a705d099a6c737bd9d93547f72d
║  073efaea5fb7c0a24c314684dffe15355f03126ab77e7c8acf8a203b325ee996820ff09b3387810a31278936d615602ff17d75cce9f2b17bd813918aca4d72f1
║  7bdf44b319c525730058d30ed8a0dd007a8c8918e7ad2e58558cd5ba284f0f4b20e2b6b02d5664dfeba1db2aa69c674e6770c132d6805714692fb2572ecab1b8
║  fae49d5cb33d2fabbbaf2bb4153ccedf40416c03b2da449e87b867976cbe7a5ab60ceb4c3300f7b79dc1be15a58c6171f620a843d7ae8bef796c3ed9b3edac67
║  31e8b69dfff4f4dc7b162733610c7c8e023dab7c7075adb3d3c2fcae34a23b1eb339a3ff630804202588d3b4db720bbbbf3508f6d887f8da9956179b49986010
║  a8712d7b6e641358f302c6604952e5eb2c3b7b0950ff8eb4a5241893673e0664eccb96e259b2d54e473c49d8fe19f2deee104ebcfb37c5b96ca4d9f6f08bbf86
║  24ce089dc0961d4b0119f7b9e8982210a488e909d01c667b2d32a926f188ab262071d638780c4b69fa1049dd1359a73fb36e2dd23bf773f86f2020955f620f12
║  34843a54f1acbda0d6b7f7c3ecc8a99d47347fa383be9bd80b1e3e9747fbad89efb2f9c52e9de7378eca4c7b4e8a46d21a9787cb121a735b6c79f2b9c5be69c8
║  f364d23727fa32be55c4e4315094b22046d5f61a9a4d3eca16af74985f3a766c75cb37262a4948031160fbcebdda36b1737c10ee2908fa9ae2d296a66540343a
║  7da239d2d73fb8dac36c8517aee38c0a6b3bfa36c425924ef50e26556876612f36e6306f25aeca9731b7ec423654200ea0b935f5c5ea19ebf1a15924c1ab3d26
║  0a132f5862800c232c3947494f656ac5dcf871b5bdd3d7f6fb326c779698a2a9cbd5d7e849828dd210417c85878d9397a5c7e2ff1623242852576d7a80b7cfdc
║  e2004451526ad6000000000612192428344147
╚═══ 1 ═══╝
*/
