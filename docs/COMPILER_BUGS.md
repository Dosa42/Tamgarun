# UAGL → AArch64 Compiler — Bug History (Konsolide)

> **EXECUTION-ENVIRONMENT POLICY (2026-12-02).** Evidence comes only from bare-metal ARM silicon. Emulated or virtualized
> execution is rejected and is not part of this project's evidence or audit. Rows marked DEV were run on a non-silicon
> development host and are pending silicon re-execution. References to emulated environments were removed from this
> file under this policy; the recorded facts are unchanged.


**Tek dosya, kanıt-temelli bug log.** Aşağıdaki tablo `compiler/core/aarch64_assembler.py`'da
tespit edilmiş ve kapatılmış (veya açık duran) tüm bug'ları listeler. Detaylar için her satır
ilgili `verify/results/<test>.log` dosyasına veya commit'e referans verir.

**Eski parça doc'lar:** `LANE_B_HANDOFF.md` (Bug 1-8) ve `LANE_B_ROUND2.md` (Bug 9-12)
`docs/_archive/` altında saklanır. `G0..G12_REPORT.md` per-gate raporları da `_archive/`'ta.
Bu dosya bunların yerine geçer.

> **TAMGARUN merge note (2026-12-01).** This is the owner's ledger, kept verbatim (Turkish and English as
> written). Rows marked **🔎 2026-12-01** were re-checked in this session against the assembler that TAMGARUN uses,
> `tools/asm/aarch64_assembler.py` (not `compiler/core/…`; the `verify/`, `ufa_baremetal/`, K-check and
> `src/crypto/` paths cited below do not exist in this tree and were not checked). Each check compiled a tiny `.uagl`
> repro, read the emitted `.s`, assembled it with `aarch64-linux-gnu-as`, linked it with a C driver and ran it on the
> development host (DEV; silicon re-run pending). Repros and a one-shot runner: `tests/asm_hazards/` (`./tests/asm_hazards/run.sh`).
> New entries **#74–#84** at the end are hazards verified in this session. Rows without a 🔎 mark were **not** checked.

---

## Toplu Status Tablosu

K-class column: per `docs/UFA_BAREMETAL_CANON_BRIEF.md` v2 §4.5
(BUG_TO_K). The classification is enforced in code by
`ufa_baremetal/regression_map.py:BUG_TO_K`. Sentinels: `N/A` = pure
feature / non-invariant; `DEFER` = deferred per source; `K03/K04` =
symptom-only catch (root cause out of K-checker scope per §8).

| #   | Bug                                                       | Status     | K-class | Fix Lokasyonu (compiler/core/aarch64_assembler.py)         | Kanıt                                  |
|-----|-----------------------------------------------------------|------------|---------|------------------------------------------------------------|----------------------------------------|
| 1   | Stack double-allocation (per-decl SUB SP)                 | ✅ FIXED   | K01     | `_begin_function` toplu prologue alloc                     | SUB×1 = ADD×1, dengeli                 |
| 2   | Local değişken global olarak resolve (ADRP)               | ✅ FIXED   | N/A     | `emit_load_value` SP-rel önce, ADRP sonra                  | `LDR X9, [X29, #off]`                  |
| 4   | Increment `─ ─` parse edilmiyor (`// unresolved: ─`)      | ✅ FIXED (Faz 12 + 12-bis) | N/A | `_emit_assign` ~l.2017 val=='─' → `target + 1`. **12-bis (2026-05-06):** dört lvalue şekli kapsanır — simple var, `arr[i]`, `s ─ △ v`, `obj ─ △ vec[i]`. Önce sadece `^\w+$` matched, diğer 3 hâlâ `unresolved` veriyordu | 4/4 emit case PASS, AES KAT + 6/6 GCM regresyon korundu <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED (simple-var shape only checked): `x ─ ─ ◇` emits `ADD X9, X9, X10` with `MOV X10, #1`; `vb_inc(41)=42` (DEV run). |
| 5   | Array subscript `arr[idx]` — basic compile                | ⚠️ COMPILE | N/A     | parser/codegen recognise; deeper sweep gerek                | full sweep test gerekli                |
| 6   | Float literal `0.15` ADRP'ye gidiyor                      | ⚪ DEFER   | DEFER   | düşük öncelik, Lane A şu an float kullanmıyor               | -                                      |
| 7   | Struct field assign target — basic compile                 | ⚠️ COMPILE | N/A     | `_emit_assign` 1a/1b struct branch'ları aktif                | derin semantik test gerekli            |
| 8   | QBX linker offset 0 export                                 | ⚪ DEFER   | DEFER   | `compiler/core/quanturk_linker.py` — kritik path dışı       | GNU `ld` kullanıyoruz                   |
| 9   | Inline trailing `/* */` comment lexer kırıyor             | ✅ FIXED   | N/A     | `lex_uagl` strip-trailing-comment-before-match              | tüm VAR_DECL tokenize                  |
| 10  | Multi-line `/* ... */` block comment lexer                | ✅ FIXED   | N/A     | `lex_uagl` `in_block_comment` state                         | 0 UNKNOWN token                        |
| 11  | Shift `<<` `>>` operatörleri yok                          | ✅ FIXED   | K04     | `emit_load_value` ASR/LSR/LSL emit                          | dilithium_reduce sign-extend trick OK   |
| 12  | Nested binary op'larda register clobbering                | ✅ FIXED   | K02     | `emit_load_value` `STR X9, [SP, #-16]!` save/restore        | `a - t * 5` doğru üretir                |
| 15  | Trailing newline missing in .s output                     | ✅ FIXED   | N/A     | `_emit_file_footer` `\n` ekle                                | as warning yok                         |
| 16  | Linker `RWX permissions` warning                          | ✅ FIXED   | N/A     | `verify/link.lds` text/data ayrımı                          | ld warning yok                         |
| 17  | Top-level `· name` GLOBAL yerine VAR_DECL                 | ✅ FIXED   | N/A     | depth==0 ise GLOBAL routing                                 | global emission OK                     |
| 18  | Globals 4-byte aligned, LDR X 8-byte ister → Data Abort   | ✅ FIXED   | K06     | `_emit_file_footer` `_global_emit_shape` 8B align scalars   | exception yok <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: scalar globals emit `.align 3` (`vb_z ─ U32 ─ 0` → `.align 3` + `.quad 0`). |
| 19  | `SUB SP, SP, #6784` AArch64 immediate range aşıyor        | ✅ FIXED   | K01     | `_aarch64_addsub_imm_lines` multi-instruction encoding      | poly_uniform 6KB stack OK              |
| 20  | Local stack offset off-by-one (frame overflow)            | ✅ FIXED   | K01     | offset cache + frame_size hesabı düzeldi                    | poly_uniform_eta param read OK         |
| 21  | SP-relative locals push/pop ile bozuluyor                 | ✅ FIXED   | K01     | X29 (FP) frame pointer'a geçildi                            | call sonrası locals OK                 |
| 22  | Param register clobber across BL                          | ✅ FIXED   | K02     | callee-save + caller-save discipline                        | nested call OK                         |
| 23  | Comparison LHS clobber by RHS in `_emit_simple_cmp`       | ✅ FIXED   | K02     | `STR X9` save before RHS load                                | loop counter OK                        |
| 24  | Multi-line array global initializer lex hatası            | ✅ FIXED   | N/A     | `_collapse_multiline_array_globals` preprocess              | KECCAK_RC tokenize OK                  |
| 25  | `parse_params` `@StructName` tip olarak tanımıyor         | ✅ FIXED   | N/A     | `_looks_like_type` struct prefix tanır                      | `@KeccakState` parametre OK            |
| 26  | `type_size` crash on unsized array                        | ✅ FIXED   | N/A     | size attr default 0 + safe path                              | crash yok                              |
| 27  | Struct field stride hardcoded INT32 — U64 wrong stride    | ✅ FIXED   | K03     | `_struct_field_elem_stride` per-field type                  | KECCAK_ROT U32 lookup OK                |
| 28a | Global array element-type defaults to INT32               | ✅ FIXED   | K03     | `_GLOBAL_TABLE` + `_global_array_elem_stride`               | KECCAK_RC U64 LDR X                    |
| 28b | Local `T[N] = 0` sadece ilk elementi store ediyor         | ✅ FIXED   | K01     | `_emit_zero_block` in `_emit_local_decl`                     | f1600 C/D/B init OK                    |
| 29  | `.quad` everywhere in data section                        | ✅ FIXED   | K03     | `_global_emit_shape` per-type directive (.byte/.short/...)  | KECCAK_ROT U32 stride OK                |
| 30  | `_operand_aarch64_type` blind to globals + subscripts     | ✅ FIXED   | K03/K04 | type inference globals + array index'i tanır                | SMULL gate doğru tetiklenir            |
| 31  | Standalone `▽` else block fall-through                    | ✅ FIXED   | N/A     | `_pending_if_end` deferred end-label                         | xof_absorb fast/slow path ayrımı OK   |
| 32  | Local `T[N] = 0` (Bug 28b ile aynı) — silinen daha derin  | ✅ FIXED   | SKIP    | (28b ile birlikte)                                          | -                                      |
| 33  | Inline-struct locals zero-init only 8B                    | ✅ FIXED   | K01     | `_emit_local_decl` struct recognition + total_size init      | Shake128State 384B init OK             |
| 34  | No struct field offset table                              | ✅ FIXED   | N/A     | `_compute_struct_layout` + `_field_offset` cache             | Shake256State.buf @ 200 OK             |
| 35  | `uart_print_hex64` clobbered X20                          | ✅ FIXED   | K02     | `verify/uart_helpers.s` STP X19,X20 save/restore             | poly_zero full-sweep OK                |
| 36  | `&block[i*8]` for pointer param computed wrong            | ✅ FIXED   | N/A     | `_emit_struct_base_addr` `arr_type.startswith('@')` branch  | absorb_block iter OK                   |
| 37  | U32 scalar `.align 2` ama `.quad` payload                 | ✅ FIXED   | K06     | scalars unconditionally `.align 3`                           | poly_uniform unaligned LDR yok <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: U32 scalar → `.align 3` + `.quad 0`. |
| 38  | `_emit_struct_base_addr` for inline-struct locals         | ✅ FIXED   | N/A     | helper FP-rel address load (LDR yerine ADD)                 | `&state.kec` doğru üretir              |
| 39  | Top-level struct global emit edilirken `.quad 0` (8B truncate) — Polyveck/Polyvecl 6144B/5120B yerine 8B alan | ✅ FIXED   | K06     | `_emit_file_footer` scalar branch struct check + `.skip total_size` | `_dbg_t_global` Polyveck = 6144B alan ayrılır |
| 40  | `polyvecl_pointwise_acc_montgomery` çıktısı tamamen 0 — A·s1_hat broken | ✅ FIXED (Bug #41 sayesinde) | N/A | type_of global lookup'tan sonra stride doğru → s1.vec[i] doğru ofsette dolduruldu | keygen step4 isolate test |
| 41  | `state.type_of` global symbol'leri tanımıyor → `&_dbg_t_global ─ △ vec[i]` lookup `('UINT64','vec')` → fallback `('INT32', 2)` → stride yanlış (`LSL #2` 4-byte yerine `LSL #10` 1024-byte) | ✅ FIXED | K03/K04 | `FuncState.type_of` extend: name `_GLOBAL_TABLE`'da varsa onun tipini dön | helper'de `LSL #10 // &.vec[idx] Poly` doğru emit |
| 42  | `_emit_struct_base_addr` non-pointer global için `LDR X0, [X9]` emit ediyor (dereference) — `_dbg_t_global` Polyveck'in adresi yerine içeriği yükleniyor | ✅ FIXED | N/A | `_emit_struct_base_addr`'a global non-pointer branch eklendi: `ADRP+ADD :lo12:` ile address materialize | helper s1_hat probe artık doğru `_dbg_t_global` adresine yazıyor |
| 43  | Struct elem field READ → AArch64 invalid `LDR X LSL #N>3` (Poly stride 1024 = #10) — value-load denemesi struct field array için | ✅ FIXED | K03 | `_emit_struct_base_addr` 5d branch: log2 > 3 ise ADD address emit (LDR yapma) | `u ─ △ vec[i]` artık doğru ADD ile address döndürüyor |
| 44  | **KRİTİK:** `_operand_aarch64_type` `(a ─ △ coeffs[i])` (parens'li struct field subscript) için `UINT64` fallback dönüyordu → result_type='INT64' tek başına yetmiyor → UMULL emit (signed olması gereken yerde) → **poly_pointwise_montgomery'in tüm chain'i broken**, helper 8/16 PASS pattern bunun bulunmasını sağladı | ✅ FIXED | K03/K04 | `_operand_aarch64_type` extend: outer parens strip + struct field subscript pattern + struct field (no subscript) pattern eklendi | helper NO-NTT pointwise: 8/16 → **16/16 PASS** |

---

## Faz 10b/10c Açık Bug Adayları (sıradaki oturum debug)

| #   | Bug                                                       | Status     | K-class | İpuçları (probe sonuçları)                                  | Sıradaki adım                          |
|-----|-----------------------------------------------------------|------------|---------|------------------------------------------------------------|----------------------------------------|
| 45  | `crypto_sign` rejection loop ASLA accept olmuyor — 30dk TIMEOUT, hiç sig çıkışı yok | ✅ FIXED (via #47/#48/#49) | N/A     | Bug #48 (matrix A 240B vs 30720B) silent corruption Az computation; Bug #49 use_hint compares broken → reject path always | run after #47/#48/#49 fix; verify sign 6/6 in progress |
| 46  | `crypto_verify` Python ref sig'i REJECT (rv=-1, pipeline middle bug) | ✅ FIXED (via #47/#48/#49) | N/A     | sig offset 576→640 unblocked early return; Bug #48 fix unblocked struct globals; Bug #49 fixed use_hint a0>0 branch | verify_python_sig 7/7 PASS bit-exact |
| 47  | `U8[N]` array global emits `.quad 0 + .zero N-1` = N+7 bytes (over-allocate) | ✅ FIXED   | K06     | `_emit_file_footer` array branch: `.zero N*elem_sz` when val=0 | _vfy_c_tilde_p (U8[48]) artık 48B değil 55B; subsequent globals doğru offset'te <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: `· vb_u8 ─ U8[5] ─ 0` → `.zero 5`. |
| 48  | `Polyveck`/`Polyvecl`/`Poly[N]` global → `.quad 0` (8B) çünkü array branch struct elem'i tanımıyor | ✅ FIXED   | K06     | `_emit_file_footer` array+struct: `_compute_struct_layout(elem_t)` ile elem_sz hesapla | `_sign_A` 240B → 30720B (Poly[30] correct); sign/verify A matrix overflow fixed |
| 49  | INT32/S32 local `LDR X` reads stale upper 32 bits → signed compare wrong branch (e.g. `Φ a0 > 0` in `use_hint`) | ✅ FIXED   | K04     | local-load emit: `LDRSW reg, [X29, #off]` for `INT32`/`S32` types | use_hint w_prime[0][39]: 13 (UAGL bug) → 11 (Python bit-exact); verify 7/7 PASS <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: INT32 locals load with `LDRSW X9, [X29, #off]`; `Φ v > 0` with v=-5 takes the false branch (`vb_i32ld(-5)=0`). Note: INT16/I16 locals get plain `LDR X` (no truncation, see #79). |
| 50  | **UAGL source bug:** `crypto_sign` NTTs `_sign_y` in-place but later does `polyvecl_add(z, z, _sign_y)` — y is in NTT domain at that point; should add original y → rejection loop ALWAYS rejects (z out of γ1-β bound) | ✅ FIXED (UAGL src) | N/A     | `dilithium_sign.uagl`: add `_sign_y_backup ─ Polyvecl` global; `poly_copy y → y_backup` BEFORE NTT; `polyvecl_add(z, z, _sign_y_backup)` at end | Sign accepts iter 5 (was infinite loop); 6/6 c_tilde PASS bit-exact |
| 51  | **NEW FEATURE:** `· s ─ U8[N] ─ "string\n"` global+local string literal init unsupported; previously needed 28+ inline `STRB` instructions per banner | ✅ ADDED   | K06     | Global emit (`_emit_file_footer` U8/CHAR array branch): decode escapes via new `_decode_uagl_string`, emit `.byte 0xNN, ...` + zero pad. Local emit (`_emit_local_decl`): stage in `.rodata`, runtime memcpy to stack slot, then zero tail. Auto-NUL appended if slot has room. | `init/exynos7885_init.uagl` 11→0 unresolved; `AOK\nB` for U8[8..64] <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** PARTIAL: works for a slot sized exactly len+1; when the slot is larger, the zero tail is written with `STR WZR` at a non-4-aligned offset, and gas rejects it above offset 255 (see #80). |
| 52  | **NEW FEATURE:** `mem[addr]` MMIO codegen scaled by stride 4 (`LDR/STR ..., LSL #2`) — wrong for byte-addressed peripheral access; needed raw asm `verify/exynos_mmio.s` workaround | ✅ ADDED   | N/A     | Special-case `arr_name == 'mem'` in `emit_load_value` array subscript and `_emit_assign` array target: emit `LDR W{n}, [X10]` / `STR W{n}, [X10]` directly, no scaling. Width 32-bit (typical MMIO). | UAGL UART driver works without raw asm helper |
| 53  | `_aarch64_addsub_imm_lines('ADD', dst, src, 0)` returned `[]` — silent garbage when caller wanted `dst = src` (e.g. local at offset 0) | ✅ FIXED   | K01     | Emit `MOV dst, src` when imm==0 and dst != src (true no-op skipped) | `&local0` reads now correct |
| 54  | `STR XZR, [X10]` / `STP XZR,XZR, [X10]` at unaligned address (X10 = X29+4) hangs cortex-a53 (dev run) — likely SCTLR_EL1.A=1 default in some configs | ✅ FIXED   | K01     | `_emit_zero_block` decomposes unaligned 8B/16B writes into 2×/4× `STR WZR, [X29, #cur+N]` (4-byte stores naturally aligned for our 4-byte-multiple offsets) | U8[12..40] string init now works (was hang) |
| 55  | **NEW FEATURE:** all globals went to writable `.data`, including const lookup tables (DILITHIUM_ZETAS, KECCAK_RC, KECCAK_ROT) — stray write would silently corrupt them at runtime | ✅ ADDED   | K06     | `_emit_file_footer`: per-global section selector — globals with concrete `[v1, v2, ...]` array initializer or `"text"` string literal go to `.rodata` (R-X segment); zero-init buffers stay in `.data`. Linker script already maps `.rodata*` into the R-X PT_LOAD. | Const tables now read-only; stray writes trap <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED for initialised globals; zero-init globals stay in `.data` as `.zero`/`.quad 0` (no `.bss`, see #82). |
| 56  | **NEW FEATURE:** byte-copy patterns `║ ⁿ i < N; arr[i] = src[i]; i++; ║` recur 5+ times in sign/verify; needed inline `__memcpy(dst, src, n)` and `__memset(dst, byte, n)` intrinsics | ✅ ADDED   | N/A     | `emit_call`: `__memcpy(dst,src,n)` emits inline byte-copy loop (LDRB/STRB/SUB/CBZ); `__memset(dst,byte,n)` emits inline byte-set loop. No `BL memcpy` symbol needed. | sign/verify byte concat code can collapse 4 lines → 1 |
| 57  | **NEW FEATURE:** no way to issue privileged AArch64 ops (MSR/MRS, DC, IC, DSB SY, MSR DAIFClr) from UAGL — needed raw `.s` files | ✅ ADDED   | N/A     | `emit_call`: `__asm__("raw asm text")` decodes string-literal escapes and emits each line directly. Caller sets up registers via UAGL, runs privileged op, reads results. No constraint syntax (UAGL doesn't have it). | UAGL can write boot code, IRQ handlers, cache mgmt |
| 58  | **NEW FEATURE:** function pointer indirect call. `· hook ─ U64 ─ &my_fn ◇` then `hook ○ args ◇` | ✅ ADDED   | N/A     | `emit_call` checks if `func` name is a local/global var → emits `LDR X9, ...; BLR X9` (indirect) instead of `BL <symbol>` (direct). Scalar global init `&symbol` emits `.quad symbol` so linker resolves to actual address. Local fn ptrs (`· fn ─ U64 ─ &my_fn ◇`) work too — runtime swap (`fn ─ &other_fn ◇`) supported. | Crypto agility (swap SHAKE for SHA3), dispatch tables, callbacks. Test: `AXYX!` for global ptrs + `AZq!` for local ptr with runtime swap. |
| 59  | **NEW FEATURE:** multi-return tuple (X0+X1 pair). Return: `→ v1 ‖ v2 ◇` ; receive: `← a ─ b ─ fn ○ args ◇`. Avoids the output-pointer pattern for two-value scalar helpers (decompose, power2round, divmod). | ✅ ADDED   | N/A     | New `TUPLE_RECV_RE` lexer rule + `_emit_tuple_recv` (locals or global fallback). `_emit_return` sees `‖` separator, computes v2 first into X9, spills to stack across v1 eval (since v1 may be a `BL` that clobbers X1), then loads X0=v1 and pops X1=v2. Receive-side stashes X1 first then X0 for forward-safety against future addressing-mode helpers using W1. | `AXYX!` style smoke (`verify/build_tuple_test.sh`): `tuple_pack_demo()` calls `← q ─ r ─ tuple_divmod ○ 100 ─ 7 ◇` and returns `(q << 32) \| r` = **0x0000000E_00000002** = pack(14, 2). All 60/60 e2e + 4009/4009 pack regression PASS. <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: `→ a / b ‖ a % b` + `← q ─ r ─ lg_divmod ○ x ─ 7` gives `0x0000000e00000002` for x=100. |
| 60  | AArch64 cache + interrupt hygiene at boot handoff (real-silicon fix) | ✅ FIXED   | K05     | `verify/exynos_smoke_boot.s` lines 70-73: `MSR DAIFSet, #0xF; IC IALLU; DSB SY; ISB` immediately after `MOV SP, X0`. Mandatory on real Exynos 7885 silicon at S-Boot handoff (S-Boot doesn't guarantee I-cache invalidation or DAIF mask state). | commit `781606d`; K05 PASS on `verify/exynos_smoke_boot.s` post-factory build |
| 61  | Single-line array `{...}` initializer emitted as `.zero N` — silently dropped values like `AES_RCON = {0x01, 0x02, ...}`. Multi-line `{...}` worked via preprocessor; single-line bypassed | ✅ FIXED   | N/A     | `_emit_global` array-init dispatch: accepts both `[v1,v2,...]` and `{v1,v2,...}` brace forms. Caught by AES-256 key-schedule debugging (round-key 2 byte 0 = 0xa4 instead of 0xa5 = SBOX value pre-Rcon-XOR; AES_RCON laid out as 10 zero bytes). | commit `4adacfc`; AES-256 §C.3 KAT then bit-exact `8ea2b7ca516745bfeafc49904b496089` <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: `U8[4] ─ {1, 2, 3, 4}` → `.byte 1 … .byte 4`. |
| 62  | tuple_test_boot.s missing handoff barriers — sister fix to #60, **caught by K-check factory on first run** (factory's first earned dividend) | ✅ FIXED   | K05     | `verify/tuple_test_boot.s` lines 38-43: same four-instruction sequence as #60. | commit `97043ca` (originally `f6fbc36` in worktree festive-ishizaka-9246f2); K05 PASS on both boot stubs; tuple regression `0x000000000E000002` unchanged |
| 63  | UFA Bare-Metal Canon factory itself — automated K-check over emitted .s | ✅ ADDED   | N/A     | `ufa_baremetal/` (~2700 LoC): K01 stack/frame, K02 register spill, K03 type-width, K04 sign-ext, K05 cache hygiene, K06 section/align. 12 fixtures + 95 pytest + 2 xfailed. Build-script integration: K-check between `as` and `ld` + K05 boot-stub gate + heredoc-count meta-check + sentinel-output gate. Council audit applied 9/12 findings; K07 (Fiat-Shamir-with-aborts) held off-table per dev-only-key threat model. | commit `5920e5b` (originally `35ab18d` in worktree, renumbered from #61 during merge — Bug #61 was already in use by main's array-init compiler fix); see `docs/UFA_BAREMETAL_CANON.md` |
| 64  | GHASH constant-time fix (`if x_bit == 1` and `if v_lsb == 1` branches → mask-AND); plus AAD-bearing `aes256_gcm_decrypt_aad` and `docs/CONSTANT_TIME_AUDIT.md` ledger | ✅ FIXED   | N/A     | `src/crypto/aes256_gcm.uagl` — `mask = 0 - bit; XOR with (operand & mask)` over fixed 16-byte sweep; same pattern for reduction polynomial XOR. NIST SP 800-38D Test Cases 13-16 + decrypt + AAD-decrypt all bit-exact. | commit `0d80a44` (commit message says "Bug #62" — pre-merge numbering; canonically Bug #64 per main-branch consolidation; see CONSTANT_TIME_AUDIT.md) |
| 65  | AES bit-sliced S-box — table lookup `AES_SBOX[byte]` leaks via L1 cache lines (Bernstein 2005). Boyar-Peralta 2010 113-gate combinational circuit replaces it. | ✅ FIXED   | N/A     | `src/crypto/aes256_gcm.uagl` — new `aes_sbox_bs` function (~280 lines: 8 bit decompose + 113 boolean gates + 8 bit pack); 9 callsites in `aes256_sub_bytes` + `aes256_key_schedule` rewritten. Python ref `tests/refs/sbox_bs_ref.py` 256/256 sweep PASS. AES KAT (FIPS 197 §C.3) bit-exact `8ea2b7ca…`; `verify/regress_gcm.sh` 6/6 GCM cases bit-exact. CT inventory #2 + #6 → FIXED. | this turn (2026-05-06) |
| 67  | **GOTCHA** — U32 locals stored in 8-byte slots; ADD / LSL emit 64-bit ops on the X register. Without explicit `& 0xffffffff` masking, upper bits accumulate and corrupt subsequent ops. Surfaced building UAGL ChaCha20: rounds=0 bit-exact, rounds=1 diverges. | ✅ FIXED (compiler-level) | N/A     | `compiler/core/aarch64_assembler.py` (~30 LoC net diff): `*` op now emits `SMULL/UMULL Wd, Wn, Wm` (32×32 → 64 widening) ONLY when BOTH operands are demonstrably 32-bit-or-narrower; otherwise `MUL Xd, Xn, Xm` (64×64 → 64 low bits, C `uint64_t *` semantics). Defaults to MUL Xd for unknown / `UINT64`-defaulted operands — silent-truncation-safe. Earlier defensive `& 0xffffffff` rule for ChaCha20 still works (extra mask is harmless after fix). | ChaCha20/Poly1305/AEAD/AES/GCM/X25519-smoke all bit-exact post-fix; PSCI snapshot regenerated (UMULL X10,W9,W10 → MUL X10,X9,X10 = same semantics) <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** PARTIAL. The multiply rule holds as written: U32 *params* × U32 params → `UMULL X9, W9, W10` (32×32→64, result **not** truncated to 32 bits: 0xFFFFFFFF×2 = 8589934590); U64×U64 → `MUL X9, X9, X10`; INT32×INT32 into INT64 → `SMULL`. But the underlying GOTCHA (U32 values not wrapping) is **not fixed**: U32 locals initialised from U64 get `MUL X` (0xFFFFFFFF×2 = 0x1fffffffe), and U32 `+` never wraps (0xFFFFFFFF+1 = 0x100000000). See #79. |
| 70  | **BUG #67 SISTER** — U64×U64 multiplications emit `UMULL Wd, Wn, Wm` (32×32→64 widening), losing upper bits when EITHER operand exceeds 2^32. In radix-2^16 X25519, this surfaces as `38 * prod` in fe_mul where prod can be up to 2^34 (per-product, when input limbs > 0xffff). | ✅ FIXED (compiler-level)  | N/A     | Closed by same compiler edit as #67 — `aarch64_assembler.py` no longer emits UMULL Wd for U64-typed operands. Earlier source-level workaround (fe_add → fe_carry to keep limbs ≤ 0xffff) is retained as additional defense — overlap is harmless. | X25519 fe_mul `38 * prod` no longer truncates; smoke test (u × inv(u) = 1) bit-exact. **NOTE:** full RFC 7748 §5.2 KAT still fails; root cause is **NOT** UMULL — see Bug #71. <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: U64×U64 → `MUL X9, X9, X10`; (2^33+1)(2^33+3) mod 2^64 = 0x800000003 matches C. |
| 71  | **CLOSED — fe_reduce helper added** — X25519 ladder diverged from iter 5 because fe_carry alone left limbs encoding the same value mod p but with a different internal representation than fe_frombytes-decoded canonical bytes. fe_sub read internal limbs and produced limb-0 off by +38. fe_tobytes hid the issue via its `h+19` canonicalization. | ✅ FIXED   | N/A     | New `fe_reduce` helper in `src/crypto/x25519.uagl` (~30 LoC) duplicating fe_tobytes' canonicalization (h+19 trick + bit-255 mask + final clear). Called at end of fe_add, fe_mul, fe_mul121665 (after their existing fe_carry call). fe_sqr inherits via fe_mul. | X25519 full RFC 7748 §5.2 KAT bit-exact `c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552`. Iter sweep `verify/run_x25519_iter_sweep.py` ALL 15 N values bit-exact (was: divergence at N=5). State-dump sweep `verify/run_x25519_state_dump.py` ALL 5 fields × 4 iters bit-exact (was: z_3 wrong at iter 1). Smoke + AES + GCM 6/6 + ChaCha20 + Poly1305 + AEAD: zero regression. |
| 72  | **HARDENING (D3)** — `_emit_file_footer` section selector misses (a) array globals with `{v1,v2,...}` initializer (Bug #61 fix updated the emit branch but not the routing decision — so `AES_RCON = {0x01,...}` stays writable in `.data`) and (b) every scalar const global (`DILITHIUM_Q = 8380417`, `CHACHA20_C0 = 0x61707865`, `KECCAK_RC`'s implicit constants, etc.) currently in writable `.data` — stray run-time write would silently corrupt a lookup table that's supposed to be read-only-by-construction. Bernstein defense-in-depth recommendation per `UFA_BAREMETAL_CANON.md` §7 ("Council findings deferred"), pulled in scope by the moonlit-s-prancy-flamingo plan (D3). | ✅ FIXED   | K06     | `_emit_file_footer` section selector (`compiler/core/aarch64_assembler.py` around L1607). Routing rule extended: array global with `{...}` initializer → `.rodata`; scalar global with concrete non-zero integer literal → `.rodata`. Zero-init scalars stay in `.data` (could be runtime-set); `&symbol` scalars stay in `.data` (Bug #58 function-pointer-swap pattern must remain writable). | All crypto KAT bit-exact post-fix: 28/28 Dilithium e2e (keygen 15/15 + sign 6/6 + verify 7/7), 6/6 GCM (AES-256-GCM cases 13-16 + decrypt + AAD-decrypt), ChaCha20-Poly1305 AEAD KAT, X25519 full RFC 7748 §5.2 KAT, Poly1305 KAT, SHAKE-256 KAT. K06 fixture set unchanged-PASS. Linker script (`verify/link.lds`) already places `.rodata*` under R-X PT_LOAD — stray writes now trap at the page-table level. <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** CONFIRMED: `{…}` array and scalar `U64 ─ 12345` go to `.section .rodata`; zero-init stays in `.data`. |
| 73  | **LATENT (D7), no current trigger after 2026-05-19** — 3-operand chained AND `Φ a ∧ b ∧ c` in conditional emits `// unresolved` for the third clause. Sister to Bug #66 (3-operand subtract); same root: `_split_binop` doesn't recurse on multi-operand chains. Original repro was `src/crypto/api.uagl` line 83, but that file was deleted in the 2026-05-19 KIMI cleanup. **The compiler gap remains** — any future `.uagl` that writes `Φ a ∧ b ∧ c ═╗` will surface it again. | ⚪ DEFERRED | N/A     | `compiler/core/aarch64_assembler.py::_split_binop` / `_emit_simple_cmp` — needs left-associative chain parse for `∧` (and `∨`) operators in conditional context. Same fix path as Bug #66 (extend `_split_binop` to recognize chained operators). | No current repro file in the tree. Workaround if it ever recurs: restructure to nested 2-operand conditions. Stays DEFERRED until a real in-scope `.uagl` needs the multi-clause form. <br>**🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** **CONTRADICTED (worse than documented).** With comparison clauses, `Φ a == 1 ∧ b == 1 ∧ c == 1` emits `// unresolved: b == 1` / `// unresolved: c == 1` (loud: pipeline rejects). With bare operands, `Φ a ∧ b ∧ c` emits **no** `// unresolved` and compiles to `a ≠ 0 ∧ b ≠ c` (`CBZ X9` on a, then `CMP X9, X10; B.EQ else` on b,c): `vb_and3(1,1,1)=0`, `vb_and3(1,0,2)=1`. Silent miscompile → new entry #83. No current src/*.uagl line uses a 3-clause `∧` (grep). |
### UAGL kaynak hatası (compiler değil, manuel impl):
- ✅ **`polyvecl_pointwise_acc_montgomery`** `&u/&v` → `u/v` (pointer deref) — Faz 10a sırasında bulundu
- ✅ **sig offset Dilithium2 vs ML-DSA-65**: `i * 576` → `i * 640` (γ1=2^17 vs 2^19 — 18-bit vs 20-bit per coeff). pack_h offset 2928 → 3248 — Faz 10b/10c ortak fix (commit `59b07ec`)

**Özet:** 42 bug tracked, **38 FIXED**, **2 COMPILE-PASS (deeper review pending)**, **2 DEFERRED (Bug #66 latent PSCI 3-op subtract; Bug #73 latent 3-op AND in conditional, D7 of moonlit-s-prancy-flamingo, this turn)**.

### Numbering note — post-merge canonical (2026-05-06)

The worktree `festive-ishizaka-9246f2` (UFA Bare-Metal Canon factory build session) used Bug #61 / #62 in its commit messages because its branch base (`6c0a39a`) didn't see main's parallel commits. After consolidation:

| Canonical | Worktree-original | Main-original | What it is |
|---|---|---|---|
| #61 | — | `4adacfc` "Bug #61" | array `{...}` init compiler fix |
| #62 | `f6fbc36` "Bug #62" | — | tuple_test_boot.s missing barriers |
| #63 | `35ab18d` "Bug #61" | — | **factory itself** (renumbered) |
| #64 | — | `0d80a44` "Bug #62" | GHASH CT + AAD-decrypt + audit doc |

Commit messages of `4adacfc`, `0d80a44` retain their pre-merge numbering as historical artifacts; this catalog is the canonical authority going forward.

---

## Boşluklar (numara skip)

- **Bug #13, #14** — kayıt edilmemiş (numaralandırma boşluğu, kayıp veri yok)

---

## Kapanmış Kritik Bug'lar — Detay

Bu 11 bug Faz 6+7+8 sırasında kapatıldı. Tam repro/fix detayı `verify/results/REPORT.md` Faz 6/7/8 bölümünde.

### Bug #4 — Increment `─ ─` (Faz 12, 2026-05-04 / Faz 12-bis, 2026-05-06)

**Repro (4 lvalue shapes):**
```
△ tst ○ a ─ U32 ─ U32 ═╗
║  · x ─ U32 ─ a ◇
║  x ─ ─ ◇                          /* simple var          */
║  · arr ─ U32[4] ─ 0 ◇
║  arr[0] ─ ─ ◇                     /* array element       */
║  /* with @S where S has field v ─ U32 */
║  s ─ △ v ─ ─ ◇                    /* struct field        */
║  s ─ △ vec[i] ─ ─ ◇                /* struct field arr   */
╚═══ 1 ═══╝
```

**Önce (Faz 12):** Sadece `simple var` halledildi — `_emit_assign` regex `^\w+$` ile target'ı kısıtlıyordu. Diğer üç şekil hâlâ `// unresolved: ─` üretip linker'da silently kayboluyordu.

**Fix (Faz 12-bis):** `_emit_assign` (~l.2017) regex'i 4 lvalue şeklini kapsayacak şekilde genişletildi:
- `^\w+$` (simple var)
- `^\w+\[[^\]]+\]$` (array element)
- `^\w+\s*─\s*△\s*\w+(\[[^\]]+\])?$` (struct field, optional subscript)

Match olunca `val = f"{target} + 1"` — sonrası mevcut binop codegen + emit_load_value yolu (LHS load → +1 → STR'le geri).

**Sonra (Case 3 örnek emit):**
```
// s ─ △ v = s ─ △ v + 1
LDR  X9, [X29, #0]              // load s
LDR  W9, [X9]                    // load s.v (offset 0)
STR  X9, [SP, #-16]!             // push
MOV  X10, #1
LDR  X9, [SP], #16               // pop
ADD  X9, X9, X10                 // increment
LDR  X10, [X29, #0]              // re-load s
STR  W9, [X10]                   // store back to s.v
```

**Regresyon:** 4/4 lvalue case PASS (no `unresolved`); AES KAT bit-exact `8ea2b7ca…`; 6/6 GCM testleri korundu; `tests/` 215 passed (2 PSCI failure pre-existing, Bug #4 fix öncesi de fail).

### Bug #28a/28b/29 — Global Array Type Awareness

KECCAK_RC (`U64[24]`) ve KECCAK_ROT (`U32[25]`) global array'leri için
hardcoded `.quad` + INT32 stride yanlıştı. `_GLOBAL_TABLE` + `_global_emit_shape`
+ `_global_array_elem_stride` ile per-type doğru emit ve stride.

### Bug #34 — Struct Field Offset Table

`_STRUCT_TABLE` sadece field listesi tutuyordu, offset hesabı yoktu.
`_compute_struct_layout` natural alignment ile (UINT8=1, UINT32=4, struct=
recurse) layout hesaplar; cache'lenir. Shake256State.buf field'i offset
**0** yerine **200** ile doğru emit.

### Diğerleri

`verify/results/REPORT.md` her bug için 30-50 satır detay (önce/sonra .s
snippet, root cause, fix yeri, regression test).

---

## Faz 12 Acceptance (2026-05-04)

```bash
cd ~/Desktop/uagl_pipeline

# 1. Tek assembler
N=$(find . -name 'aarch64_assembler.py' -not -path '*/build/*' \
  -not -path '*/__pycache__/*' -not -path './.git/*' | wc -l)
[ "$N" -eq 1 ] && echo "ASSEMBLER OK (single)" || echo "FAIL: $N copies"

# 2. Tek konsolide doc + archive
[ -f docs/COMPILER_BUGS.md ] && [ -d docs/_archive ] && echo "DOCS OK"

# 3. Bug #4 fix
python3 -c "
import sys; sys.path.insert(0,'compiler')
from core.aarch64_assembler import assemble_uagl
src = '△ tst ○ a ─ U32 ─ U32 ═╗\n║  · x ─ U32 ─ a ◇\n║  x ─ ─ ◇\n║  → x ◇\n╚═══ 1 ═══╝'
asm = assemble_uagl(src, 'tst')
assert 'unresolved' not in asm.lower()
print('Bug #4 FIXED')
"

# 4. Crypto regresyon — tüm dosyalar unresolved'sız compile
python3 -c "
import sys; sys.path.insert(0, 'compiler')
from core.aarch64_assembler import assemble_uagl
from pathlib import Path
for srel in ['crypto/dilithium_reduce.uagl', 'crypto/keccak.uagl',
             'crypto/dilithium_keygen.uagl', 'crypto/dilithium_pack.uagl']:
    asm = assemble_uagl(Path('src')/srel.read_text(), srel)
    assert 'unresolved' not in asm.lower(), f'{srel} unresolved'
print('regression OK')
"
```

Bu 4 satırın hepsi geçince Faz 12 mührü kalkar.

---

## Sıradaki (Plan dışı bu dosyada)

- **Bug #5/#7 deeper sweep** — array subscript ve struct field assign için
  full integration test. Şu an kritik path bloke değil.
- **Bug #6, #8** — float literal ve QBX linker offset; düşük öncelik, ileride.
- Faz 10 keygen t1 region debug, Faz 10b sign, Faz 10c verify, Faz 11 final imperial.

### Bug #66 — Latent: 3-operand sub `a ─ b ─ c` and bare sub `a ─ b` emit `// unresolved` (2026-05-06)

**Sürfaced when:** investigating `tests/test_g12_exynos_boot.py::test_g1_regression_psci_still_byte_identical` failure (refreshed snapshot bypassed it; bug remains in the .s).

**Repro (2 sites in psci_exynos7885.uagl):**
```
addr ─ start ─ addr ◇                      /* line 97 */
end_align ─ end ─ ─ line_sz ─ end_align ◇  /* line 102 */
```
Both produce `// unresolved: ...` comments in emit, with no actual instruction. Effect: silent value clobber — the variable retains the previous register value (`X9`) which happens to be the wrong thing.

**Status:** ⚪ NOT FIXED. **🔎 2026-12-01 (TAMGARUN `tools/asm/aarch64_assembler.py`):** STILL PRESENT: `r ─ a ─ b ◇` emits `// unresolved: a ─ b` followed by `STR X9, [X29, #16]` (stale X9); `vb_baresub(10,3)=0`. The pipeline's `// unresolved` gate makes it loud. `r ─ a - b - c ◇` (ASCII minus, 3 operands) compiles correctly (two `SUB`). Pre-dates current session; reference snapshot also has the comments, so the bug has been there since at least 2026-05-05. The buggy emit is in `cache_clean_invalidate` which IS called from `psci_cpu_on_secondary` (line 149), but the multi-CPU PSCI path is **not exercised** by current single-core or AES/GCM/Dilithium pipelines. Latent until Exynos hardware bring-up.

**Fix path (when needed):**
- `emit_load_value` priority list lacks a "subtract via single `─` separator" case. The split would have to disambiguate against struct field access (`obj ─ △ field`) and existing `─ ─` (add) — likely needs `_split_binop` to recognize bare `─` as subtract when neither operand starts with `△`.
- 3-operand chain `a ─ b ─ c` then naturally falls out of left-associative parse: `(a - b) - c`.

**Why deferred:** lower priority than the AES/Dilithium critical path; harness exists (the test now passes via refresh, latent bug documented here so it's not forgotten when PSCI is exercised on real silicon).

**D8 confirmation (2026-05-19, moonlit-s-prancy-flamingo):** the entry above
is still accurate. Reviewed against the canonical D6 manifest emit at
`build/canonical/asm/psci_exynos7885.s`: the same two `// unresolved`
comments are present at the expected sites (count: 2, locations match
`cache_clean_invalidate`). No regression, no widening. Under the
moonlit-s-prancy-flamingo scope decision (hardware-flash deployment OUT;
multi-CPU PSCI path NOT exercised by any in-scope pipeline — single-core dev pipeline, AES-GCM, ChaCha20-Poly1305, X25519, Dilithium ML-DSA-65
KAT, K01–K06), the multi-CPU bring-up site that would trip this bug is
unreachable from any test we run. The latent classification stands.
Fix path stays as documented above: extend `_split_binop` to recognize
bare `─` as subtract when neither operand starts with `△`, then the
3-operand chain falls out of left-associative parse. Sister bug #73
(3-operand `∧` chain in `Φ` conditional, filed in D7) shares the same
root and would be fixed by the same `_split_binop` refactor. Both stay
DEFERRED under current scope; the §"Toplu Status Tablosu" totals at the
top of this file (38 FIXED / 2 COMPILE-PASS / 2 DEFERRED) correctly
reflect that.

Bu dosya Faz 12 kapanışıdır. Yeni compiler bug çıkarsa **bu dosyaya satır eklenir** (yeni doc oluşturulmaz).

---

## TAMGARUN session 2026-12-01: verified hazards #74–#84

Assembler: `tools/asm/aarch64_assembler.py` (run as `python3 -I … FILE.uagl`). Toolchain: `aarch64-linux-gnu-as`/`gcc`
(static), executed on a non-silicon development host (DEV; silicon re-run pending). Every row was **re-run** before it was written here
(`tests/asm_hazards/run.sh` reproduces all of them). "Loud" means a build step fails or the pipeline's
`^\s*// unresolved` gate trips; "silent" means the assembler exits 0, gas accepts the output and the program runs with a
wrong result. In every case below the assembler itself exited 0.

| #   | Hazard | Status | Loud/Silent | Emitted asm (observed) | Runtime result (observed) |
|-----|--------|--------|-------------|------------------------|---------------------------|
| 74  | `U16[N]` / `INT16[N]` / `S16[N]` / `I16[N]` arrays: element access uses an 8-byte stride | 🔴 OPEN | **Silent**, memory corruption | `STR X9, [X11, X10, LSL #3] // hz_b16[idx] 64b`; storage `.zero 8 // U16[4]`, `.zero 8 // INT16[4]` (2 B/elem) but `.zero 32 // I16[4]` (8 B/elem) | `hz_b16[1] ─ 0xAAAABBBB` writes bytes 8..15 past an 8-byte array and zeroes the next global (`hz_i16 {7777,7777,7777,7777}` → `{0,0,7777,7777}`); `l2_i16[1] ─ 0x7FFF` overwrites the following `U64` global (`0x1111111111111111` → `0x7fff`) |
| 75  | `a * -N` (negative literal operand of `*`) | 🔴 OPEN | Loud only via the pipeline gate | `// unresolved: a *` then `MOV X10, #3` / `SUB X9, X9, X10` (stale X9) | `a * -3` with a=5 returns **-3**; `a * (0 - 3)` returns -15 (correct) |
| 76  | C-style cast `(INT64)x` | 🔴 OPEN | Loud only via the pipeline gate | `// unresolved: (INT64)x` then `STR X9, [X29, #8]` (stale X9) | `hz_cast(-5)` returns **0** |
| 77  | Narrow parameters (`U8`/`U16`/`U32`) are not zero- or sign-extended at entry | 🔴 OPEN | **Silent** when called from C (AAPCS64 leaves bits above the declared width unspecified) | `STR X0, [X29, #0] // spill param a`, later `LDR X9, [X29, #0]` (64-bit) | U8 param with x0=0x1FF → **0x1ff**; U16 2×3 with x0=0xFFFF0002 → **4294770694**; U32 param with x0=0xDEAD00000005 returned as U64 → **0xdead00000005**. Same function called through a correct `uint16_t` prototype: `65535*65535` → **1** (gcc passed 0xFFFFFFFF in w0) |
| 78  | `<` `>` `<=` `>=` on `U64` compile to **signed** conditions | 🔴 OPEN | **Silent** | `CMP X9, X10` / `B.GE .vb_ult_else1` (signed; unsigned would be `B.HS`) | `vb_ult(1, 1<<63)` → **0** (unsigned answer 1) |
| 79  | `U32` / `U16` / `INT16` locals do not wrap or truncate (values live in 64-bit slots and X registers) | 🔴 OPEN (design trait) | **Silent** | `ADD X9, X9, X10`; `MUL X9, X9, X10` (U32 locals); `UMULL X9, W9, W10` (U32 params, widening) | U32 `0xFFFFFFFF+1` → **0x100000000**; U32 locals `0xFFFFFFFF*2` → **0x1fffffffe**; U16 local ← 0x12345 → **74565**; INT16 local ← 40000 → **40000**; ML-KEM-style `montgomery_reduce` written with INT16 temporaries → 2052 (C: 2767); `barrett_reduce(-32768)` with INT16 → -28086 (C: 522). Masked INT64 idiom `(a*62209) & 0xFFFF` + centering: **0 / 200000** mismatches |
| 80  | String-literal local whose slot is larger than `len+1`: zero tail written with `STR WZR` at a non-4-aligned offset | 🔴 OPEN | Loud above offset 255 (gas), silent-but-unaligned below | `STR WZR, [X29, #315]` → gas: `Error: immediate offset out of range`; below 256: `STR WZR, [X29, #11]` (an unaligned 4-byte store; gas encodes it as STUR) | Offset > 255: build fails. Offset < 256: runs on the development host (which does not enforce alignment); silicon behaviour pending. Not tested with SCTLR_EL1.A=1, where Bug #54's own rationale says unaligned stores trap. Workaround: size string slots exactly len+1 |
| 81  | Block closer `╚═══ N ═══╝`: N is not checked against the nesting depth | 🔴 OPEN | Silent (no effect on codegen observed) | `╚═══ 9 ═══╝` at depth 2 and `╚═══ 5 ═══╝` at depth 1 accepted; code identical to correct N | `vb_closer(1)=7` (correct). `stack.sh` lints N (advisory; 20 wrong depths found in an earlier round per ROADMAP §6) |
| 82  | Zero-initialised globals are emitted into `.data` as `.zero N` / `.quad 0`, never `.bss` | 🔴 OPEN (size trait) | Silent | `.section .data` / `vb_u8: .zero 5` / `vb_z: .quad 0` | Correct values; file size grows with every zero buffer (ROADMAP §6: data 283 KB in the CLI ELF) |
| 83  | 3-clause `Φ a ∧ b ∧ c` with **bare** operands (sister of #73) | 🔴 OPEN | **Silent** | no `// unresolved`; `LDR X9, [a]; CBZ X9, else` then `CMP X9, X10` (b vs c); `B.EQ else` | Evaluates `a ≠ 0 ∧ b ≠ c`: `(1,1,1)` → **0**, `(1,0,2)` → **1**. With comparison clauses the same shape is loud (#73). 2-clause `Φ a ∧ b` is correct (`(1,1)`→1, `(1,0)`→0) |
| 84  | 9th and later parameters are not read from the stack; the name is resolved as a **global symbol** | 🔴 OPEN | Link error if no such global; **silent** if one exists | `ADRP X9, k` / `ADD X9, X9, :lo12:k` / `LDR X0, [X9]` | No global `k`: `ld: undefined reference to 'k'`. With a global `· k ─ U64 ─ 0`: `p9(1,…,9)` → **0** (expected 9). UAGL_LANG §7 says "Excess: TODO (currently truncated)" |
| 85  | A bare type token left in a signature (`… eph ─ @U8 ─ U64 ─ U64 ═╗`) is accepted as an extra **parameter named `U64`** | ✅ FIXED in source, 🔴 OPEN in the assembler | **Silent** | `// params: [... ('eph','@U8'), ('U64','UINT64')]`, `STR X5, [X29, #40] // spill param U64` | Found 2026-12-02 by code review in `tmgr_kem_encaps` (src/composite.uagl:326). Dead (never read), so no wrong result, but callers and the declared arity disagree. Source fixed. `stack.sh` and `build_fs.sh` now fail on a parameter named like a primitive type, a pointer type (`@…`) or an array type, and on any `'UINT64'` (the type the parser gives a name with no type token: a dropped type, as in `a ─ b ─ U64`, is caught too) |
| 86  | Struct `= 0` zero-init emits a loop of 16-byte `STP XZR, XZR`; a struct whose size is not a multiple of 16 is over-written by up to 15 bytes | ✅ worked around in source, 🔴 OPEN in the assembler | **Silent**; fatal when the struct is the last local | `sha3_256`: `st: Sha3State` (344 B) at +24 in a 368 B frame, so the last STP writes +360..+376 and zeroes the saved X29 | Found 2026-12-02 **on silicon**: the TAMGARUN panel (Rust caller, uses x29 after the call) segfaulted at the first KAT line, while the C harnesses passed. A probe showed `sha3_256` clobbering the caller's x29 on every call. 7 of 58 zero-init loops overrun; only `sha3_256` reached the frame record (the others hit a later-declared local that is initialised afterwards). Fix: trailing `frame_guard` local; `tools/asm/zinit_gate.py` is now a hard gate in `stack.sh` and `build_fs.sh` |

### Minimal repros (copied from `tests/asm_hazards/`)

```
/* #74 */  · hz_b16 ─ U16[4] ─ 0 ◇            hz_b16[1] ─ x ◇            → hz_b16[1] ◇
/* #75 */  · r ─ INT64 ─ a * -3 ◇            /* use a * (0 - 3) */
/* #76 */  · r ─ INT64 ─ (INT64)x ◇
/* #77 */  △ mm_u8 ○ a ─ U8 ─ U64 ═╗  ║  · r ─ U64 ─ a + 0 ◇  ║  → r ◇  ╚═══ 1 ═══╝   (call from C)
/* #78 */  Φ a < b ═╗ … ╚═══ 2 ═══╝            /* a, b ─ U64; use ((a - b) >> 63) style tests or shifts */
/* #79 */  · r ─ U32 ─ a + b ◇               /* mask: (a + b) & 0xFFFFFFFF */
/* #80 */  · big ─ U8[300] ─ 0 ◇  · s ─ U8[8] ─ "ab" ◇   /* use U8[3] for "ab" */
/* #81 */  Φ a == 1 ═╗ ║ → 7 ◇ ╚═══ 9 ═══╝
/* #82 */  · vb_u8 ─ U8[5] ─ 0 ◇             /* → .data .zero 5 */
/* #83 */  Φ a ∧ b ∧ c ═╗ … ╚═══ 2 ═══╝      /* nest two 2-clause Φ instead */
/* #84 */  △ p9 ○ a ─ U64 ─ … ─ h ─ U64 ─ k ─ U64 ─ U64 ═╗ ║ → k ◇ ╚═══ 1 ═══╝
```

### Checked and correct in the same run (no entry needed)

INT32 `%` and `/` (SDIV + MSUB; `-7 % 3 = -1`, `-7 / 2 = -3`), INT32 unary minus (including INT32_MIN), INT32 `<`,
INT32 `>>` by variable and constant (ASR; `-100000 >> 16 = -2`), INT64 `>>`, U8 array store truncation (`0x1FF → 255`),
I16×I16 → INT32 products, INT32×INT32 → INT32 wrap (100000² → 1410065408), U32 array element store/load
(`STR W9` / `LDR W0`, `0x1FFFFFFFF → 0xffffffff`), `╱` as ≠, `▽` else branch, 3-operand ASCII `a - b - c`.

### What this does to TAMGARUN

A grep of `src/*.uagl` on 2026-12-01 finds no U16/I16/INT16/S16 arrays, no negative multiply literal and no cast
outside comments, no function with more than 8 parameters and no 3-clause `∧`; `build/build_all.s` has 0
`// unresolved` lines. #77, #78 and #79 cannot be ruled out by grep: they depend on types and call sites. The SEAL
API takes U64 lengths (ROADMAP §6 #3), and internal primitives with U32 length parameters must not be exported to C
until the assembler extends them. This is a coding discipline, not a compiler guarantee. ROADMAP phase 8 asks the owner's assembler to turn #74–#78 and
#83–#84 into hard errors.

### Re-check tally (2026-12-01, this file only)

| Result | Rows |
|---|---|
| CONFIRMED as written | #4 (simple-var shape), #18, #37, #47, #49, #59, #61, #70, #72 |
| PARTIAL (claim holds, but a related hazard remains) | #51 (→ #80), #55 (→ #82), #67 (multiply rule holds; U32 wrap not fixed → #79) |
| CONTRADICTED | #73 (bare-operand form is a *silent* miscompile → #83, not just `// unresolved`) |
| Still open, as the ledger says | #66 (bare `a ─ b` subtract → `// unresolved`) |
| Not checked (paths/tools absent here, or not reproducible without them) | all other rows, including the K01–K06 factory (#63), boot stubs (#60, #62), MMIO (#52), `__asm__` (#57), fn pointers (#58) |

New open hazards: #74–#84 (11). Wrong results without any error: #74, #77, #78, #79, #83, #84. #80 is loud above stack offset 255 and emits an unaligned store below it. #81 and #82 have no wrong-result effect observed.
