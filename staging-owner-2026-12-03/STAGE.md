# Staged TAMGARUN: owner fixes of 2026-12-03

Built 2026-12-03 (about 03:00 UTC) on the x86-64 build host. This is a build only: no aarch64 binary was run here, and nothing was deployed to the A8.

Baseline (the measured object, not changed): `/home/user/stack/src/primitives.uagl` (sha256 `18cade91…3df1`, 5742 lines) and `/home/user/stack/src/mlkem1024.uagl` (`d953b174…8a48`). Baseline object `build/tamgarun/all.o` sha256 `828929f7…1cad`, sections `.text 68834cc7b04b2c30 / .data a623637f0035da19 / .rodata b2bd65b8e91f55d5`.

Owner upload, read-only and unchanged: `/home/user/owner-uploads/2026-12-03/primitives` and `/home/user/owner-uploads/2026-12-03/assembler`.

## Layout

| path | content |
|---|---|
| `src/primitives.uagl` | Baseline copy with 3 X25519 bodies swapped in (see below). sha256 `204440fc79cdb5676cdd480237e709eac2baf9ad99a8c7cd4ddbc14a578bdbc2`, 5728 lines |
| `src/mlkem1024.uagl` | Unchanged copy (`d953b17449bbe0997e001ae226a581e5a8263a30cbb9ca5d9dfbdebe202b8a48`, byte-identical by `cmp`) |
| `src/extra/*.uagl` | New primitives from the upload, copied unchanged. **Not part of the staged object.** |
| `tools/make_stage.py` | Regenerates `src/` from the baseline and the upload, and prints the swap records (`swaps.json`) |
| `tools/fns.py`, `tools/symclash.py` | Function extraction and normalisation; top-level name clash check |
| `stage.sh` | Gates copied from `../../stack.sh` (`lint_depth`, `gate_s`, `asm`, `secbytes`, `xcheck`) and pointed at `src/` here; hosted harnesses cross-built and link-gated |
| `stage-run.log` | Full output of `./stage.sh all` |

## Swaps (owner-fix-newer, exported ABI unchanged)

Source of all three: `/home/user/owner-uploads/2026-12-03/primitives/primitives/x25519-a8/src/x25519.uagl` (sha256 `30d692c9741776ed11f0b87c8358ace42a6c635fce57986ee808247d93e8a864`, the input hash recorded in `x25519-a8/build/build.json`). Each owner body was copied unchanged except for one renaming, `fe_` → `x25519_fe_`, applied to the header and to the calls to `fe_reduce`/`fe_carry`. `make_stage.py` asserts that the renamed body, normalised, equals the owner body.

A body sha256 covers the lines from `△` through `╚═══ 1 ═══╝`, joined with `\n` and ending in a newline.

| TAMGARUN function | owner lines | owner body sha256 | baseline lines → staged lines | baseline body sha256 | staged body sha256 | change |
|---|---|---|---|---|---|---|
| `x25519_fe_reduce` | 121-168 | `113f61365e1c6e72294603d0c608a33d2f61a1ec8314132da33b784324356848` | 671-701 → 671-718 | `0531b7a7…2c48` | `0ad75c44c08560990fdc47572b081eb5cf2e509d41b1aa01fd5b2296954fc53c` | Two fixed fold rounds come before the old body (new local `round`). Each round: `c = l[15]>>15`; `l[15] &= 0x7fff`; `l[0] += 19*c`; a carry chain over limbs 0..14; `l[15] += c`. The old conditional subtraction of p follows, unchanged. |
| `x25519_fe_frombytes` | 372-384 | `fdbb41199ff30a572eb440a6eab41399fba45379e968d7ca4ff01e2256ce02fa` | 905-916 → 922-934 | `44d7319a…2043` | `3d1cd5082434a54809fb88c5803af86c8f2cca08094b7b6ca106c4d8e355196f` | Adds `x25519_fe_reduce ○ h` after the bit-255 mask. |
| `x25519_fe_tobytes` | 391-400 | `c3874efcc9cb14bf65c128bad0dd017c73e11dee6878821d3ebf9aaf85ece6a1` | 923-964 → 941-950 | `9cf1162f…71ed` | `4b8a9ae1d0ba46ca7ac9e55ebf7b88472168e125edb77e6a87408db1b4175649` | `carry; carry; <inline old reduce>` becomes `x25519_fe_carry; x25519_fe_reduce`. Locals `c`, `g`, `t` are removed. Byte packing is unchanged. |

The full records are in `swaps.json`.

My own normalised comparison of all 15 functions in the owner's `x25519.uagl` against TAMGARUN (`tools/fns.py`) found these three to be the only bodies that differ. Every other function is identical after the prefix rename and whitespace normalisation: `fe_zero/one/copy/cswap/add/sub/carry/mul/sqr/mul121665/invert` and `x25519`. In particular, `x25519_fe_mul121665` already ends with `x25519_fe_carry; x25519_fe_reduce` in the baseline (primitives.uagl:797-807). One of the comparison notes said the owner added this call; it is already there, so no swap was needed.

Effect on the object (staged against baseline):
- Exported and global symbol set: identical, 2043 `nm` entries each. The only differences are local loop labels inside the three functions.
- Sizes: `x25519_fe_reduce` 0x220 → 0x3c8, `x25519_fe_frombytes` 0x11c → 0x124, `x25519_fe_tobytes` 0x310 → 0x10c.
- `.data` and `.rodata` are unchanged; only `.text` differs.
- The emitted `x25519_fe_reduce` has 4 conditional branches. All are loop bounds against constants (`round<2`, `i<15`, `i<16`, `i<16`; `B.GE` after `CMP` with an immediate), so there is no data-dependent branch. Timing and side-channel behaviour were not measured; the owner's `x25519-a8/README.md` also says side-leak measurement was not done.

Provenance: `x25519-a8/README.md` describes the code as "Kullanıcının X25519 UAGL kaynağı, düzeltilmiş alan indirgemesi" ("the user's X25519 UAGL source, with corrected field reduction"), written in the third person. The fix was therefore apparently made by another assistant session working from the owner's source at his direction; the file does not name the author.

Shared code: TAMGARUN's Ed25519 (`ED25519_NACL`) calls `x25519_fe_mul/add/sub/tobytes/frombytes`, so the staged Ed25519 field arithmetic also changes. The Ed25519 suites must be re-run (listed below).

## Not swapped (listed, not done)

| item | source | reason |
|---|---|---|
| Removal of `x25519_debug_*` (11 functions) and `x25519_dump_state` | `x25519-a8/changes.patch` (removal hunks) | It removes exported symbols, which changes the exported ABI. Owner decision. No harness or runtime caller exists; docs/TAMGARUN_PRIMITIVES.md and docs/CONSTANT_TIME_AUDIT.md mention them. In the staged object they call the corrected reduce. |
| AES-256-GCM `aes256_gcm_encrypt`, `_encrypt_aad`, `_decrypt_aad`, `_decrypt` and new `gcm_length_block` | `aes256gcm-a8/src/aes256_gcm.uagl` (sha256 `91da20eb…34e2`) | ABI change: lengths go from U32 to U64 and a new return value -2 is added. The owner bodies also lack TAMGARUN's 5 secret wipes. The 8 helper functions are identical to the baseline. |
| Ed25519 ref10 (`ed25519_publickey/sign/verify`, `ed25519_inputs_valid`, `ed25519_point_canonical`, `ed25519_verify_digest`, …) | `ed25519-a8/src/ed25519_sha512.uagl` (`a68e5bc9…5192`) | A different implementation with the same exported names and a different verify return convention (1/0 against TAMGARUN's 0/-1). It would duplicate the 10 SHA-512 functions. Not a body-for-body swap. |
| ML-DSA-87 owner A8 file | `mldsa87-a8/src/mldsa87.uagl` (`df1d1e4e…f766`) | Per the comparison notes, TAMGARUN is equal or newer in all 88 functions (branch-free `decompose`/`make_hint`, wipes; `mldsa87_verify_mu` siglen is U64 in TAMGARUN against U32 in the owner file). Nothing to take. |
| Python assembler negative-immediate fix (`changes.patch` hunk 3) | `primitives/assembler/changes.patch` | A tool change, outside the staged sources. The staged sources do not reach it: python and C `.s` differ only in 26 `.quad` lines per side (52 diff lines), with 0 instruction lines and identical object bytes. |

**ML-DSA-87 s1/s2 range finding** (Wycheproof `sign_noseed` tcId 47/48): no owner upload contains a fix. `polyeta_unpack`/`unpack_sk` are identical in the baseline and the owner file. **The staged object is expected to still accept tcId 47/48 (rc=0).** Fixing it needs a TAMGARUN-authored change, which is outside this staging.

## Extra modules (src/extra; not in the staged object)

| file | source (unchanged copy) | sha256 | names | clash with TAMGARUN | build check |
|---|---|---|---|---|---|
| `10_chacha20.uagl`, `11_poly1305.uagl`, `12_chacha20_poly1305.uagl` | `chacha20poly1305-a8/src/{chacha20,poly1305,chacha20_poly1305}.uagl` | `17d9cf1c…be47`, `2ee2fd23…0cb`, `1f349c00…9368` | 19 top-level names | **0** | Concatenated after the staged TAMGARUN as candidate object `build/cand_chacha`: all gates pass for python and C; sections `.text 1aa26b15a522723e / .data a623637f0035da19 / .rodata 798ece1c6bbe4c72`, identical for both assemblers; all.o `08e73af6…1517` for both. One advisory depth-lint: `12_chacha20_poly1305.uagl:208`. |
| `20_mldsa65.uagl` | `mldsa65-a8/src/mldsa65.uagl` | `de36fce0…3a70` | 174 top-level names | **172**: only `mldsa65_sign_mu` and `mldsa65_verify_mu` are unique | Assembled alone: all gates pass; python and C identical (`bd2fefb042e55d1a / fdcdf1579e3d69cf / c5ab293b03e47204`; all.o `5ffe9f6e…853b`). It cannot be concatenated without renaming. |

ChaCha20-Poly1305 meets the stated condition (unique symbols, clean assembly). Even so, it was kept out of the staged object, so that the A8 run tests only the X25519 change against the measured baseline. Adding it to TAMGARUN is the owner's decision. File order is mandatory: chacha20 → poly1305 → chacha20_poly1305. Out of order, `Poly1305State` is silently given an 8-byte slot, according to the comparison notes. The numeric file prefixes enforce this order. `load32_le` and `store32_le` are generic exported names.

Provenance: the ChaCha/Poly A8 versions and `mldsa65.uagl` are the owner's UAGL adapted by another assistant session at his direction (`chacha20poly1305-a8` README/SOURCE-REVIEW; `mldsa65-a8/README.md` says it was derived from the owner's ML-DSA-87 UAGL).

## Gates and build hashes (`./stage.sh all`, log `stage-run.log`)

- depth-lint (advisory): 20 mismatched block closers. The baseline also has 20.
- python lane: `Output: build/build_all.s (40485 lines)`. No `// unresolved` markers, no phantom params, zinit gate ok, `nm -u` none.
- C lane (host gcc build of `tools/asm/uagl_assembler.c`): same four gates pass.
- xcheck: python `337a5005efddf150 a623637f0035da19 b2bd65b8e91f55d5` = C `337a5005efddf150 a623637f0035da19 b2bd65b8e91f55d5`.

| file | python lane sha256 | C lane sha256 |
|---|---|---|
| `build_all.uagl` (input) | `44b83067554327f86bfc05b01e345fd733500d5176d9ea3bc0912090a9eb12a6` | same file |
| `build_all.s` | `82dcbc501ca752b8d31811ff485bfc77d50fd7e5639afc893c52637ea45e0135` | `ca815711015342b324f9c137abb73d72b9a9c3492f19301fbf30f4d66a3f67e4` |
| `all.o` | `692522019a1592f8de3256e50b44f34ea6d5bafd8f76a8e8d1d12caa6c9c6bce` | `692522019a1592f8de3256e50b44f34ea6d5bafd8f76a8e8d1d12caa6c9c6bce` |

The `.s` text differs only in `.quad` spelling (signed against unsigned decimal), the same as the baseline. A clean rebuild (`rm -rf build; ./stage.sh all`) gave the same all.o hash.

Hosted harnesses, cross-built against `build/all.o` (static aarch64, not executed). Link gate `tools/link_gate.py --kind c`:
- `prim_test` `146b95aa6bc80e1ecba0e4bf241a568e379efd0cab58ebc738653ac314e084c2`: deny-list 0; 3027 text symbols = UAGL object + C runtime + 10 allow-listed helpers.
- `edv_test` `00603722e01f42b04069eb9786307dca0bebfd03932b6b913e0ca1355f3f8388`: deny-list 0; 3051 symbols + 2 helpers.
- `wp_harness` `55c7394fc1b4f45dde0e026fdd917a029d36a678946e3d5787f73aea2c3ba043`: deny-list 0; 3012 symbols + 4 helpers.

## Tests to run on the A8 (A53 = cpu0 and A73 = cpu6) to confirm the fixes

The paths below assume this directory is placed inside the stack tree on the device, as `staging/owner-2026-12-03`. Run from the stack root. Prefer rebuilding natively with `./staging/owner-2026-12-03/stage.sh all` and checking that `build/all.o` matches `692522019a15…6bce`. Pin each step with `python3 tools/fh_run.py <cpu> <timeout_s> - <cmd>` for cpu 0 and cpu 6. `ST=staging/owner-2026-12-03/build`.

1. **X25519 Wycheproof, full 518 vectors:** `python3 -I tests/wycheproof/run_wycheproof.py --harness $ST/wp_harness --only x25519 --kem-acc 0`. Expected: `RESULT wycheproof-x25519 … fail=0`. In particular, there must be no `FAIL` line for tcId **51, 139, 140, 354, 381, 390, 496, 497, 499**. On the baseline these 9 failed identically on A53 and A73 (02:20 UTC run).
2. **ML-DSA-87 sign_noseed tcId 47/48:** `python3 -I tests/wycheproof/run_wycheproof.py --harness $ST/wp_harness --only mldsa --kem-acc 0`. Expected outcome **unchanged**: tcId 47 ("s1 vector out of range") and 48 ("s2 vector out of range") still FAIL with rc=0, because no fix is staged. This confirms the finding is independent of the X25519 change; it does not confirm a fix.
3. **Full Wycheproof + CCTV suite:** `python3 -I tests/wycheproof/run_wycheproof.py --harness $ST/wp_harness --kem-acc 10000`. Expected: identical to the baseline run except the 9 X25519 tcIds, which now pass. `wycheproof-ed25519` must stay fail=0, because Ed25519 shares the changed field code.
4. **Full hosted suite** (the same three scripts that `stack.sh hosted` runs):
   - `python3 -I tests/test_ed_strict.py $ST/edv_test`
   - `python3 -I tests/test_mldsa.py $ST/prim_test <tw_dsa>` (`tw_dsa` is not built by `stage.sh`; use the same binary as the baseline run)
   - `HOSTED_N=1000 HOSTED_N_PQ=50 python3 -I tests/test_hosted_diff.py $ST/prim_test` (A73: `HOSTED_N_KEM=1000`, as in full_harness)

   Expected: 0 failures, as on the baseline (A53 32115 / A73 46650 checks). Must include `x25519_random`, `x25519_rfc7748`, `ed25519_random` and `ed25519_rfc8032`.
5. **Explicit regressions not yet in the suites**, worth adding to `test_hosted_diff.py`: random inputs did not reach the failing state, according to the comparison notes.
   - u = 9 against u = p+9 with the same scalar. On the original code the owner's `x25519-a8/build/original-findings.json` records base9 `8520f009…` against alias_p9 `bc643091…`. After the fix both must give the same output.
   - u = p-1.
   - Wycheproof tc51 as a standalone case.
6. **Timing (informative):** re-measure X25519 on A53 and A73, because the fold adds work to every reduce. The owner reports 74.4–74.9 ms on the A8 for his build (`x25519-a8/README.md`).
7. **EEC-CT:** re-run the `tamgarun_x25519_dh` target, and the Ed25519 targets, on silicon. The changed `.text` is not covered by earlier capsules.

## Reproduce on the host

```
cd /home/user/stack/staging/owner-2026-12-03
python3 -I tools/make_stage.py > swaps.json   # regenerates src/ from baseline + upload (read-only)
./stage.sh all                                 # asm + xcheck + harness build + link gate + extras + hashes
```
