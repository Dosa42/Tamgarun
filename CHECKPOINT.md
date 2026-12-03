# Checkpoint 2026-12-02 (evening)

TAMGARUN source tree as of 2026-12-02 ~20:20 UTC.

- TAMGARUN is UAGL-only by owner decision (19:37 UTC): `src/primitives.uagl` (owner) + `src/mlkem1024.uagl` (UAGL ML-KEM-1024 port).
- Not included: `not-owner/` (X448/Ed448, kdf512, composite, wire-v1 envelope, C shim: written in this project, removed from TAMGARUN), `ext/` (third-party sources), build outputs.
- In-progress state: an interrupted rebuild had already touched `runtime/build_fs.sh` and `ct-targets/`; the panel, KAT bundle and build scripts still reference the removed modules and must be reworked before they build again.
- Silicon evidence (Samsung Galaxy A8, Exynos 7885): `evidence/silicon/2026-12-02/` and `tools/evidence/evidence.json` (20 claims, 6 silicon).

# Checkpoint 2026-12-03 (~03:00 UTC)

- Tree is UAGL-only (`src/primitives.uagl` owner, sha256 18cade91; `src/mlkem1024.uagl` UAGL ML-KEM-1024 port, d953b174) and builds: the device built `build_all.o` 828929f7 from the bundle, byte-identical to the host object (sections .text 68834cc7 / .data a623637f / .rodata b2bd65b8), and the panel ELF 480ea180 is identical on host and device.
- Full functional harness ran on silicon: Samsung Galaxy A8 SM-A530F, Exynos 7885, run `/root/harness/20261203T005143Z` (00:51-02:48 UTC, 116 min wall), xcheck rerun `20261203T024829Z`. Logs, receipts and `SHA256SUMS`: `evidence/silicon/2026-12-03/harness-005143Z/` (stack tree).
- Evidence graph (`tools/evidence/evidence.json`): 6 new dated silicon claims (`*-2026-12-03`), 26 claims total, 12 silicon; `check` OK, 0 orphans. The two 1170-line KAT claims of 2026-12-02 are kept as historical with a dated note (KAT file changed).

| step | core | N / checks | result | wall |
|---|---|---|---|---|
| bundle manifest | unpinned | 341 files | 341 / 0 | 5 s |
| hosted differential suite (71 tests) | cpu0 Cortex-A53 | N=1000, N_PQ=50, N_KEM=50 | 32115 pass / 0 fail | 2395 s |
| hosted differential suite (71 tests) | cpu6 Cortex-A73 | N=1000, N_PQ=50, N_KEM=1000 | 46650 pass / 0 fail | 1710 s |
| oracle lane: golden + ACVP ML-KEM-1024 | cpu0 A53 / cpu6 A73 | 4228 checks | 4228 / 0 on both | 559 s / 239 s |
| oracle lane: ACVP ML-DSA-87 | cpu0 A53 / cpu6 A73 | 452 | 452 / 0 on both | (same step) |
| panel --selftest, official-vector KAT bundle | cpu0 Cortex-A53 | 4887 lines | 4887 / 0 | 171.7 s |
| panel --selftest, official-vector KAT bundle | cpu6 Cortex-A73 | 4887 lines | 4887 / 0 | 103.9 s |
| assembler xcheck python == C (after /dev/stdout fix) | unpinned | 3 sections | identical, non-empty | 4 s |
| fs object identity device == host | unpinned | 3 | 3 / 0 | 7 s |
| K-check (owner, advisory) | unpinned | 1260 | PASS 1259 / FAIL 0 / N/A 1 | 14 s |
| asm hazards (INFO) | unpinned | 8 drivers | 8/8 ran; driver h FAILS=14 (14 MISMATCH lines, expected-vs-got, from the open hazards #74-#84) | 14 s |
| Wycheproof + C2SP CCTV | cpu0 A53 / cpu6 A73 | 44848 requests | 11 failures, identical on both cores (below) | 1040 s / 639 s |
| evidence graph (bundle copy) | unpinned | - | FAIL (28 problems): stale hashes / missing files in the bundled graph, not a crypto result | 17 s |

Findings (`docs/FINDINGS_2026-12-03.md`):
- F1 X25519: 509 / 518 Wycheproof vectors; tcId 51, 139, 140, 354, 381, 390, 496, 497, 499 give a wrong output on both core types; field diagnostic (seed 1, 20000 cases, cpu3 A53 and cpu7 A73 identical): ADDSQ 228/4122 and MUL 8/3931 wrong, M121/RT/SUB 0 wrong; every listed wrong case has an operand within 31 of 2^255, consistent with an incomplete final reduction near p. Status: owner fix available in the owner's A8-native x25519 (upload 2026-12-03), staging in progress.
- F2 ML-DSA-87: sign accepts a private key with s1/s2 out of range (Wycheproof sign_noseed tcId 47/48, rc=0); 395 pass / 2 fail / 9 skipped (fixed-size ABI). Status: open.
- F3 harness: the first xcheck compared sha256("") on both sides (`objcopy … /dev/stdout` wrote a regular file on the device); fixed in `stack.sh` / `tools/full_harness.sh`, rerun python == C.

EEC-CT: timing sweep running on the device (started 02:48:54 UTC, witness mc3 b901b6e3, cpu0 Cortex-A53 + cpu6 Cortex-A73, groups A+B, budget 270 min). Results pending; no timing statement is made from this checkpoint.
