# Checkpoint 2026-12-02 (evening)

TAMGARUN source tree as of 2026-12-02 ~20:20 UTC.

- TAMGARUN is UAGL-only by owner decision (19:37 UTC): `src/primitives.uagl` (owner) + `src/mlkem1024.uagl` (UAGL ML-KEM-1024 port).
- Not included: `not-owner/` (X448/Ed448, kdf512, composite, wire-v1 envelope, C shim: written in this project, removed from TAMGARUN), `ext/` (third-party sources), build outputs.
- In-progress state: an interrupted rebuild had already touched `runtime/build_fs.sh` and `ct-targets/`; the panel, KAT bundle and build scripts still reference the removed modules and must be reworked before they build again.
- Silicon evidence (Samsung Galaxy A8, Exynos 7885): `evidence/silicon/2026-12-02/` and `tools/evidence/evidence.json` (20 claims, 6 silicon).
