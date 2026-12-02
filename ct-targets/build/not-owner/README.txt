EEC-CT target ELFs built before 2026-12-02 19:37 UTC, moved here unchanged (not deleted). They were linked against the
former build/fs/build_all.o (primitives.uagl + not-owner kdf512/curve448/composite/seal_v1) and the mlkem-native slot
shim, so none of them is a TAMGARUN-only binary. SHA256SUMS lists their original hashes (paths relative to ct-targets/).
