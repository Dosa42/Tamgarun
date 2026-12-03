#!/usr/bin/env bash
# Build the TAMGARUN EEC-CT target ELFs from the same UAGL object the panel links: build/tamgarun/fs/build_all.o
# = src/primitives.uagl + src/mlkem1024.uagl (nothing else). Targets of code outside TAMGARUN (X448, Ed448, HMAC-SHA512,
# composite decaps, tmgr_ct_diff) are not built; their earlier ELFs are kept unchanged in
# ../build/not-owner/ct-targets/ (moved there 2026-12-03 from ct-targets/build/not-owner/; nothing here reads them).
# 2026-12-03: + MLDSA_SIGN_SK, MLKEM_DEC_DK, MLKEM_CHECK_SK (key varies), AESGCM0(_TAGCMP) (non-AAD entry points), X25519_DH
# (non-base u), MLKEM512/768 KEYGEN/ENC/DEC (the 512/768 entry points of src/mlkem1024.uagl). Existing ELFs unchanged.
set -euo pipefail
cd "$(dirname "$0")"; R=..; CROSS=${CROSS:-aarch64-linux-gnu-}; O=build; mkdir -p $O
U=$R/build/tamgarun/fs/build_all.o
[ -f $U ] || $R/runtime/build_fs.sh
[ -z "$("${CROSS}nm" -u $U)" ] || { echo "FATAL: $U has undefined symbols" >&2; exit 1; }
CF=(-O2 -ffreestanding -fno-builtin -fno-stack-protector -fno-asynchronous-unwind-tables -fPIE -nostdlib)
LD=(-pie --no-dynamic-linker -z text -z separate-code -z noexecstack -e 0)
"${CROSS}gcc" "${CF[@]}" -c rt.c -o $O/rt.o
for t in X25519 ED25519_SIGN AESGCM HMAC256 MLKEM_DEC MLDSA_NTT MLDSA_P2R MLDSA_DECOMP MLDSA_HINT MLDSA_NTT_R MLDSA_NTT_S MLDSA_P2R_R MLDSA_DECOMP_R MLDSA_HINT_R MLDSA_NTT_AA \
         AESGCM_DEC AESGCM_TAGCMP HKDF_EXTRACT HKDF_EXPAND SHA256 SHA512 SHAKE256 MLDSA_KEYGEN MLDSA_SIGN MLDSA_CHKNORM MLDSA_UNIFORM_ETA MLKEM_KEYGEN MLKEM_ENC \
         MLDSA_SIGN_SK MLKEM_DEC_DK MLKEM_CHECK_SK AESGCM0 AESGCM0_TAGCMP X25519_DH \
         MLKEM512_KEYGEN MLKEM512_ENC MLKEM512_DEC MLKEM768_KEYGEN MLKEM768_ENC MLKEM768_DEC; do
  n=tamgarun_$(echo $t | tr A-Z a-z)
  "${CROSS}gcc" "${CF[@]}" -DTGT_$t -c targets.c -o $O/$n.o
  "${CROSS}ld" "${LD[@]}" -o $O/$n.elf $O/$n.o $U $O/rt.o
done
# link gates (tools/link_gate.py): full deny-list + positive gate (text symbols = UAGL object + allow-listed target helpers)
NM=${CROSS}nm python3 -I $R/tools/link_gate.py --kind free --obj $U $O/*.elf > $O/link_gate.txt || { cat $O/link_gate.txt >&2; echo "FATAL: link gate" >&2; exit 1; }
echo "link gate: $(grep -c '^link_gate ok' $O/link_gate.txt) ELFs clean (deny-list + positive gate)" >&2
sha256sum $O/*.elf | tee $O/SHA256SUMS
