#!/usr/bin/env bash
# Build the TAMGARUN EEC-CT target ELFs from the same UAGL object the panel links: build/tamgarun/fs/build_all.o
# = src/primitives.uagl + src/mlkem1024.uagl (nothing else). Targets of code outside TAMGARUN (X448, Ed448, HMAC-SHA512,
# composite decaps, tmgr_ct_diff) are not built; their earlier ELFs are kept unchanged in build/not-owner/.
set -euo pipefail
cd "$(dirname "$0")"; R=..; CROSS=${CROSS:-aarch64-linux-gnu-}; O=build; mkdir -p $O
U=$R/build/tamgarun/fs/build_all.o
[ -f $U ] || $R/runtime/build_fs.sh
[ -z "$("${CROSS}nm" -u $U)" ] || { echo "FATAL: $U has undefined symbols" >&2; exit 1; }
CF=(-O2 -ffreestanding -fno-builtin -fno-stack-protector -fno-asynchronous-unwind-tables -fPIE -nostdlib)
LD=(-pie --no-dynamic-linker -z text -z separate-code -z noexecstack -e 0)
"${CROSS}gcc" "${CF[@]}" -c rt.c -o $O/rt.o
for t in X25519 ED25519_SIGN AESGCM HMAC256 MLKEM_DEC MLDSA_NTT MLDSA_P2R MLDSA_DECOMP MLDSA_HINT MLDSA_NTT_R MLDSA_NTT_S MLDSA_P2R_R MLDSA_DECOMP_R MLDSA_HINT_R MLDSA_NTT_AA; do
  n=tamgarun_$(echo $t | tr A-Z a-z)
  "${CROSS}gcc" "${CF[@]}" -DTGT_$t -c targets.c -o $O/$n.o
  "${CROSS}ld" "${LD[@]}" -o $O/$n.elf $O/$n.o $U $O/rt.o
  if "${CROSS}nm" $O/$n.elf | grep -qE ' (mlkref|mlk_|PQCP_|OQS_)'; then echo "FATAL: non-UAGL ML-KEM symbols in $n.elf" >&2; exit 1; fi
done
sha256sum $O/*.elf | tee $O/SHA256SUMS
