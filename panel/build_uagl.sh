#!/usr/bin/env bash
# Build the TAMGARUN panel (one binary, UAGL-only): src/primitives.uagl + src/mlkem1024.uagl, nothing else.
#   1. runtime/build_fs.sh -> build/tamgarun/fs/build_all.o (gates: unresolved, #85, #86; imports nothing)
#   2. cargo build --release --target aarch64-unknown-linux-musl -> target/aarch64-unknown-linux-musl/release/tamgarun-panel
#   3. link gates: tools/link_gate.py (deny-list + positive gate) on the ELF; no crypto crate in the Rust dependency graph
set -euo pipefail
P=$(cd "$(dirname "$0")" && pwd); ROOT=$P/..
"$ROOT/runtime/build_fs.sh" >/dev/null
O=$ROOT/build/tamgarun/fs/build_all.o
[ -z "$(aarch64-linux-gnu-nm -u "$O")" ] || { echo "FATAL: $O has undefined symbols" >&2; exit 1; }
(cd "$P" && cargo build --release --target aarch64-unknown-linux-musl)
E=$P/target/aarch64-unknown-linux-musl/release/tamgarun-panel
# link gates (tools/link_gate.py): the full deny-list (same pattern as every other gate) and the positive gate (every
# text symbol is in the UAGL object, the Rust musl sysroot, or an allow-listed crate / owner-crate item)
python3 -I "$ROOT/tools/link_gate.py" --kind rust --obj "$O" "$E" >&2 || { echo "FATAL: link gate: tamgarun-panel" >&2; exit 1; }
DEPS=$(cd "$P" && cargo tree --target aarch64-unknown-linux-musl -e normal --prefix none | awk '{print $1}' | sort -u | tr '\n' ' ')
for c in $DEPS; do case "$c" in *sha*|*aes*|*gcm*|*hmac*|*hkdf*|*curve25519*|*ed25519*|*x25519*|*dalek*|*ring*|*rustls*|*openssl*|*kyber*|*ml-kem*|*ml_kem*|*dilithium*|*ml-dsa*|*pqc*|*oqs*|*digest*|*crypto*|*cipher*|*keccak*|*blake*|*chacha*|*poly1305*|*rand*|*getrandom*)
  echo "FATAL: crypto crate '$c' in the panel dependency graph" >&2; exit 1;; esac; done
echo "rust deps: $DEPS"
sha256sum "$O" "$E"
