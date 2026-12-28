# Tamgarun

Tamgarun is a cryptographic library for AArch64, written in UAGL, a language with its own assembler. It implements ML-KEM, ML-DSA, SHA-3, SHAKE, SHA-2, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305.

All ML-KEM, ML-DSA, SHA-3, SHAKE and SHA-512 functions are proved in EasyCrypt to compute what FIPS 203, FIPS 204, FIPS 202 and FIPS 180-4 specify. The assembly of each proved function is compared with the program in the proof, and the object file is reproducible from the source.

## Algorithms

| Standard | Algorithms | Functions | Proved |
|---|---|---|---|
| FIPS 203 | ML-KEM-512, ML-KEM-768, ML-KEM-1024 | 69 | key generation, encapsulation, decapsulation with implicit rejection, both key checks |
| FIPS 204 | ML-DSA-65, ML-DSA-87 | 154 | key generation, signing and verification with external μ; for ML-DSA-87 also with message and context, and HashML-DSA |
| FIPS 202 | SHA3-256, SHA3-512, SHAKE128, SHAKE256 | 22 | one-shot and incremental |
| FIPS 180-4 | SHA-512 | 10 | one-shot and incremental |

The other 106 functions of the source are SHA-256, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305. They are tested with the vectors of NIST, the RFCs, Wycheproof and CCTV: 4,083 of 4,083 pass. Ed25519 verification is strict: it rejects S ≥ L, non-canonical public keys, and x = 0 with the sign bit set.

## Verification

| Step | Checked by | Result |
|---|---|---|
| FIPS 180-4, 202, 203, 204 to UAGL source | EasyCrypt: 2,441 lemmas and theorems, no `admit`, no axiom of its own | 255 of 255 functions |
| UAGL source to AArch64 assembly | `proof/tools/uagl2ec.py`: symbolic execution of the assembly, compared with the proved program | 255 of 255 functions |
| Assembly to object file | `rebuild.sh`: UAGL assemblers in Rust, Python and C, then GNU `as` | identical, SHA-256 `eb9bde0f6bec…` |
| Machine code on hardware | test runs on a Galaxy S23 Ultra and a Galaxy A8 | 361 of 361 functions |

The theorems hold for all inputs that satisfy the stated preconditions. They cover the return value for rejected inputs, array bounds, and that no memory is written outside the output, the stack range and the global objects of the function. The theorems, their preconditions and the trusted base are listed in [`proof/README.md`](proof/README.md).

Hardware runs: Galaxy S23 Ultra, 28 December 2026, 871,088,126 calls, no wrong result; Galaxy A8, 27 December 2026, 2,683 tests on each of Cortex-A53 and Cortex-A73, all passed. The object file and the results of each run are in [`proof/EVIDENCE.md`](proof/EVIDENCE.md#objects).

### Constant time

`proof/tools/uaglct.py` tracks secret data through the assembly from 52 entry points of ML-KEM, ML-DSA, SHAKE256 and SHA-512. No branch, memory address, division or shift amount depends on a secret. The values of ML-DSA that are treated as public are listed in [`proof/STATUS.md`](proof/STATUS.md) with the reason for each. The tool detects all 36 leaks planted to test it.

### Mutation testing

1,054 single changes to the source or the assembly, such as a wrong shift, a wrong constant or a missing reduction, are all rejected by the proofs or the tools. [`proof/EVIDENCE.md`](proof/EVIDENCE.md) lists them with the statement or the tool that rejects each one.

### Example

`mlkem_verify` compares the two ciphertexts in ML-KEM decapsulation:

```
△ mlkem_verify ○ a ─ @U8 ─ b ─ @U8 ─ n ─ U64 ─ U64 ═╗
║  · i ─ U64 ─ 0 ◇
║  · h ─ U64 ─ 0 ◇
║  · x ─ U64 ─ 0 ◇
║  · y ─ U64 ─ 0 ◇
║  · r ─ U64 ─ 0 ◇
║  ⁿ i < n ═╗
║  ║  x ─ a[i] ◇
║  ║  y ─ b[i] ◇
║  ║  h ─ h | (x ^ y) ◇
║  ║  i ─ i + 1 ◇
║  ╚═══ 2 ═══╝
║  r ─ (0 - h) >> 63 ◇
║  → r ◇
╚═══ 1 ═══╝
```

The theorem about it, in EasyCrypt:

```
phoare verify_ph (a b n : int) (m : global_mem_t) :
  [ UMlkemKem.f_mlkem_verify :
    to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe
    ==> res = (if mbytes m a n = mbytes m b n then W64.zero else W64.one) /\ Glob.mem = m /\
    UGhost.safe ] = 1%r.
```

The function returns 0 if and only if the two byte strings are equal. It terminates, reads only inside the two buffers and leaves memory unchanged.

## Building

```sh
git clone https://github.com/Dosa42/Tamgarun
cd Tamgarun
sh rebuild.sh
```

`rebuild.sh` assembles the source with each of the three assemblers, compares the object files and writes `build/libtamgarun.a`. It needs `cargo`, `python3`, `cc` and binutils for AArch64, and takes less than a minute.

## Usage

```c
#include "tamgarun.h"

uint8_t ek[1184], dk[2400], ct[1088], k1[32], k2[32];

mlkem768_keypair_derand(ek, dk, d_z);    /* d_z: 64 random bytes */
mlkem768_enc_derand(ct, k1, ek, m);      /* m: 32 random bytes; returns -1 if ek is not a valid key */
mlkem768_dec(k2, ct, dk);                /* k1 and k2 are equal */
```

The caller supplies the random bytes. [`examples/mlkem768.c`](examples/mlkem768.c) is a complete program:

```sh
aarch64-linux-gnu-gcc -O2 -Iinclude -static -o build/mlkem768 examples/mlkem768.c build/libtamgarun.a
```

## Checking the proofs

```sh
sh proof/check.sh
```

This extracts the programs from `src/primitives.uagl`, compares them with `asm/primitives.s`, runs the constant-time check and compiles the 206 EasyCrypt files. The full run takes about two hours on two cores. The comparison and the constant-time check need only `python3` and take two to three minutes. The versions of EasyCrypt and the provers are in [`proof/README.md`](proof/README.md#check).

`SHA256SUMS` holds the hash of every file and is signed with Ed25519 and ML-DSA-87:

```sh
python3 tools/verify_seal.py SHA256SUMS samet-dogan.acik && sha256sum -c SHA256SUMS
```

## Repository structure

| Path | Content |
|---|---|
| `src/primitives.uagl` | UAGL source of the library |
| `asm/primitives.s` | assembly generated from it |
| `include/tamgarun.h` | C interface |
| `assembler/` | UAGL assembler in Rust, Python and C |
| `proof/` | specifications, extracted programs, proofs, tools, logs |
| `examples/` | example programs |
| `tools/verify_seal.py` | signature check for `SHA256SUMS` |

## Security

See [`SECURITY.md`](SECURITY.md) for how to report a vulnerability.

## License

PolyForm Noncommercial License 1.0.0. Commercial use requires a commercial license. [`LICENSING.md`](LICENSING.md) lists the license of each path, including the third-party files in `proof/vendor/` and `proof/mldsa/vendor/`.

Copyright 2026 Samet Doğan. Authorship: [`proof/README.md`](proof/README.md#authorship).
