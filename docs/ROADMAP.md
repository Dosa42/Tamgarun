# TAMGARUN — Roadmap

> **EXECUTION-ENVIRONMENT POLICY (2026-12-02).** Evidence is produced only by execution on bare-metal ARM silicon
> (reference device: Exynos 7885, Cortex-A53 + Cortex-A73, owner's own OS). Emulated or virtualized execution is
> rejected and is not part of this project's evidence or audit. Results marked **DEV** below were produced on a
> non-silicon development host as pre-checks. **B10 closed 2026-12-02:** the full `./stack.sh hosted` differential suite
> ran natively on the reference silicon (16:55-17:09 UTC, EXIT 0; device-built objects byte-identical to the host build;
> `evidence/silicon/2026-12-02/hosted-silicon.log`). The oracle lane (x86-64 reference implementations) stays a DEV lane.
> Constant-time and side-channel status comes only from EEC-CT (separate project) on silicon.

**TAMGARUN** *(name approved by the owner, 2026-12-01)*: a single-source, assembler-diverse,
hybrid post-quantum sealing stack for AArch64.

*Etymology.* Old Turkic **tamga** is the seal or stamp of authority that marks ownership and
authenticity. **Rune** refers to the Orkhon (Göktürk) runic script. UAGL source already carries
Old Turkic glyphs (𐰉 𐰋 𐰊). The name describes the system: a seal, written in runes, that
compiles to one static binary.

*Uniqueness evidence (2026-12-01).* Exact-phrase web searches (standard and extended) for "Tamgarun",
"Tamgarun github" and "Tamgarun cryptography OR software" returned no exact match. The only results
were near-spellings: Tamgar (a fictional character and a 1990 novel), TamGar (a Diablo 4 runeword) and Tamag (Turkic mythology).
A search finding nothing is evidence, not proof. Before you publish, check trademark registers
(EUIPO, USPTO, TÜRKPATENT) and the package registries (crates.io, PyPI, npm).
*Alternate:* **KATASPHRAGIS**, from Greek κατασφραγίζω, "to seal up" (Rev. 5:1, the scroll sealed with seven
seals). No exact match either.
*Rejected:* OBSIGNA, already an Ed25519 signing toolkit on PyPI and GitHub.

---

## 1. The stack: every layer, and what checks it

```
 L5  Product        stackcli (seal/open/keygen) · library mode (.a + header) · bare-metal image
 L4  Link profiles  P0 hosted-test │ P1 freestanding static ELF │ P2 static-pie │ P3 bare-metal │ P4 library
 L3  Objects        aarch64-linux-gnu-as → .o   (gate: zero `// unresolved`, exact undefined-symbol set)
 L2  Assemblers     Python (reference) ═ C ═ Rust → identical .text/.data/.rodata   (OCaml quarantined)
 L1  Source         primitives.uagl · mlkem1024.uagl (in port) · seal_v1.uagl
 L0  Oracles        cryptography · kyber-py · dilithium-py · mlkem-native · libjade (x86-64 lane) · NIST ACVP · RFC vectors
```

The rule is that no layer is trusted on its own output. L2 is checked by assembler agreement,
L1 by differential tests against L0, and L3 by gates. Documentation (including this file) is not evidence.
Each status line below says how it was observed.

## 2. Status (DEV = observed on the development host, not silicon; silicon re-execution pending)

| Component | Status | Evidence |
|---|---|---|
| SHA-256, HMAC, HKDF, X25519, AES-256-GCM, SHAKE256 | DEV: correct. **GCM fixed:** the length block dropped the high 32 bits (wrong tags from 512 MiB); key schedule, H and keystream are now wiped at every return | RFC/hashlib vectors (DEV) |
| ML-DSA-87 | **Fixed:** a buffer overflow (M copied into a 1024-byte global; M > 958 B corrupted memory, now streamed); secret globals (K, s1, s2, t0, y, ρ″) left in memory after signing (now wiped: 0 nonzero bytes, measured); `siglen` ignored (now enforced); secret-dependent branches in `decompose`/`make_hint` (now branch-free). **Open:** global state, so not reentrant; two concurrent signers hang | byte-identical to dilithium-py for M = 0…65536 B |
| Ed25519 | **Fixed** two issues. (1) Verify accepted forged signatures over non-canonical public keys (y ≥ p, or x = 0 with sign bit 1): 12 forgeries were accepted before the fix, 0 after. (2) `sign` trusted a caller-supplied public key, and signing twice under mismatched pks recovered the secret scalar (forgery demonstrated). Sign now requires pk == pk(sk) | `tests/test_ed_strict.py`: 522 cases vs a strict RFC 8032 model, 0 mismatches |
| SEAL v1 (hybrid seal/open) | DEV: keygen + wire byte-identical to an independent Python model; cross-open both ways; 10 tamper regions, truncation, wrong keys, re-signing, low-order points and hedged-coin reuse all pass. The adversarial review could not break the construction | `tests/test_seal.py` |
| ML-KEM-1024 | In port (other session): FIPS 202 tested; poly/NTT/indcpa **assemble only, untested**. Until it lands, aarch64 uses mlkem-native as a stand-in. **libjade** (formally verified Jasmin, amd64 AVX2 only) runs on the x86-64 reference lane; it is byte-identical to kyber-py on 50 seeds, and the golden vectors generated from it are what the port must match | `oracle/` |
| SEAL ↔ ML-KEM checks | **Fixed:** `seal_v1`/`open_v1` ignored ML-KEM return codes. They now refuse keys that fail the FIPS 203 §7.2 modulus check and the §7.3 hash check (tested) | `tests/test_seal.py` |
| Assemblers | Python ≡ Rust (text-identical) ≡ C (machine-code-identical; C prints high-bit `.quad` signed). OCaml port: 2 crash bugs + codegen divergence | `./stack.sh xcheck` |
| Freestanding static ELF (P1) and static-pie (P2) | DEV: no libc, `nm -u` empty, no dynamic section (P1); P2 has zero relocations and runs at a randomized base; reproducible (rebuild → identical sha256); CLI interop with the Python model both ways | `runtime/test_cli_fs.py` |

## 3. Wire format v1 (frozen once the ML-KEM port passes)

```
0     magic "TMGR"  (KDF labels "TAMGARUN/1 …")
4     version = 1        5  suite = 1 (X25519+ML-KEM-1024 / AES-256-GCM / Ed25519+ML-DSA-87)
6     flags[2] = 0       (reserved: obfuscation layer, multi-recipient, streaming)
8     X25519 ephemeral public key [32]
40    ML-KEM-1024 ciphertext [1568]
1608  nonce [12]
1620  AES-256-GCM ciphertext [L] ‖ tag [16]               AAD = bytes [0,1620)
S     Ed25519 signature [64]  ‖  ML-DSA-87 signature [4627]  both over bytes [0,S), S = 1636+L
total = L + 6327 bytes, L ≤ 2^28 − 1
```
**Coins.** Caller randomness is hedged first: `hc = SHAKE256(label ‖ coins ‖ SHA-256(pt) ‖ rcpt_pub ‖ sender_pub, 108)`.
**Key.** `HKDF-SHA256(salt = SHA-256(label ‖ header ‖ recipient X25519 pk ‖ recipient ML-KEM pk ‖ sender pubkeys),
ikm = ss_MLKEM ‖ ss_X25519)`. The key stays secret if either KEM holds. Binding the sender's keys into the KDF
means a stripped and re-signed packet fails AEAD (this is tested).
**Open order.** Header → both signatures → X25519 (reject all-zero) → ML-KEM decaps (implicit reject) → AEAD.
No secret-key operation happens before both signatures verify.

## 4. Link profiles (the "adaptive" part)

The assembler has **no** build modes: `#PRAGMA BIOS64/FREESTANDING` are emitted as comments only
(`aarch64_assembler.py:1530`). So all adaptivity lives in the pipeline and the runtime shim, never in the
crypto source. That keeps one auditable source for every target.

| Profile | Libc | Entry | Entropy | Runs on | Status |
|---|---|---|---|---|---|
| P0 hosted-test | glibc static | `main` | n/a (coins from test) | aarch64 Linux on silicon | built; silicon run pending |
| P1 freestanding | none | `_start` (runtime/rt_aarch64.S) | `getrandom(2)` (Linux ≥ 3.17), loop, fail closed | any aarch64 Linux kernel ≥ 3.17 | §6 |
| P2 static-pie | none | `_start` + self-relocation | same | same, with ASLR | §6 |
| P3 bare-metal | none | EL1/EL2 boot stub (K05 rules), linker script | `RNDR` (FEAT_RNG) if present, else caller-supplied coins | Exynos 7885 (owner's OS) | planned |
| P4 library | caller's | exported C ABI (`include/*.h`) | caller supplies coins | anything that links AArch64 ELF objects | planned |

**Runtime adaptation (P1–P3).** Read `AT_HWCAP` / `AT_HWCAP2` from the auxv at `_start`, or `ID_AA64ISAR0_EL1`
on bare metal. The baseline build is plain ARMv8.0-A scalar code, so it runs on every AArch64 core.
Feature bits (AES, PMULL, SHA2, SHA3, RNG) select optional accelerated backends later, and only after each
backend is proven byte-identical to the scalar one. Missing entropy is a hard failure, never a fallback to weak randomness.

## 5. Pipeline: `./stack.sh`

```
./stack.sh doctor    # host arch → mode: silicon (aarch64, evidence) or build-only; tool + oracle check
./stack.sh asm       # cat sources → Python assembler → gate `// unresolved` → as → exact undefined-symbol set
./stack.sh xcheck    # same source through C (+ Rust via UAGL_RS=…) → section bytes must match
./stack.sh hosted    # P0 harnesses; ML-DSA vs dilithium-py; SEAL vs independent model + negative suite
./stack.sh fs        # P1 freestanding static ELF (runtime/build_fs.sh)
./stack.sh all
```
Knobs: `MLKEM=shim|uagl` (auto-switches when `src/mlkem1024.uagl` exists), `UAGL_RS`, `KCHECK` (advisory:
the K01–K06 checker passes code with proven arithmetic bugs, so it is not a correctness gate), `RUNNER`, `ROUNDS`.

## 6. Results of the parallel build round

**Freestanding CLI** (`runtime/`): `_start` and raw syscalls are in `rt_aarch64.S`, because UAGL has no SVC (Ω emits SMC).
The CLI main itself is UAGL (`runtime/cli.uagl`). Commands: `keygen-sender`, `keygen-recipient`, `seal`, `open`. It uses
`getrandom` in a loop and fails closed, caps plaintext at 16 MiB, writes private keys with mode 0600, wipes secrets before exit,
and `open` writes nothing on failure.
Size: text 129 KB, data 283 KB (zero-initialized globals stored as `.zero` in `.data`, an assembler trait), bss 32 MiB of I/O arenas.

**Adversarial review: findings and disposition**

| # | Sev | Finding | Status |
|---|---|---|---|
| 1 | High | ML-DSA global state: not reentrant, concurrent signing hangs | **open**: refactor to a caller context (phase 4); single-threaded until then |
| 2 | High | ML-DSA secrets persist in globals | fixed, measured 0 residue |
| 3 | High | U32 length params not zero-extended from C (4 GiB over-read reproduced) | SEAL API uses U64, so SEAL is not affected. Primitives stay internal until phase 8 (assembler UXTW) or U64 wrappers |
| 4 | Med | `ed25519_sign` trusts the caller's pk, so the key can be recovered | fixed |
| 5 | Med | AEAD key left in dead stack after GCM | GCM wiped; x25519/ed25519/hmac locals still to audit (phase 4) |
| 6 | Med | GCM 32-bit length block | fixed (plus SEAL cap 2^28) |
| 7 | Med | `crypto_verify` ignores siglen | fixed |
| 8 | Med | caller coin reuse would repeat AEAD key/nonce | fixed: hedged coins |
| 9 | Low | secret branches in decompose/make_hint | fixed |
| 10 | Low | Ed25519 non-canonical A | fixed |
| 11 | Low | partial `out` on failure, pt/out aliasing | `out` wiped on failure; non-overlap documented |
| 12 | Info | no ML-DSA ctx / Ed25519ctx domain separation | magic+version prefix only; decide before freeze |
| 13 | Info | no replay protection; signatures are non-repudiable | documented design property |
| 14 | Info | wrong block-closer depths (assembler ignores N) | `stack.sh` lints them (20 found, advisory) |

**New assembler hazards found this round:** U64 `<` `>` compile to *signed* compares (bounds now use shifts); string-literal locals with padding above offset 255 are rejected by gas (loud).

## 6b. Round 3: reference lane, NIST ACVP, constant-time audit, standards (2026-12-01)

**Reference lane** (`./stack.sh oracle`, x86-64; libjade cannot run on AArch64)
- NIST ACVP-Server commit `c719d09b` (RELEASE/v1.1.0.44), stored under `tests/vectors/acvp/` with sha256 records.
- ML-KEM-1024: libjade, mlkem-native and kyber-py each pass **207/207** ACVP tests (keyGen, encap, decap, both key-check groups, tr1 variants).
- Golden corpus `tests/vectors/mlkem1024_golden.jsonl`: 1000 seeded cases plus 52 edge cases.
  - Every value was produced by all three implementations and asserted equal; the file is reproducible (identical sha256 on regeneration).
  - The validator checks any implementation through a stdin/stdout protocol (`oracle/slot_protocol_harness.c`): libjade, mlkem-native and kyber-py 4268/4268, aarch64 stand-in 4228/4228.
  - When the UAGL port lands, `slot_a64` links it automatically. That run is the byte-exact comparison against the original libjade.
- UAGL ML-DSA-87 vs ACVP: originally 32 pass / 413 not expressible. After the FIPS 204 interface work (ctx, internal, external μ, HashML-DSA): **452 pass, 0 fail, 0 gaps** (receipt: `tools/evidence/runs.jsonl` → oracle-lane, log `tools/evidence/logs/oracle-lane.txt`).

**Constant-time status:** no constant-time evidence exists yet. Earlier emulator-based trace work was withdrawn on
2026-12-02 (policy above). Source-level facts and the silicon measurement targets are in `docs/CONSTANT_TIME_AUDIT.md`;
measurements will come from EEC-CT on the reference silicon. Fixed at source level: `_sign_dbg_*` counters cleared before return.

**Standards** (`docs/STANDARDS_2026.md`, every claim cited)
- Our combiner matches SP 800-227 Eq. (15) and the IETF UniversalCombiner, and binds more than X-Wing.
- Owner decisions needed before freezing wire v1:
  - R1: ML-DSA ctx plus a signature prefix (domain separation).
  - R2: key commitment, +32 B (AES-GCM is not key-committing).
  - R4: CNSA 2.0 alignment, i.e. SHA-384/512 in the KDF.
  - R5: seed-only private key files.
  - R6: FIPS-140 mappable hedge (HMAC_DRBG) vs SHAKE hedge.

## 6c. Round 4: wire v1-final (2026-12-01)

Rule: highest official acceptance, optionally beyond. Spec: `docs/WIRE_V1.md`.
- Suite 0x01: composite KEM id-MLKEM1024-X448-SHA3-256 (draft-ietf-lamps-pq-composite-kem-23), composite signature id-MLDSA87-Ed448-SHAKE256 (RFC 10073), HKDF-SHA512 (SP 800-56C two-step), AES-256-GCM, HMAC_DRBG-SHA512 (SP 800-90A), seed-only keys. **[beyond]** key commitment and verify-after-sign.
- New UAGL modules: `curve448.uagl` (X448/Ed448; 1992/1992 vs RFC 7748/8032 and cryptography; receipt curve448), `kdf512.uagl` (HMAC/HKDF-SHA512, HMAC_DRBG; 480/480 NIST CAVP), `composite.uagl` (SHA3-256; IETF composites: 72/72 including the official IETF vectors), `seal_v1.uagl` rewritten (45/45: wire byte-identical to `tests/ref_tamgarun.py`, cross-open, 12 tamper regions, re-sign, forged commitment, low-order point, modulus check).
- The Python reference (`tests/ref_composite.py`) reproduces the official IETF composite vectors: pk/ek derivation, both official signatures, official decapsulation.
- The previous X25519/Ed25519 seal is archived in `legacy/`.
- Evidence gate (`./stack.sh evidence`): each claim must trace to an executed test plus a vector, oracle or spec; every file is sha256-pinned. This is the Proofgraph persistence/graph design, rebuilt with its defects fixed.


| # | Phase | Exit criterion (all executed on silicon, all via `./stack.sh`) |
|---|---|---|
| 1 | ML-KEM-1024 port lands | `docs/MLKEM_SLOT_CONTRACT.md` acceptance: ≥1000 seeds vs kyber-py + mlkem-native, ACVP vectors, `MLKEM=uagl hosted` green |
| 2 | Freeze wire v1 + name | magic bytes set, test vectors committed (`tests/vectors/*.bin` + expected hashes) |
| 3 | P1 release ELF | no dynamic section, `nm -u` empty, reproducible (two builds → identical sha256), seal/open interop with the Python model |
| 4 | Hardening | fixes from the adversarial review; secret-wiping audit; constant-time audit on silicon (EEC-CT capsules, per core type A53/A73); remove ML-DSA global mutable state (re-entrancy) |
| 5 | P2 static-pie + P4 library | same tests through each profile |
| 6 | P3 bare-metal | boot image on the reference silicon (owner's OS), UART I/O, caller coins, same vectors |
| 7 | Acceleration (optional) | AES-CE / PMULL / SHA3 backends, each byte-identical to the scalar path, selected by HWCAP |
| 8 | Assembler hardening (owner's tool) | U16 stride, negative-literal multiply, casts and narrow-parameter extension turned into hard **errors** instead of silent output; the OCaml port fixed or retired |

## 8. Known risks (stated, not hidden)

- **Silent miscompiles exist** in the assembler (see the contract hazard table). The gates catch `// unresolved`,
  but not the U16 stride or narrow-parameter cases. Only differential tests catch those.
- **Constant time is unaudited.** No timing evidence exists for any primitive.
- **Obfuscation step** (in the original diagram) adds no security beyond AEAD. Flags bits are reserved for it.
  Decision is open with the owner.
- **libjade** has no ARMv8 code in this snapshot (only amd64 AVX2), so it serves as a spec cross-reference, not a dependency.
