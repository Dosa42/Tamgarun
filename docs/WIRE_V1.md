# TAMGARUN wire format v1 (suite 0x01)

Every component is the strictest officially specified construction available as of 2026-12-01.
Items marked **[beyond]** go further than any standard requires. Any other choice cites its source.

| Layer | Construction | Source |
|---|---|---|
| KEM | **id-MLKEM1024-X448-SHA3-256** composite ML-KEM | draft-ietf-lamps-pq-composite-kem-23 (IESG-approved, RFC Editor queue); FIPS 203; RFC 7748 |
| Signature | **id-MLDSA87-Ed448-SHAKE256** composite ML-DSA | RFC 10073; FIPS 204; RFC 8032 §5.2 |
| Envelope KDF | two-step KDF, HMAC-SHA-512 extract-then-expand (HKDF-SHA512), FixedInfo = label ‖ transcript hash | NIST SP 800-56C Rev.2 §5; SP 800-227 §4.6; RFC 5869 |
| Transcript hash | SHA-512 | FIPS 180-4; CNSA 2.0 hash set |
| AEAD | AES-256-GCM, 96-bit nonce | SP 800-38D; CNSA 2.0 |
| Randomness | HMAC_DRBG (SHA-512) instantiated from caller entropy, with additional input bound to the message and both parties' keys | NIST SP 800-90A Rev.1 §10.1.2 |
| Private keys | seed form only (ML-KEM d‖z, ML-DSA ξ, X448/Ed448 raw) | FIPS 203 §3.3, FIPS 204 §3.6, SP 800-227 §3.2, RFC 10073 §4 |
| Key commitment | 32-byte commitment derived with the AEAD key, checked before decryption | **[beyond]** |
| Verify-after-sign | the composite signature is verified before the wire is released | **[beyond]**: fault countermeasure |

## Keys
```
recipient_sk  120 = mlkem_d(32) ‖ mlkem_z(32) ‖ x448_sk(56)                  (= composite KEM dk)
recipient_pk 1624 = mlkem_ek(1568) ‖ x448_pk(56)                             (= composite KEM ek)
sender_sk      89 = mldsa_xi(32) ‖ ed448_sk(57)                              (= RFC 10073 composite sk)
sender_pk    2649 = mldsa_pk(2592) ‖ ed448_pk(57)                            (= RFC 10073 composite pk)
```

## Seal(pt, sender_sk, recipient_pk, entropy[48]) → wire
1. Require |pt| < 2^28.
2. DRBG = HMAC_DRBG-SHA512.Instantiate(entropy = E[0:32], nonce = E[32:48], pers = "TAMGARUN/1 DRBG").
   R = Generate(132, addl = SHA-512(pt) ‖ SHA-512(recipient_pk) ‖ SHA-512(sender_pk)).
   R = kem_m(32) ‖ x448_eph(56) ‖ aead_nonce(12) ‖ mldsa_rnd(32). The DRBG state is wiped.
3. (ct_kem[1624], ss[32]) = CompositeKEM.Encaps(recipient_pk; kem_m, x448_eph).
   The FIPS 203 §7.2 modulus check is applied to ek; an all-zero X448 output is refused.
4. H0 = "TMGR" ‖ 0x01 (version) ‖ 0x01 (suite) ‖ 0x0000 (flags) ‖ ct_kem ‖ aead_nonce.  (1644 bytes)
5. TH = SHA-512("TAMGARUN/1 transcript" ‖ H0 ‖ recipient_pk ‖ sender_pk)
6. OKM[64] = HKDF-SHA512(salt = TH, IKM = ss, info = "TAMGARUN/1 key-commit" ‖ TH); K = OKM[0:32], commit = OKM[32:64]
7. H = H0 ‖ commit  (1676 bytes); (C, tag) = AES-256-GCM(K, aead_nonce, pt, AAD = H)
8. B = H ‖ C ‖ tag;  σ = CompositeSig.Sign(sender_sk, M = B, ctx = "TAMGARUN/1 seal"; mldsa_rnd)   (4741 bytes)
9. Require CompositeSig.Verify(sender_pk, B, σ, ctx) **[beyond]**. wire = B ‖ σ;  |wire| = |pt| + 6433

## Open(wire, recipient_sk, sender_pk) → pt or ⊥
1. Length in [6433, 6433 + 2^28); magic, version, suite and flags must be exact.
2. CompositeSig.Verify(sender_pk, B, σ, "TAMGARUN/1 seal"): **both** ML-DSA-87 and Ed448 must verify. This happens before any secret-key operation.
3. ss = CompositeKEM.Decaps(recipient_sk, ct_kem). ML-KEM implicit rejection applies; an all-zero X448 output means ⊥.
4. Recompute TH and OKM. Constant-time compare of commit, else ⊥ **[beyond]**.
5. AES-256-GCM decrypt with AAD = H; tag failure means ⊥ with no plaintext released.

## Notes
- The composite KEM secret `ss` already binds the X448 ciphertext and public key and the composite label (IETF combiner).
  The envelope KDF adds the ML-KEM ciphertext, the nonce, the full recipient and sender keys, and the version and suite, through TH.
- The application ctx "TAMGARUN/1 seal" is carried inside the RFC 10073 M′. The ML-DSA ctx is the RFC 10073 label.
- Keys are TAMGARUN-only. RFC 10073 forbids reusing composite keys elsewhere.
- Not claimed: replay protection, deniability (signatures are non-repudiable by design), or forward secrecy for the sender.
