# Sources of the vectors in tests/wycheproof/vectors/

All files are byte-identical copies of the upstream files (checked with `cmp` at import, 2026-12-02 UTC).
They are read only by tests/wycheproof/run_wycheproof.py (ML-KEM-1024 and the other primitives) and by
tests/test_hosted_diff.py (mlkem512_wycheproof, mlkem768_wycheproof: the ML-KEM-512/768 files, added 2026-12-03 from the
same commit, byte-identical to upstream); nothing here is linked into any device artifact.

## Project Wycheproof (C2SP)

- repository: https://github.com/C2SP/wycheproof
- commit: c0cfeee0654850a5f407628a00381e6e685227cd (2026-11-29)
- directory: testvectors_v1/
- license: Apache-2.0 (copy: LICENSE.wycheproof)

| local file | upstream file | sha256 | tests |
|---|---|---|---|
| aes_gcm_test.json | testvectors_v1/aes_gcm_test.json | 985e5ecc172e181eaf49e89508b9470dcf478002eb7e8559c707eb42dc97dfe7 | 316 |
| x25519_test.json | testvectors_v1/x25519_test.json | 35c3f5231cf25cc640b524d403461deee9e49441d5d915a3a25b2c8ff5adbe7d | 518 |
| ed25519_test.json | testvectors_v1/ed25519_test.json | ea80ffebac085e21cb9d3e903e7fa2b448d96702da5b31f061d0b83b430b74b3 | 210 |
| hmac_sha256_test.json | testvectors_v1/hmac_sha256_test.json | 2d201cfa61d1bf95e6f5d07d96634b4a348b31e8eaa277ad7c8d09677b7a743f | 174 |
| hkdf_sha256_test.json | testvectors_v1/hkdf_sha256_test.json | bb2b462a38b251cb52a2aede706d6d4b62b26864f4e80c95497507ddb07c5f1e | 86 |
| mlkem_1024_test.json | testvectors_v1/mlkem_1024_test.json | 17c5b764d78c05522f1980fcb41d82add573f11de5d13004ae0b83bf46d9c43a | 202 |
| mlkem_1024_keygen_seed_test.json | testvectors_v1/mlkem_1024_keygen_seed_test.json | cd9241bf5d65a78e005866ea2c660615c17f50caa9afc2b96fd1573cc65617b5 | 100 |
| mlkem_1024_encaps_test.json | testvectors_v1/mlkem_1024_encaps_test.json | da41e8daf57e40a6b334a722e3f56067817352f5583fdb2434da1a2cd611358e | 269 |
| mlkem_1024_semi_expanded_decaps_test.json | testvectors_v1/mlkem_1024_semi_expanded_decaps_test.json | a4a7c88152df3d8d4b3f33aad584167dfaff67195cfde08aac4b981030b4d05c | 9 |
| mlkem_512_test.json | testvectors_v1/mlkem_512_test.json | 18bc5455d5bf8226b3ab1d1deb51f3ed7c44b3d90039eb25416d40fa77e76f20 | 200 |
| mlkem_512_keygen_seed_test.json | testvectors_v1/mlkem_512_keygen_seed_test.json | 877ae6f5550d0e802086e5812bdbd23c16afa31cd3bff9669cd9661d3fbf2d85 | 100 |
| mlkem_512_encaps_test.json | testvectors_v1/mlkem_512_encaps_test.json | 85a69664f2e8243f5085f01fb22f9635b100b16a8935cf2b2ac94c127511a20c | 261 |
| mlkem_512_semi_expanded_decaps_test.json | testvectors_v1/mlkem_512_semi_expanded_decaps_test.json | bb90c7997dc3695e52882608b7c79675a012c031dd50dc08e76c4775a762ad14 | 9 |
| mlkem_768_test.json | testvectors_v1/mlkem_768_test.json | c59c067ae794c343df575dd90f6f7458f51881b11a22d6e9d8677c8d9ee21e90 | 201 |
| mlkem_768_keygen_seed_test.json | testvectors_v1/mlkem_768_keygen_seed_test.json | fde5abe284396f4cb3c4610b90d680f0b57782e94c3365c97aee59e24881ebe4 | 100 |
| mlkem_768_encaps_test.json | testvectors_v1/mlkem_768_encaps_test.json | 9d4381f94c40853bba430245b94968b7390d9175aacd9f1ae4e250a71c78b713 | 265 |
| mlkem_768_semi_expanded_decaps_test.json | testvectors_v1/mlkem_768_semi_expanded_decaps_test.json | e4438ab7d4dd7b6ace7165e45aeed4403082f981f86300c8369f69d3d071060a | 9 |
| mldsa_87_sign_seed_test.json | testvectors_v1/mldsa_87_sign_seed_test.json | 6e801c2916fee64e71cd845928513726cdbfe688ef41be4544e472e4d8742c8e | 96 |
| mldsa_87_sign_noseed_test.json | testvectors_v1/mldsa_87_sign_noseed_test.json | 911e90bfc5a40e1ebed21580c079bb5e7233e6bd87a35fa285af5870ecfb79ad | 69 |
| mldsa_87_verify_test.json | testvectors_v1/mldsa_87_verify_test.json | 54adffe10f6dad7941ffd97f77ad4e5c85cb3a54d44cf5ce1c95cb1757b9ba14 | 241 |

## C2SP/CCTV (ML-KEM)

- repository: https://github.com/C2SP/CCTV
- commit: b88c4b206254ac543df240097e0f1fcc6a664821 (2026-11-01)
- license: CC0-1.0 (stated in ML-KEM/README.md)

| local file | upstream file | sha256 |
|---|---|---|
| cctv/strcmp_ML-KEM-1024.txt | ML-KEM/strcmp/ML-KEM-1024.txt | 5059fcb4d5912c37bef560e92608799b576cf785bc20708688f65ffcfca4adfb |
| cctv/unluckysample_ML-KEM-1024.txt | ML-KEM/unluckysample/ML-KEM-1024.txt | 8da6cdb2fb0d4e2223dfa5229ec97d4ded7b93bd8b2202e9a7533850c817b8cd |
| cctv/modulus_ML-KEM-1024.txt.gz | ML-KEM/modulus/ML-KEM-1024.txt.gz | 5792e788280ecdf5be7bfd2d8b66e18a0f9b9c80f4beb1d801fd27d20e882bf7 |
| cctv/intermediate_ML-KEM-1024.txt | ML-KEM/intermediate/ML-KEM-1024.txt | af15ceb9c7129a152e0a9d66caabe0567b566b949bacfe8349c6a3c4b46cb64a |
| cctv/README.ML-KEM.md | ML-KEM/README.md | 97c8e10fe83d4512edf8d37d8344cdc4a6dde321bac22a098b2ef3793cc3dd4d |

Accumulated vectors: no file; inputs are generated from SHAKE-128("") as ML-KEM/README.md specifies.

## Observations made while importing (build host, pure Python, 2026-12-02)

- CCTV `intermediate` and `unluckysample` were generated for FIPS 203 ipd: K-PKE.KeyGen uses G(d) without
  the final-standard domain byte k (rho in the intermediate file equals SHA3-512(d)[:32]; SHA3-512(d||0x04)
  differs). Their key-generation step is therefore skipped with that reason; Encaps(ek, m) and Decaps(dk, c)
  are unchanged between ipd and final and are run.
- The CCTV published accumulated digests (47ac888f... for n=10000, ML-KEM-1024) are FIPS 203 ipd digests:
  kyber-py 1.2.0 with G(d) patched to the ipd form reproduces 47ac888f...; unpatched (final FIPS 203)
  kyber-py gives e3bf82b013307b2e9d47dde791ff6dfc82e694e6382404abdb948b908b75bad5, which
  run_wycheproof.py uses as the final-FIPS 203 reference (oracle-derived, not a published value).
- CCTV ed25519/ at this commit holds README.md and LICENSE only (no ed25519vectors.json); CCTV ML-DSA/ holds
  an accumulated-vector generator and benchmark data, no fixed vector files. Neither is imported.
- Wycheproof testvectors_v1 at this commit has no AES-256-GCM vectors with tags shorter than 128 bits.
