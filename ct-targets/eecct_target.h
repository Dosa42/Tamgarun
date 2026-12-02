/* EEC-CT target ABI v1 — the only contract between a system under test and the EEC-CT witness.
 * A target is a freestanding AArch64 static-PIE ELF (ET_DYN, no PT_INTERP, no DT_NEEDED, only
 * R_AARCH64_RELATIVE relocations, no W+X segment) that defines the object symbol `eecct_target`.
 * The witness loads it at run time from a sealed memfd (hash-pinned), screens every executable word
 * (no SVC/HVC/SMC, no MRS/MSR/SYS, no WFI/WFE), maps it W^X and runs it single-threaded under
 * seccomp strict mode. The witness contains no knowledge of any target.
 *
 * Measurement: for each call the witness chooses a class (0 = fixed input `fixed`, or all-zero when NULL;
 * 1 = fresh random input from its DRBG), copies `input_len` bytes into the input buffer outside the timed
 * region, then times exactly one call of run(input, scratch). */
#ifndef EECCT_TARGET_H
#define EECCT_TARGET_H
#include <stdint.h>
#define EECCT_MAGIC 0x3154475454434545ull /* "EECTTGT1" little-endian */
#define EECCT_ABI 1
struct eecct_target_v1 {
    uint64_t magic;
    uint32_t abi;
    uint32_t input_len;     /* 1 .. 4096 */
    uint32_t scratch_len;   /* 0 .. 16 MiB, zeroed by the witness before setup */
    uint32_t flags;         /* reserved, 0 */
    const char *name;
    const char *desc;
    const uint8_t *fixed;   /* class-0 input, input_len bytes, or NULL for all-zero */
    int  (*setup)(uint8_t *scratch);                      /* optional, once, untimed; 0 = ok */
    void (*run)(const uint8_t *input, uint8_t *scratch);  /* the operation under test */
};
#endif
