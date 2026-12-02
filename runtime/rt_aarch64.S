/* rt_aarch64.S — freestanding Linux/AArch64 runtime for stackcli (no libc).
   Provides: _start, raw syscall wrappers, memcpy/memset/memmove/memcmp (for the C ML-KEM slot),
   and two static .bss arenas (rt_buf_a / rt_buf_b).
   Syscall wrappers return the raw kernel value: >= 0 on success, -errno (as a 64-bit value) on error.
   UAGL has no SVC syntax (its Ω emits SMC #0), hence this file. */

        .arch   armv8-a
        .text

/* Linux AArch64 process entry: [sp] = argc, [sp+8..] = argv[], NULL, envp[], NULL, auxv. */
        .global _start
        .type   _start, %function
_start:
        mov     x29, #0
        mov     x30, #0
        mov     x9, sp
        ldr     x0, [x9]                /* argc (64-bit) */
        add     x1, x9, #8              /* argv */
        and     x9, x9, #~15            /* AAPCS64: SP 16-byte aligned (kernel already guarantees it) */
        mov     sp, x9
        bl      stackcli_main           /* UAGL: U64 stackcli_main(U64 argc, @U64 argv) */
        mov     w8, #94                 /* exit_group(x0) */
        svc     #0
1:      b       1b
        .size   _start, . - _start

        .macro  SYSCALL name, nr
        .global \name
        .type   \name, %function
\name:
        mov     x8, #\nr
        svc     #0
        ret
        .size   \name, . - \name
        .endm

        SYSCALL sys_openat, 56          /* (dirfd, path, flags, mode) */
        SYSCALL sys_close, 57           /* (fd) */
        SYSCALL sys_read, 63            /* (fd, buf, n) */
        SYSCALL sys_write, 64           /* (fd, buf, n) */
        SYSCALL sys_getrandom, 278      /* (buf, n, flags) */

        .global sys_exit_group
        .type   sys_exit_group, %function
sys_exit_group:
        mov     x8, #94
        svc     #0
1:      b       1b
        .size   sys_exit_group, . - sys_exit_group

/* Static arenas (no malloc). 16 MiB + 8 KiB each, zero-filled .bss (not stored in the file). */
        .equ    RT_ARENA_SIZE, 16777216 + 8192

        .global rt_buf_a
        .type   rt_buf_a, %function
rt_buf_a:
        adrp    x0, rt_arena_a
        add     x0, x0, :lo12:rt_arena_a
        ret
        .size   rt_buf_a, . - rt_buf_a

        .global rt_buf_b
        .type   rt_buf_b, %function
rt_buf_b:
        adrp    x0, rt_arena_b
        add     x0, x0, :lo12:rt_arena_b
        ret
        .size   rt_buf_b, . - rt_buf_b

/* Byte-wise memory helpers: the C compiler may emit calls to these even with -ffreestanding. */
        .global memcpy
        .type   memcpy, %function
memcpy:
        mov     x3, x0
        cbz     x2, 2f
1:      ldrb    w4, [x1], #1
        strb    w4, [x3], #1
        subs    x2, x2, #1
        b.ne    1b
2:      ret
        .size   memcpy, . - memcpy

        .global memmove
        .type   memmove, %function
memmove:
        cmp     x0, x1
        b.ls    memcpy                  /* dst <= src: forward copy is safe */
        cbz     x2, 2f
1:      subs    x2, x2, #1
        ldrb    w4, [x1, x2]
        strb    w4, [x0, x2]
        b.ne    1b
2:      ret
        .size   memmove, . - memmove

        .global memset
        .type   memset, %function
memset:
        mov     x3, x0
        cbz     x2, 2f
1:      strb    w1, [x3], #1
        subs    x2, x2, #1
        b.ne    1b
2:      ret
        .size   memset, . - memset

        .global memcmp
        .type   memcmp, %function
memcmp:
        mov     x3, #0
1:      cmp     x3, x2
        b.hs    2f
        ldrb    w4, [x0, x3]
        ldrb    w5, [x1, x3]
        add     x3, x3, #1
        subs    w4, w4, w5
        b.eq    1b
        mov     w0, w4
        ret
2:      mov     w0, #0
        ret
        .size   memcmp, . - memcmp

        .bss
        .balign 16
rt_arena_a:
        .skip   RT_ARENA_SIZE
        .balign 16
rt_arena_b:
        .skip   RT_ARENA_SIZE

        .section .note.GNU-stack,"",%progbits
