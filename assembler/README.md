# The UAGL assembler

UAGL source in, GNU AArch64 assembly out. Three implementations, one object file:

| Folder | Language | Run |
|---|---|---|
| `python/` | Python 3, standard library only | `python3 python/aarch64_assembler.py FILE.uagl` |
| `c/` | C, one file, no library | `cc -O2 -o uagl-c c/uagl_assembler.c -lm && ./uagl-c FILE.uagl` |
| `rust/` | Rust | `cargo run --release --manifest-path rust/Cargo.toml -- FILE.uagl` |

Each writes `FILE.s` next to the source. `sh rebuild.sh`, one folder up, runs all three on the library and compares the results. The C program writes 13 constants of the library in signed notation; the machine code is the same.
