# UAGL assembler, Rust

`cargo build --release` gives `target/release/uagl-asm`; `uagl-asm FILE.uagl` writes `FILE.s`. `cargo test --release` runs the programs in `tests/fixtures/` and compares each with its expected assembly.
