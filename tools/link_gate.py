#!/usr/bin/env python3
"""link_gate.py - link gates for every TAMGARUN harness / target / panel ELF (build host and A8; read-only).

Two gates per ELF:
  1. deny gate: no DEFINED symbol (text, data, rodata, bss, weak) matches DENY below (reference, third-party and
     not-owner crypto names). Same pattern everywhere (stack.sh hosted/oracle, ct-targets/build.sh,
     panel/build_uagl.sh, tools/make_harness_bundle.sh, tools/full_harness.sh).
  2. positive gate: every defined TEXT symbol of the ELF must be
       - defined in one of the --obj objects (the UAGL object build/tamgarun/all.o or fs/build_all.o), or
       - defined by the toolchain runtime the ELF was linked with (--kind c: libc.a, libgcc.a, libgcc_eh.a and the
         crt objects of $CC; --kind rust: the Rust sysroot of the aarch64-unknown-linux-musl target, self-contained
         musl + libunwind + std-family rlibs; --kind free: nothing), or
       - on the allow-list tools/link_gate.allow (harness and runtime helpers by exact name; Rust: allowed crates,
         and every item path of the owner crates tamgarun_panel / fbui by exact name).
     So a C or Rust routine under a neutral name that is not in the UAGL object fails the gate unless it is listed.
     Limit: code the compiler inlines into an allowed function (e.g. into main) has no symbol of its own; the
     positive gate covers every out-of-line function.
Usage: link_gate.py --kind c|free|rust --obj OBJ [--obj OBJ ...] ELF [ELF ...]
       link_gate.py --kind deny FILE [FILE ...]      deny gate only (ELF executables and objects; build-tree scan)
Env:   NM (default: aarch64-linux-gnu-nm on x86-64, nm on aarch64), CC (same rule, for --kind c),
       CXXFILT (Rust demangling; default <prefix>c++filt). Exit 0 = both gates clean for every ELF.
"""
import argparse, glob, os, platform, re, subprocess, sys

DENY = re.compile(r"^(mlkref|mlk_|PQCP_|OQS_|pqcrystals|EVP_|OPENSSL|x448|ed448|curve448|kdf512|hmac512|hkdf512|drbg|"
                  r"composite|tmgr_|seal_v1|open_v1)")
DENY_TEXT = "mlkref|mlk_|PQCP_|OQS_|pqcrystals|EVP_|OPENSSL|x448|ed448|curve448|kdf512|hmac512|hkdf512|drbg|composite|tmgr_|seal_v1|open_v1"
NATIVE = platform.machine() in ("aarch64", "arm64")
PFX = "" if NATIVE else "aarch64-linux-gnu-"
NM = os.environ.get("NM") or PFX + "nm"
CC = os.environ.get("CC") or PFX + "gcc"
CXXFILT = os.environ.get("CXXFILT") or PFX + "c++filt"
HERE = os.path.dirname(os.path.abspath(__file__))
SUFFIX = re.compile(r"(\.(constprop|isra|part|cold|lto_priv|localalias)(\.\d+)?)+$")


def nm(path, types):
    r = subprocess.run([NM, "--defined-only", path], capture_output=True, text=True)
    out = set()
    for ln in r.stdout.splitlines():
        p = ln.split()
        if len(p) >= 3 and p[-2] in types: out.add(p[-1])
    return out, r.returncode


TEXT = set("TtWwi")
ANY = set("TtDdRrBbWwVviGgSs")


def runtime_syms(kind):
    files = []
    if kind == "c":
        for n in ("libc.a", "libgcc.a", "libgcc_eh.a", "crt1.o", "crti.o", "crtn.o", "crtbegin.o", "crtend.o",
                  "crtbeginT.o", "crtbeginS.o", "crtendS.o", "rcrt1.o", "Scrt1.o"):
            p = subprocess.run([CC, f"-print-file-name={n}"], capture_output=True, text=True).stdout.strip()
            if os.path.isabs(p) and os.path.exists(p): files.append(p)
        if not any(f.endswith("libc.a") for f in files): sys.exit(f"link_gate: libc.a of {CC} not found")
    elif kind == "rust":
        sr = subprocess.run(["rustc", "--print", "sysroot"], capture_output=True, text=True).stdout.strip()
        d = os.path.join(sr, "lib/rustlib/aarch64-unknown-linux-musl/lib")
        files = glob.glob(d + "/self-contained/*.a") + glob.glob(d + "/self-contained/*.o") + glob.glob(d + "/*.rlib")
        if not files: sys.exit(f"link_gate: Rust musl sysroot not found under {d}")
    s = set()
    for f in files: s |= nm(f, TEXT)[0]
    return s


def load_allow():
    exact, crates, items, pats = set(), set(), set(), []
    for ln in open(os.path.join(HERE, "link_gate.allow"), encoding="utf-8"):
        ln = ln.split("#", 1)[0].strip()
        if not ln: continue
        k, _, v = ln.partition(":"); v = v.split()
        if k == "name": exact.update(v)
        elif k == "pattern": pats += [re.compile(x + "$") for x in v]
        elif k == "rust-crate": crates.update(v)
        elif k == "rust-item": items.update(v)
        else: sys.exit(f"link_gate.allow: unknown key {k}")
    return exact, crates, items, pats


OWNER_CRATES = ("tamgarun_panel", "fbui")


PRIM = re.compile(r"^<+(str|char|bool|\[[^\]]*\]|[iu](8|16|32|64|128|size)|f32|f64)>::")


def rust_ok(dem, crates, items):
    dem = re.sub(r"\[[0-9a-f]{8,}\]", "", dem)          # crate disambiguators of v0 demangling
    toks = re.findall(r"(?:^|[^\w:])([A-Za-z_]\w*)::", dem)
    if not toks: return bool(PRIM.match(dem))
    if any(t not in crates and t not in OWNER_CRATES for t in toks): return False
    for it in re.findall(r"\b((?:%s)(?:::[A-Za-z_]\w*)+)" % "|".join(OWNER_CRATES), dem):
        if it not in items: return False
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kind", required=True, choices=("c", "free", "rust", "deny"))
    ap.add_argument("--obj", action="append", default=[])
    ap.add_argument("elf", nargs="+")
    a = ap.parse_args()
    if a.kind == "deny":                 # deny gate only, for any ELF or object (build-tree purity scan)
        bad = 0
        for e in a.elf:
            allsyms, rc = nm(e, ANY)
            deny = sorted(x for x in allsyms if DENY.match(x))
            if rc or deny:
                bad += 1; print(f"link_gate FAIL {e}: " + (f"deny-list hits {len(deny)} {deny[:8]}" if deny else "nm failed"))
        print(f"link_gate deny-only: {len(a.elf)} files, {bad} with deny-list hits or unreadable")
        return 1 if bad else 0
    base = set()
    for o in a.obj:
        s, rc = nm(o, TEXT)
        if rc or not s: sys.exit(f"link_gate: cannot read symbols of {o}")
        base |= s
    rt = runtime_syms(a.kind)
    exact, crates, items, pats = load_allow()
    bad = 0
    for e in a.elf:
        allsyms, rc = nm(e, ANY)
        if rc or not allsyms: print(f"link_gate FAIL {e}: no symbols readable (stripped or missing)"); bad += 1; continue
        deny = sorted(x for x in allsyms if DENY.match(x))
        text, _ = nm(e, TEXT)
        resid = sorted(x for x in text - base - rt if SUFFIX.sub("", x) not in base | rt)
        if a.kind == "rust" and resid:
            dem = subprocess.run([CXXFILT], input="\n".join(resid) + "\n", capture_output=True, text=True).stdout.splitlines()
            if len(dem) != len(resid): sys.exit("link_gate: c++filt output does not match its input")
        else:
            dem = resid
        unknown = []
        for raw, d in zip(resid, dem):
            n = SUFFIX.sub("", raw)
            if n in exact or any(p.match(n) for p in pats): continue
            if a.kind == "rust" and d != raw and rust_ok(d, crates, items): continue
            unknown.append(d)
        if deny or unknown:
            bad += 1
            print(f"link_gate FAIL {e}: deny-list hits {len(deny)} {deny[:8]}; text symbols outside the UAGL object, "
                  f"the toolchain runtime and the allow-list: {len(unknown)} {unknown[:8]}")
        else:
            print(f"link_gate ok   {os.path.basename(e)}: deny-list 0; {len(text)} text symbols = UAGL object + "
                  f"{a.kind} runtime + {len(resid)} allow-listed helpers")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
