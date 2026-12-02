#!/usr/bin/env python3
"""TAMGARUN evidence graph: traceability + integrity gate for the claims the project makes.

usage: python3 -I tools/evidence/evidence_graph.py [--file F] [--root DIR] COMMAND ...
  check [--strict]          validate the graph, re-hash every node with a path (fail on mismatch / missing file),
                            require every Claim to reach >=1 Test AND >=1 of {Vector, Oracle, Spec}; report
                            orphans (non-Claim nodes no Claim reaches; --strict makes them fatal)
  trace CLAIM_ID            print the evidence chain below one claim (with on-disk integrity per file)
  dot                       Graphviz digraph on stdout (claim -> dependency edges)
  stamp                     rewrite sha256 fields from the files on disk after an intentional change; prints the diff
  run NAME [--output P]... -- CMD...
                            run CMD, append a canonical receipt to runs.jsonl (argv, exit code, sha256 of stdout,
                            stderr, each --output path and of evidence.json); exits with CMD's exit code

Evidence file (default: evidence.json next to this script; root default: two directories above this script):
  {"format": "tamgarun-evidence/1",
   "nodes": [{"id", "kind", "text", ["path", "sha256"], "deps": [id, ...]}, ...]}
  kind in {Claim, Test, Vector, Oracle, CTResult, Build, Spec}. Edges are derived from deps only ("A deps B" = A rests
  on B); there is no separate edge list. Canonical form: nodes sorted by id, deps sorted and unique, serialized as
  json.dumps(sort_keys=True, ensure_ascii=False, indent=1) + "\\n", UTF-8. Loading rejects any file whose bytes differ
  from its canonical re-serialization, so the file is byte-identical regardless of how it was produced.
This tool checks traceability and file integrity, not test results: it never runs the tests themselves.
Exit status: 0 ok, 1 check failed, 2 usage / malformed evidence file.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

FORMAT = "tamgarun-evidence/1"
KINDS = ("Claim", "Test", "Vector", "Oracle", "Build", "Spec")
SUPPORT = ("Vector", "Oracle", "Spec")          # a Claim needs >=1 of these, plus >=1 Test
NODE_KEYS = {"id", "kind", "text", "path", "sha256", "deps", "env"}
ENVS = ("silicon", "dev")   # execution environment of a Claim's supporting run (policy: only "silicon" is evidence)
REQUIRED = {"id", "kind", "text", "deps"}
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
CTRL = re.compile(r"[\x00-\x1f\x7f]")
HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_FILE = os.path.join(HERE, "evidence.json")
DEFAULT_ROOT = os.path.dirname(os.path.dirname(HERE))
DEFAULT_RUNS = os.path.join(HERE, "runs.jsonl")


class EvidenceError(Exception):
    """Malformed evidence file (structure, canonical form, graph shape)."""


# ───────────────────────────── canonical serialization ─────────────────────────────
def canonical_doc(nodes):
    out = []
    for n in sorted(nodes, key=lambda n: n["id"]):
        m = dict(n)
        m["deps"] = sorted(set(n["deps"]))
        out.append(m)
    return {"format": FORMAT, "nodes": out}


def dumps(nodes):
    """Canonical bytes for a node list (any order in, one byte string out)."""
    s = json.dumps(canonical_doc(nodes), sort_keys=True, ensure_ascii=False, indent=1) + "\n"
    return s.encode("utf-8")


def _no_dup_keys(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise EvidenceError(f"duplicate JSON key {k!r}")
        d[k] = v
    return d


def _bad_constant(name):
    raise EvidenceError(f"non-JSON constant {name}")


# ───────────────────────────── loading + validation ─────────────────────────────
def _check_path(p, nid):
    if not isinstance(p, str) or not p:
        raise EvidenceError(f"{nid}: path must be a non-empty string")
    if p.startswith("/") or "\\" in p or CTRL.search(p):
        raise EvidenceError(f"{nid}: path must be repo-relative with '/' separators: {p!r}")
    parts = p.split("/")
    if any(x in ("", ".", "..") for x in parts):
        raise EvidenceError(f"{nid}: path must be normalized (no '', '.', '..' segments): {p!r}")


def validate(nodes):
    """Structural validation of a node list; returns {id: node}. Raises EvidenceError."""
    if not isinstance(nodes, list):
        raise EvidenceError("'nodes' must be a list")
    by_id = {}
    for i, n in enumerate(nodes):
        if not isinstance(n, dict):
            raise EvidenceError(f"node #{i} is not an object")
        extra, missing = set(n) - NODE_KEYS, REQUIRED - set(n)
        if extra:
            raise EvidenceError(f"node #{i}: unknown field(s) {sorted(extra)}")
        if missing:
            raise EvidenceError(f"node #{i}: missing field(s) {sorted(missing)}")
        nid = n["id"]
        if not isinstance(nid, str) or not nid or CTRL.search(nid) or nid != nid.strip():
            raise EvidenceError(f"node #{i}: id must be a non-empty string without control chars or edge spaces")
        if nid in by_id:
            raise EvidenceError(f"duplicate id {nid!r}")
        if n["kind"] not in KINDS:
            raise EvidenceError(f"{nid}: unknown kind {n['kind']!r} (allowed: {', '.join(KINDS)})")
        if not isinstance(n["text"], str) or not n["text"].strip():
            raise EvidenceError(f"{nid}: text must be a non-empty string")
        if "path" in n:
            _check_path(n["path"], nid)
            if "sha256" not in n:
                raise EvidenceError(f"{nid}: path without sha256 (run `stamp`)")
        if "sha256" in n:
            if "path" not in n:
                raise EvidenceError(f"{nid}: sha256 without path")
            if not isinstance(n["sha256"], str) or not HEX64.match(n["sha256"]):
                raise EvidenceError(f"{nid}: sha256 must be 64 lowercase hex digits")
        if "env" in n:
            if n["kind"] != "Claim":
                raise EvidenceError(f"{nid}: env is only allowed on Claim nodes")
            if n["env"] not in ENVS:
                raise EvidenceError(f"{nid}: env must be one of {ENVS}")
        elif n["kind"] == "Claim":
            raise EvidenceError(f"{nid}: Claim needs env (silicon|dev)")
        deps = n["deps"]
        if not isinstance(deps, list) or not all(isinstance(d, str) for d in deps):
            raise EvidenceError(f"{nid}: deps must be a list of ids")
        if len(set(deps)) != len(deps):
            raise EvidenceError(f"{nid}: repeated dep")
        if nid in deps:
            raise EvidenceError(f"cycle: {nid} -> {nid}")
        by_id[nid] = n
    for n in nodes:
        for d in n["deps"]:
            if d not in by_id:
                raise EvidenceError(f"dangling dep: {n['id']} -> {d!r} (no such node)")
    cyc = find_cycle(by_id)
    if cyc:
        raise EvidenceError("cycle: " + " -> ".join(cyc))
    return by_id


def find_cycle(by_id):
    """Iterative three-colour DFS over deps. Returns one cycle as [a, b, ..., a] or None."""
    WHITE, GREY, BLACK = 0, 1, 2
    color = dict.fromkeys(by_id, WHITE)
    for start in sorted(by_id):
        if color[start] != WHITE:
            continue
        color[start] = GREY
        path = [start]
        stack = [iter(sorted(by_id[start]["deps"]))]
        while stack:
            nxt = next(stack[-1], None)
            if nxt is None:
                color[path.pop()] = BLACK
                stack.pop()
            elif color[nxt] == GREY:
                return path[path.index(nxt):] + [nxt]
            elif color[nxt] == WHITE:
                color[nxt] = GREY
                path.append(nxt)
                stack.append(iter(sorted(by_id[nxt]["deps"])))
    return None


def parse(raw):
    """Bytes -> validated {id: node}. Rejects non-UTF-8, non-JSON, wrong shape and non-canonical bytes."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as e:
        raise EvidenceError(f"not UTF-8: {e}") from None
    try:
        doc = json.loads(text, object_pairs_hook=_no_dup_keys, parse_constant=_bad_constant)
    except ValueError as e:
        raise EvidenceError(f"not JSON: {e}") from None
    if not isinstance(doc, dict) or set(doc) != {"format", "nodes"}:
        raise EvidenceError("top level must be an object with exactly 'format' and 'nodes'")
    if doc["format"] != FORMAT:
        raise EvidenceError(f"format must be {FORMAT!r}, got {doc['format']!r}")
    by_id = validate(doc["nodes"])
    canon = dumps(doc["nodes"])
    if canon != raw:
        line = _first_diff_line(raw, canon)
        raise EvidenceError(f"non-canonical file (first difference at line {line}); "
                            "regenerate it with dumps() or `stamp`")
    return by_id


def _first_diff_line(a, b):
    la, lb = a.split(b"\n"), b.split(b"\n")
    for i, (x, y) in enumerate(zip(la, lb), 1):
        if x != y:
            return i
    return min(len(la), len(lb)) + 1


def load(path):
    with open(path, "rb") as f:
        return parse(f.read())


def write_atomic(path, data):
    tmp = path + ".tmp"
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


# ───────────────────────────── graph queries ─────────────────────────────
def reach(by_id, start):
    """All nodes reachable from start via deps (excluding start), iterative."""
    seen, stack = set(), list(by_id[start]["deps"])
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(by_id[x]["deps"])
    return seen


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def file_state(root, node):
    """'ok' | 'MISMATCH' | 'MISSING' | None (no path)."""
    if "path" not in node:
        return None
    p = os.path.join(root, node["path"])
    if not os.path.isfile(p):
        return "MISSING"
    return "ok" if sha256_file(p) == node["sha256"] else "MISMATCH"


# ───────────────────────────── commands ─────────────────────────────
def cmd_check(by_id, root, strict, out, silicon=False):
    errors, warnings = [], []
    for nid in sorted(by_id):
        n = by_id[nid]
        st = file_state(root, n)
        if st == "MISSING":
            errors.append(f"missing file: {nid} ({n['path']})")
        elif st == "MISMATCH":
            errors.append(f"sha256 mismatch: {nid} ({n['path']}): recorded {n['sha256'][:16]}..., "
                          f"on disk {sha256_file(os.path.join(root, n['path']))[:16]}...")
    claims = sorted(i for i in by_id if by_id[i]["kind"] == "Claim")
    covered = set()
    for c in claims:
        r = reach(by_id, c)
        covered |= r
        kinds = {by_id[x]["kind"] for x in r}
        if "Test" not in kinds:
            errors.append(f"claim without a Test: {c}")
        if not kinds & set(SUPPORT):
            errors.append(f"claim without a Vector/Oracle/Spec: {c}")
    pending = [c for c in claims if by_id[c]["env"] != "silicon"]
    for c in pending:
        (errors if silicon else warnings).append(f"PENDING-SILICON (not evidence until re-executed on silicon): {c}")
    orphans = sorted(i for i in by_id if by_id[i]["kind"] != "Claim" and i not in covered)
    for o in orphans:
        (errors if strict else warnings).append(f"orphan (no claim reaches it): {o}")
    files = sum(1 for n in by_id.values() if "path" in n)
    counts = {k: sum(1 for n in by_id.values() if n["kind"] == k) for k in KINDS}
    print("nodes: " + ", ".join(f"{k} {counts[k]}" for k in KINDS) + f"  (total {len(by_id)}, "
          f"{files} hashed files, {sum(len(n['deps']) for n in by_id.values())} edges)", file=out)
    for w in warnings:
        print("WARN " + w, file=out)
    for e in errors:
        print("FAIL " + e, file=out)
    if errors:
        print(f"evidence: FAIL ({len(errors)} problems)", file=out)
        return 1
    print(f"evidence: OK ({len(claims)} claims, {len(claims) - len(pending)} silicon / {len(pending)} pending-silicon; each reaches >=1 Test and >=1 Vector/Oracle/Spec; "
          f"{files} file hashes verified; {len(orphans)} orphans)", file=out)
    return 0


def cmd_trace(by_id, root, claim, out):
    if claim not in by_id:
        print(f"no such node: {claim}", file=sys.stderr)
        return 2
    printed = set()
    stack = [(claim, 0)]
    while stack:
        nid, depth = stack.pop()
        n = by_id[nid]
        pad = "  " * depth
        tail = ""
        if "path" in n:
            tail = f"  [{n['path']} sha256 {n['sha256'][:12]} {file_state(root, n)}]"
        if nid in printed and n["deps"]:
            print(f"{pad}{n['kind']} {nid} (see above)", file=out)
            continue
        print(f"{pad}{n['kind']} {nid}{tail}", file=out)
        print(f"{pad}    {n['text']}", file=out)
        printed.add(nid)
        for d in sorted(n["deps"], reverse=True):
            stack.append((d, depth + 1))
    kinds = {}
    for x in reach(by_id, claim):
        kinds[by_id[x]["kind"]] = kinds.get(by_id[x]["kind"], 0) + 1
    print("reaches: " + (", ".join(f"{k} {kinds[k]}" for k in KINDS if k in kinds) or "nothing"), file=out)
    return 0


def dot_escape(s):
    """Escape for a DOT double-quoted string used as a label: backslash first (DOT gives \\x escString meaning),
    then quote, then line breaks -> \\n; other control characters -> U+FFFD. Nothing is truncated."""
    s = s.replace("\\", "\\\\").replace('"', '\\"')
    s = s.replace("\r\n", "\n").replace("\r", "\n").replace("\n", "\\n")
    return CTRL.sub("�", s)


SHAPES = {"Claim": "box", "Test": "ellipse", "Vector": "note", "Oracle": "component",
          "CTResult": "tab", "Build": "folder", "Spec": "cylinder"}


def cmd_dot(by_id, out):
    print('digraph evidence {', file=out)
    print(' graph [rankdir=LR, charset="UTF-8"];', file=out)
    print(' node [fontsize=10];', file=out)
    for nid in sorted(by_id):
        n = by_id[nid]
        label = f"{n['kind']}: {nid}\n{n['text']}"
        if "path" in n:
            label += f"\n{n['path']}\nsha256 {n['sha256']}"
        print(f' "{dot_escape(nid)}" [shape={SHAPES[n["kind"]]}, label="{dot_escape(label)}"];', file=out)
    for nid in sorted(by_id):
        for d in sorted(by_id[nid]["deps"]):
            print(f' "{dot_escape(nid)}" -> "{dot_escape(d)}";', file=out)
    print('}', file=out)
    return 0


def cmd_stamp(path, by_id, root, out):
    changes, missing = [], []
    for nid in sorted(by_id):
        n = by_id[nid]
        if "path" not in n:
            continue
        p = os.path.join(root, n["path"])
        if not os.path.isfile(p):
            missing.append(f"{nid} ({n['path']})")
            continue
        h = sha256_file(p)
        if h != n["sha256"]:
            changes.append((nid, n["path"], n["sha256"], h))
            n["sha256"] = h
    for m in missing:
        print("FAIL missing file: " + m, file=out)
    if missing:
        print("stamp: nothing written", file=out)
        return 1
    for nid, p, old, new in changes:
        print(f"stamp {nid} ({p}): {old[:16]}... -> {new[:16]}...", file=out)
    if changes:
        write_atomic(path, dumps(list(by_id.values())))
    print(f"stamp: {len(changes)} hash(es) updated", file=out)
    return 0


def receipt_line(rec):
    return json.dumps(rec, sort_keys=True, ensure_ascii=False, separators=(",", ":")) + "\n"


def cmd_run(name, outputs, argv, evidence_path, runs_path, root):
    if not argv:
        print("run: no command after --", file=sys.stderr)
        return 2
    try:
        p = subprocess.run(argv, capture_output=True, cwd=root)
        rc, so, se = p.returncode, p.stdout, p.stderr
    except OSError as e:
        rc, so, se = 127, b"", str(e).encode()
    sys.stdout.buffer.write(so)
    sys.stdout.flush()
    sys.stderr.buffer.write(se)
    sys.stderr.flush()
    outs = {}
    for o in outputs:
        fp = os.path.join(root, o)
        outs[o] = sha256_file(fp) if os.path.isfile(fp) else None
    mach = os.uname().machine
    parts = sorted({l.split(":")[1].strip() for l in open("/proc/cpuinfo", errors="replace") if l.lower().startswith("cpu part")}) if os.path.exists("/proc/cpuinfo") else []
    env = {"machine": mach, "cpu_parts": parts, "runner": bool(os.environ.get("RUNNER")),
           "silicon": mach in ("aarch64", "arm64") and not os.environ.get("RUNNER")}
    rec = {"name": name, "cmd": list(argv), "exit": rc, "outputs": outs, "env": env,
           "stdout_sha256": hashlib.sha256(so).hexdigest(), "stderr_sha256": hashlib.sha256(se).hexdigest(),
           "evidence_sha256": sha256_file(evidence_path) if os.path.isfile(evidence_path) else None}
    with open(runs_path, "a", encoding="utf-8") as f:
        f.write(receipt_line(rec))
    print(f"receipt: {name} exit {rc} -> {os.path.relpath(runs_path, root)}", file=sys.stderr)
    return rc


def main(argv=None):
    ap = argparse.ArgumentParser(prog="evidence_graph.py", description=__doc__.split("\n")[0])
    ap.add_argument("--file", default=DEFAULT_FILE, help="evidence JSON (default: %(default)s)")
    ap.add_argument("--root", default=DEFAULT_ROOT, help="repo root that node paths are relative to")
    ap.add_argument("--runs", default=DEFAULT_RUNS, help="receipt log for `run` (default: %(default)s)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check")
    c.add_argument("--strict", action="store_true", help="orphans are failures")
    c.add_argument("--silicon", action="store_true", help="every Claim must be env=silicon (release gate)")
    t = sub.add_parser("trace")
    t.add_argument("claim")
    sub.add_parser("dot")
    sub.add_parser("stamp")
    r = sub.add_parser("run")
    r.add_argument("name")
    r.add_argument("--output", action="append", default=[], help="repo-relative output file to hash (repeatable)")
    argv = list(sys.argv[1:] if argv is None else argv)
    tail = None
    if "--" in argv:                       # everything after the first "--" is the command for `run`
        i = argv.index("--")
        argv, tail = argv[:i], argv[i + 1:]
    a = ap.parse_args(argv)
    if a.cmd == "run":
        if tail is None:
            ap.error("run: missing `-- CMD...`")
        return cmd_run(a.name, a.output, tail, a.file, a.runs, a.root)
    if tail is not None:
        ap.error("`--` is only valid with run")
    try:
        by_id = load(a.file)
    except FileNotFoundError:
        print(f"evidence file not found: {a.file}", file=sys.stderr)
        return 2
    except EvidenceError as e:
        print(f"evidence: INVALID {a.file}: {e}", file=sys.stderr)
        return 2
    out = sys.stdout
    if a.cmd == "check":
        return cmd_check(by_id, a.root, a.strict, out, a.silicon)
    if a.cmd == "trace":
        return cmd_trace(by_id, a.root, a.claim, out)
    if a.cmd == "dot":
        return cmd_dot(by_id, out)
    if a.cmd == "stamp":
        return cmd_stamp(a.file, by_id, a.root, out)
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BrokenPipeError:                # e.g. `dot | head`: not an error of the graph
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
        sys.exit(1)
