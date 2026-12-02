"""Tests for tools/evidence/evidence_graph.py (stdlib unittest, no network, no long tests).
usage: python3 -I tests/evidence/test_evidence_graph.py [-v]"""
import hashlib
import importlib.util
import io
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TOOL = os.path.join(ROOT, "tools", "evidence", "evidence_graph.py")
_spec = importlib.util.spec_from_file_location("evidence_graph", TOOL)
eg = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(eg)

LABELS = "Claim ∧ ◇ ✓ 𐰉 \"quoted\" back\\slash\nnewline"


def readb(path):
    with open(path, "rb") as f:
        return f.read()


def sha(b):
    return hashlib.sha256(b).hexdigest()


def sample_nodes(vec_sha="0" * 64):
    return [
        {"id": "claim:x", "kind": "Claim", "text": LABELS, "deps": ["test:t", "vec:v"], "env": "dev"},
        {"id": "test:t", "kind": "Test", "text": "test ✓", "deps": ["oracle:o", "vec:v"]},
        {"id": "vec:v", "kind": "Vector", "text": "vector 𐰉", "path": "vectors/v.bin", "sha256": vec_sha,
         "deps": ["oracle:o"]},
        {"id": "oracle:o", "kind": "Oracle", "text": "oracle ◇ 1.0", "deps": []},
        {"id": "spec:s", "kind": "Spec", "text": "orphan spec", "deps": []},
    ]


def raw_doc(nodes):
    """Canonical-looking bytes WITHOUT validation (for building malformed files)."""
    doc = {"format": eg.FORMAT, "nodes": sorted(nodes, key=lambda n: n["id"])}
    return (json.dumps(doc, sort_keys=True, ensure_ascii=False, indent=1) + "\n").encode()


class Repo:
    """Temporary repo root with one vector file and an evidence.json pointing at it."""

    def __init__(self):
        self.root = tempfile.mkdtemp(prefix="evtest-")
        os.makedirs(os.path.join(self.root, "vectors"))
        self.vec = os.path.join(self.root, "vectors", "v.bin")
        with open(self.vec, "wb") as f:
            f.write(b"vector bytes\x00\xff")
        self.ev = os.path.join(self.root, "evidence.json")
        with open(self.ev, "wb") as f:
            f.write(eg.dumps(sample_nodes(sha(readb(self.vec)))))

    def cli(self, *args):
        p = subprocess.run([sys.executable, "-I", TOOL, "--file", self.ev, "--root", self.root,
                            "--runs", os.path.join(self.root, "runs.jsonl"), *args],
                           capture_output=True, text=True, encoding="utf-8")
        return p.returncode, p.stdout, p.stderr

    def close(self):
        shutil.rmtree(self.root, ignore_errors=True)


class Determinism(unittest.TestCase):
    def test_insertion_order_and_dep_order_do_not_matter(self):
        base = eg.dumps(sample_nodes())
        rng = random.Random(7)
        for _ in range(50):
            ns = [dict(n, deps=list(n["deps"])) for n in sample_nodes()]
            rng.shuffle(ns)
            for n in ns:
                rng.shuffle(n["deps"])
            # key insertion order inside each node shuffled too
            ns = [dict(rng.sample(list(n.items()), len(n))) for n in ns]
            self.assertEqual(eg.dumps(ns), base)

    def test_canonical_round_trip_and_form(self):
        b = eg.dumps(sample_nodes())
        self.assertTrue(b.endswith(b"\n") and not b.endswith(b"\n\n"))
        by_id = eg.parse(b)
        self.assertEqual(eg.dumps(list(by_id.values())), b)


class NonAscii(unittest.TestCase):
    def test_utf8_round_trip_unescaped(self):
        b = eg.dumps(sample_nodes())
        for s in ("∧", "◇", "✓", "𐰉"):
            self.assertIn(s.encode("utf-8"), b)          # stored as UTF-8, not \\u escapes
        self.assertNotIn(b"\\ud803", b)
        by_id = eg.parse(b)
        self.assertEqual(by_id["claim:x"]["text"], LABELS)
        self.assertEqual(by_id["vec:v"]["text"], "vector 𐰉")

    def test_dot_escaping_keeps_everything(self):
        out = io.StringIO()
        eg.cmd_dot(eg.parse(eg.dumps(sample_nodes())), out)
        d = out.getvalue()
        self.assertIn('Claim ∧ ◇ ✓ 𐰉 \\"quoted\\" back\\\\slash\\nnewline', d)
        self.assertIn('"claim:x" -> "test:t";', d)
        self.assertIn("0" * 64, d)                        # no truncation of hashes
        for line in d.splitlines()[3:-1]:                 # every node/edge line has balanced unescaped quotes
            unesc = line.replace("\\\\", "").replace('\\"', "")
            self.assertEqual(unesc.count('"') % 2, 0, line)

    def test_dot_escape_unit(self):
        self.assertEqual(eg.dot_escape('a"b\\c\nd\te'), 'a\\"b\\\\c\\nd�e')


class Malformed(unittest.TestCase):
    def reject(self, data, frag):
        with self.assertRaises(eg.EvidenceError) as cm:
            eg.parse(data)
        self.assertIn(frag, str(cm.exception))

    def test_unknown_kind(self):
        ns = sample_nodes()
        ns[3]["kind"] = "Rumour"
        self.reject(raw_doc(ns), "unknown kind")

    def test_dangling_dep(self):
        ns = sample_nodes()
        ns[1]["deps"].append("vec:nope")
        ns[1]["deps"].sort()
        self.reject(raw_doc(ns), "dangling dep")

    def test_duplicate_id(self):
        ns = sample_nodes()
        ns.append(dict(ns[3]))
        self.reject(raw_doc(ns), "duplicate id")

    def test_cycle(self):
        ns = sample_nodes()
        ns[3]["deps"] = ["claim:x"]                       # oracle -> claim -> test -> oracle
        self.reject(raw_doc(ns), "cycle")

    def test_self_loop(self):
        ns = sample_nodes()
        ns[3]["deps"] = ["oracle:o"]
        self.reject(raw_doc(ns), "cycle")

    def test_long_chain_and_long_cycle_no_recursion_limit(self):
        n = 20000
        ns = [{"id": f"n{i:05d}", "kind": "Test", "text": "t", "deps": [f"n{i + 1:05d}"] if i + 1 < n else []}
              for i in range(n)]
        eg.validate(ns)                                   # deep acyclic chain is fine
        ns[-1]["deps"] = ["n00000"]
        with self.assertRaises(eg.EvidenceError) as cm:
            eg.validate(ns)
        self.assertIn("cycle", str(cm.exception))

    def test_non_canonical_bytes(self):
        good = eg.dumps(sample_nodes())
        variants = {
            "no trailing newline": good[:-1],
            "extra newline": good + b"\n",
            "compact": json.dumps(json.loads(good), sort_keys=True, ensure_ascii=False).encode() + b"\n",
            "ascii escaped": (json.dumps(json.loads(good), sort_keys=True, ensure_ascii=True, indent=1)
                              + "\n").encode(),
            "indent 2": (json.dumps(json.loads(good), sort_keys=True, ensure_ascii=False, indent=2)
                         + "\n").encode(),
        }
        for name, data in variants.items():
            with self.subTest(name):
                self.reject(data, "non-canonical")
        ns = sample_nodes()
        ns[1]["deps"] = ["vec:v", "oracle:o"]             # unsorted deps
        self.reject(raw_doc(ns), "non-canonical")
        doc = json.loads(good)
        doc["nodes"].reverse()                            # unsorted nodes
        self.reject((json.dumps(doc, sort_keys=True, ensure_ascii=False, indent=1) + "\n").encode(),
                    "non-canonical")

    def test_other_shape_errors(self):
        ns = sample_nodes()
        ns[0]["weight"] = 0.12345
        self.reject(raw_doc(ns), "unknown field")
        ns = sample_nodes()
        ns[2]["path"] = "../escape"
        self.reject(raw_doc(ns), "normalized")
        ns = sample_nodes()
        del ns[2]["sha256"]
        self.reject(raw_doc(ns), "path without sha256")
        self.reject(b'{"format": "x", "nodes": []}\n', "format must be")
        self.reject(b'{"format": "tamgarun-evidence/1", "nodes": [], "nodes": []}\n', "duplicate JSON key")
        self.reject(b"\xff\xfe", "not UTF-8")


class Integrity(unittest.TestCase):
    def setUp(self):
        self.r = Repo()

    def tearDown(self):
        self.r.close()

    def test_check_passes_then_tamper_fails(self):
        rc, out, err = self.r.cli("check")
        self.assertEqual(rc, 0, out + err)
        self.assertIn("evidence: OK", out)
        self.assertIn("WARN orphan (no claim reaches it): spec:s", out)
        rc, out, _ = self.r.cli("check", "--strict")
        self.assertEqual(rc, 1)
        with open(self.r.vec, "r+b") as f:                # flip one byte of the vector file
            f.seek(3)
            c = f.read(1)
            f.seek(3)
            f.write(bytes([c[0] ^ 1]))
        rc, out, _ = self.r.cli("check")
        self.assertEqual(rc, 1)
        self.assertIn("FAIL sha256 mismatch: vec:v", out)

    def test_missing_file_fails(self):
        os.remove(self.r.vec)
        rc, out, _ = self.r.cli("check")
        self.assertEqual(rc, 1)
        self.assertIn("FAIL missing file: vec:v", out)
        rc, out, _ = self.r.cli("stamp")
        self.assertEqual(rc, 1)
        self.assertIn("nothing written", out)

    def test_claim_coverage_rules(self):
        ns = sample_nodes(sha(readb(self.r.vec)))
        ns[0]["deps"] = ["oracle:o"]                      # claim no longer reaches a Test
        with open(self.r.ev, "wb") as f:
            f.write(eg.dumps(ns))
        rc, out, _ = self.r.cli("check")
        self.assertEqual(rc, 1)
        self.assertIn("claim without a Test: claim:x", out)
        ns = [n for n in ns if n["id"] not in ("vec:v", "oracle:o")]
        ns[0]["deps"] = ["test:t"]
        ns[1]["deps"] = []
        with open(self.r.ev, "wb") as f:
            f.write(eg.dumps(ns))
        rc, out, _ = self.r.cli("check")
        self.assertEqual(rc, 1)
        self.assertIn("claim without a Vector/Oracle/Spec: claim:x", out)

    def test_stamp_updates_and_reports(self):
        with open(self.r.vec, "ab") as f:
            f.write(b"intentional change")
        self.assertEqual(self.r.cli("check")[0], 1)
        rc, out, _ = self.r.cli("stamp")
        self.assertEqual(rc, 0)
        self.assertIn("stamp vec:v (vectors/v.bin):", out)
        self.assertIn("1 hash(es) updated", out)
        self.assertEqual(self.r.cli("check")[0], 0)
        data = readb(self.r.ev)
        self.assertEqual(eg.dumps(list(eg.parse(data).values())), data)   # still canonical
        rc, out, _ = self.r.cli("stamp")
        self.assertIn("0 hash(es) updated", out)

    def test_invalid_file_exit_2(self):
        with open(self.r.ev, "ab") as f:
            f.write(b"\n")
        rc, _, err = self.r.cli("check")
        self.assertEqual(rc, 2)
        self.assertIn("non-canonical", err)

    def test_trace_output(self):
        rc, out, _ = self.r.cli("trace", "claim:x")
        self.assertEqual(rc, 0)
        lines = out.splitlines()
        self.assertEqual(lines[0], "Claim claim:x")
        self.assertIn("    " + LABELS.split("\n")[0], out)
        self.assertIn("  Test test:t", out)
        self.assertIn("    Oracle oracle:o", out)
        self.assertRegex(out, r"Vector vec:v  \[vectors/v.bin sha256 [0-9a-f]{12} ok\]")
        self.assertIn("(see above)", out)
        self.assertEqual(lines[-1], "reaches: Test 1, Vector 1, Oracle 1")
        self.assertEqual(self.r.cli("trace", "claim:none")[0], 2)

    def test_run_receipt_is_canonical(self):
        rc, out, _ = self.r.cli("run", "demo", "--output", "vectors/v.bin", "--",
                                sys.executable, "-I", "-c", "print('hi ✓')")
        self.assertEqual(rc, 0)
        self.assertIn("hi ✓", out)
        rc2, _, _ = self.r.cli("run", "fails", "--", sys.executable, "-I", "-c", "raise SystemExit(3)")
        self.assertEqual(rc2, 3)
        lines = readb(os.path.join(self.r.root, "runs.jsonl")).decode("utf-8").splitlines()
        self.assertEqual(len(lines), 2)
        rec = json.loads(lines[0])
        self.assertEqual(lines[0] + "\n", eg.receipt_line(rec))
        self.assertEqual(rec["exit"], 0)
        self.assertEqual(rec["outputs"], {"vectors/v.bin": sha(readb(self.r.vec))})
        self.assertEqual(rec["stdout_sha256"], sha("hi ✓\n".encode()))
        self.assertEqual(rec["evidence_sha256"], sha(readb(self.r.ev)))
        self.assertEqual(json.loads(lines[1])["exit"], 3)
        self.assertFalse(any(k in rec for k in ("time", "timestamp", "date")))
        self.r.cli("run", "demo", "--output", "vectors/v.bin", "--",
                   sys.executable, "-I", "-c", "print('hi ✓')")
        again = readb(os.path.join(self.r.root, "runs.jsonl")).decode("utf-8").splitlines()[2]
        self.assertEqual(again, lines[0])                 # same run -> byte-identical receipt


class RealGraph(unittest.TestCase):
    """The committed evidence.json must be canonical and structurally valid (file hashes: `check`)."""

    def test_repo_evidence_parses(self):
        by_id = eg.load(eg.DEFAULT_FILE)
        claims = [i for i in by_id if by_id[i]["kind"] == "Claim"]
        self.assertGreaterEqual(len(claims), 10)
        for n in by_id.values():
            if "path" in n:
                self.assertTrue(os.path.exists(os.path.join(ROOT, n["path"])), n["path"])



class SiliconPolicy(unittest.TestCase):
    """Execution-environment policy: only env=silicon Claims are evidence."""
    def test_claim_without_env_rejected(self):
        nodes = sample_nodes(); del nodes[0]["env"]
        with self.assertRaises(eg.EvidenceError):
            eg.validate(nodes)

    def test_env_only_on_claims_and_known_values(self):
        nodes = sample_nodes(); nodes[1]["env"] = "silicon"
        with self.assertRaises(eg.EvidenceError):
            eg.validate(nodes)
        nodes = sample_nodes(); nodes[0]["env"] = "emulated"
        with self.assertRaises(eg.EvidenceError):
            eg.validate(nodes)

    def test_silicon_gate(self):
        by_id = eg.validate(sample_nodes())
        out = io.StringIO()
        self.assertEqual(eg.cmd_check(by_id, "/nonexistent", False, out, silicon=True), 1)
        self.assertIn("PENDING-SILICON", out.getvalue())

if __name__ == "__main__":
    unittest.main()
