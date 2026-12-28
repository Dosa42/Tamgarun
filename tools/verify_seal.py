#!/usr/bin/env python3
"""Checks a seal (MÜHÜR 1) with a library outside UAGL: pyca/cryptography 48 or newer.

    python3 verify_seal.py FILE samet-dogan.acik

A seal is a box inside a comment; its field names are Turkish. `kapsam` is the number of bytes it covers. The
signatures cover that many bytes right before the box, and the box from its first line up to the first line of
hex. Ed25519 (RFC 8032) and ML-DSA-87 (FIPS 204, empty context) sign the same bytes. `anahtar` is
SHA-256(Ed25519 public key || ML-DSA-87 public key).
If the seal is in a file of its own, FILE and FILE.muhur are read one after the other.
Exit code: 0 valid, 1 not valid, 3 valid, made with the public trial key (DENEME)."""
import hashlib, re, sys
try:
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric import ed25519, mldsa
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat
except ImportError:
    sys.exit("verify_seal.py needs the Python package cryptography, version 48 or newer")
if len(sys.argv) < 2:
    sys.exit("usage: python3 verify_seal.py FILE samet-dogan.acik")

# file types; text before the box, text after it, start of every line
TYPES = [
    (".uagl .uagl.md .uagl.txt .c .h .cc .cpp .hpp .rs .js .ts .css .java .kt .S .s", "\n/*\n", "*/\n", ""),
    (".ec .eca .v .ml .thy .sml", "\n(*\n", "*)\n", ""),
    (".lean", "\n/-\n", "-/\n", ""),
    (".py .sh .toml .yml .yaml .mk .cmake .project .cff", "\n", "", "# "),
    ("SHA256SUMS", "#\n", "", "# "),
    (".md", "\n\n```\n", "```\n", ""),
    (".txt", "\n", "", ""),
]
def read(name):
    try:
        return open(name, "rb").read()
    except OSError as e:
        sys.exit(f"cannot read {name}: {e.strerror}")
path = sys.argv[1]
data = read(path)
split = None  # where the seal's own file begins
for names, before, after, start in TYPES:
    if path.endswith(tuple(names.split())):
        break
else:
    before, after, start, split = "\n", "", "", len(data)
    data += read(path + ".muhur")

owner = "Samet Doğan"
trial = len(sys.argv) < 3
if trial:
    raw = lambda k: k.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)
    ed = raw(ed25519.Ed25519PrivateKey.from_private_bytes(b"UAGL MUHUR DENEME ANAHTARI ED255"))
    ml = raw(mldsa.MLDSA87PrivateKey.from_seed_bytes(b"UAGL MUHUR DENEME ANAHTARI MLDSA"))
else:
    key = dict(l.split(" ", 1) for l in read(sys.argv[2]).decode().splitlines())
    owner, ed, ml = key["ad"], bytes.fromhex(key["ed25519"]), bytes.fromhex(key["ml-dsa-87"])
trace = hashlib.sha256(ed + ml).hexdigest()
ed, ml = ed25519.Ed25519PublicKey.from_public_bytes(ed), mldsa.MLDSA87PublicKey.from_public_bytes(ml)

S = re.escape(start)
box = re.compile((
    f"(?P<before>{re.escape(before)}){S}╔═ (?P<owner>[^\n]+) ─ UAGL ─ MÜHÜR 1 ═╗\n"
    f"{S}║  (?P<what>[^\n]+) ◇\n"
    f"{S}║  kapsam ─ (?P<length>[0-9]+) bayt ◇\n"
    f"(?:{S}║  [^\n]+ ◇\n){{3}}"
    f"{S}║  anahtar ─ (?P<trial>DENEME ─ )?(?P<trace>[0-9a-f]{{64}}) ◇\n"
    f"{S}║\n"
    f"(?P<ed>{S}║  [0-9a-f]{{128}}\n)"
    f"{S}║\n"
    f"(?P<ml>(?:{S}║  [0-9a-f]{{128}}\n){{72}}{S}║  [0-9a-f]{{38}}\n)"
    f"{S}╚═══ 1 ═══╝\n{re.escape(after)}").encode())
unhex = lambda b: bytes.fromhex("".join(l.rsplit("║  ", 1)[1] for l in b.decode().splitlines()))
clean = lambda b: "".join(c if c.isprintable() else "?" for c in b.decode(errors="replace"))

if trial and any(not m["trial"] for m in box.finditer(data, split or 0)):
    sys.exit("this seal needs the public key: python3 verify_seal.py FILE samet-dogan.acik")
good, whole = 0, False
for m in box.finditer(data, split or 0):
    first = m.end("before") - int(m["length"])
    ok = first >= 0 and m["trace"].decode() == trace and m["owner"] == owner.encode() and bool(m["trial"]) == trial
    if ok:
        signed = data[first:m.start("ed")]
        try:
            ed.verify(unhex(m["ed"]), signed)
            ml.verify(unhex(m["ml"]), signed)
        except InvalidSignature:
            ok = False
    if ok:
        good += 1
        whole = (first == 0 and m["what"].startswith("dosya ─ ".encode()) and m.end() == len(data)
                 and split in (None, m.start()))
    print("ok     " if ok else "INVALID", clean(m["what"]))
boxes = len(re.findall(f"^{S}╔═ .* ─ UAGL ─ MÜHÜR 1 ═╗$".encode(), data[split or 0:], re.M))
valid = whole and good == boxes and (split is None or boxes == 1)
print("VALID" if valid else "NOT VALID", f"({good} of {boxes} seals)", "trial key" if trial else owner)
print("key", trace)
sys.exit((3 if trial else 0) if valid else 1)
