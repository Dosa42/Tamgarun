"""Filter ACVP gen-val JSON (prompt.json + expectedResults.json) to ML-KEM-1024 / ML-DSA-87.
usage: extract_acvp.py <gen-val/json-files> <out dir> <repo url> <commit>
Output: <out>/<vector set dir>/{prompt,expectedResults}.json (same schema, other parameter sets
removed) and <out>/SOURCE.txt with the upstream URL, commit and sha256 of every upstream and stored file."""
import hashlib, json, os, sys
src, out, url, rev = sys.argv[1:5]
KEEP = {"ML-KEM": "ML-KEM-1024", "ML-DSA": "ML-DSA-87"}
lines = [f"ACVP vectors: {url}", f"commit: {rev}",
         f"raw base: https://raw.githubusercontent.com/usnistgov/ACVP-Server/{rev}/gen-val/json-files/",
         "filter: parameterSet in {ML-KEM-1024, ML-DSA-87}; JSON re-serialized (indent=1, key order kept)",
         "", "# sha256  upstream-file (unmodified upstream bytes)"]
stored = []
for d in sorted(os.listdir(src)):
    keep = next((v for k, v in KEEP.items() if d.startswith(k + "-")), None)
    if not keep: continue
    os.makedirs(f"{out}/{d}", exist_ok=True)
    tg = None
    for f in ("prompt.json", "expectedResults.json"):   # prompt first: it carries parameterSet

        raw = open(f"{src}/{d}/{f}", "rb").read()
        lines.append(f"{hashlib.sha256(raw).hexdigest()}  gen-val/json-files/{d}/{f}")
        j = json.loads(raw)
        body = j[1] if isinstance(j, list) else j
        if tg is None: tg = {g["tgId"] for g in body["testGroups"] if g["parameterSet"] == keep}
        body["testGroups"] = [g for g in body["testGroups"] if g["tgId"] in tg]
        data = (json.dumps(j, indent=1) + "\n").encode()
        open(f"{out}/{d}/{f}", "wb").write(data)
        stored.append(f"{hashlib.sha256(data).hexdigest()}  {d}/{f}  ({sum(len(g['tests']) for g in body['testGroups'])} tests, groups {[g['tgId'] for g in body['testGroups']]})")
lines += ["", "# sha256  stored subset (relative to this directory)"] + stored
open(f"{out}/SOURCE.txt", "w").write("\n".join(lines) + "\n")
print("\n".join(stored))
