#!/usr/bin/env python3
# UAGL ─ verify_seal.py
#
# Copyright (c) 2026 Samet Doğan
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
# Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
# Commercial use needs a separate licence from Samet Doğan.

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

# ╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
# ║  dosya ─ verify_seal.py ◇
# ║  kapsam ─ 4915 bayt ◇
# ║  tarih ─ 2026-12-28 ◇
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  4292ea69057175082669e9954442485ba58fecb4c18a3f21a276dd4a023403f40851249b0304df3634296c1a15a1bf64237cb068420b294ecf0ffdc8c7093c0a
# ║
# ║  eb5faac29327c843b3e298c262bae96093ec60404b069daa45127a7034ab235c96bfe2eeacab94e70904966e4ba5530a55c01808372ae0b407a6e47900840b7c
# ║  9d5dd97aa8963068b6733fee731929c673ad6a45c23e6bb035d3d9774f5b8d3340a2b1015806d6c7bd61318de54e323afde49be0f7f56a87ea102c0ee7421020
# ║  e253bf7854c725c781e4e7fb0fd42a1b000a56c8f9c5469bfbcb26d6440c3447a88aec9a1d840ef4e9b71fed2f5d2cd5990cdd2af7f88bd31a7db87a4065ac4e
# ║  023ec83f8e6f349d92ccfea23167c363ae42553a144043fe6d1f42ac056fadd4f47296ef5f8be7f6ca15a5fdba73052ca85b72e03ab1f0fca6e146847524a894
# ║  a52f7cbce780389486a5adfba6a210167abee49b511e8d410c6582d18157ac0a6de27c4d4ef366f5b47e93166d02c64408b6f0b53c438b206535c83de3bddb8e
# ║  7b3cb7d4d34c1f004ecbdf57a5498f6edd5a578664ae51493633ca07c30313196a9028fd350c096f361e2199980f3be920e0ac9c798bebdf938f6bca06a8af7b
# ║  44f4fa59b6740140dd76d5d483c05c143896390d98bd9a5207dbc3789105b261d2168f64a542f07cc94fd90b3369135da1c54eb94c0f72d352520451a52c60b9
# ║  2598e85ad7f6c7c65f5f9d6ef40bc0a9a0a4df166fb7da1c1c45f23b2afb072c9e60c41900f4546db7c7abbf35568670016d91f7752b4b05511ffa1cd544ba57
# ║  c05a8ab3ab5481b0bfb5bf95c43a4475ce2dcbf9463d120c879b68c4fd64c9fba317ac2fb46a30f160a695e6e37432a6d511edc2e9e486edf8bcc2eb5d98c6c9
# ║  ff71fadbc242f24630caf014d6deb2f53de543d65e92a6b010ac8457c10c4a73a96808971689187098eaa0210c8a69c51d28acc9bc10fb3f760e2a0ac68f65bc
# ║  60bf6b8f48a7cb26ea38009fddbc8a978ef1d4648b8f9268ba56dcc2927e92490735eda83a92f24c8b01936def90bbc3dd820c797fb01e49e00c986792e19be0
# ║  d3fdafab7367e80e6deb30dee1833f04c8fe4f1931d45f85ff66d8604dc8365dce69d936f8665eab9dec0c87e680ae304d97ddddb360ebd9af8f390dab65e636
# ║  82f73dddef9b31f6957a8a1da91edc8bc75ae7924074b3f5226e4a1d4d90b60492cc253c60c05c7d0d9b49e5886e76f0b4fe0127a5f99fa75c5c3d0ac67f2032
# ║  ffe01904effc6e07821a63eb92c0c71368445a6631991940d52b4fdf20d045124d5ba33d816a91b225f46a1c2f6e1a3876c843101642b003f63f10a449a339e4
# ║  6e5fb9dcb43dbfc43927db0327bec9cd39de3651f2592992d8b6c770d782ba4d6900234c103a2dae28c6753a4cc3c2991d4f3e79b01257521825e3305070edae
# ║  fbcd8ef0f80015e8fdbb041e655b833fd37ed8d78e1b2e7fdefa8875946ddda64f705e7a5792b0d66f5b51056de0d989858314c773bdafe32e617b876e95655d
# ║  580d6fe537450fcbde3caf82cd17c4c8245273dbc2e45a860fa0e16542f5b5ef9812d4e8efd7eb9c1208d00c2223f0535be18b8e4b0de0a57a39699369a699eb
# ║  904571d972468384fc8cdbf57d1fb26e8d61bd90e1476d5831f5cd13b36def0dd47739c0aa67bb344f7ced1847c490c43d939077c4266509e72e933cede6f879
# ║  ba840e1e9edd21ec552cacf5af7d77941139af89f6f1d8af11e7a247dfb61eeaab178249841509999d6e724570af2dd0e9ce16fad0d9925d2ffeafee5dee5f7c
# ║  2c9c6fe99eebbcd50147e91f5ba5e7289fbce86733faa22f28f79b2d3e0a94a33c3dfc3046d529a83f00ca3046ea3a05fc1a39d3ddf9b567918f6231ca12b6a6
# ║  ed66dae219b3b3f25d2380722930171d59f87dac3f0c06ac5726d66029a8305387eed8ff0ee3b830371169b21d1dd946a462abd52dd3966ff3343d93dd106d32
# ║  35eaa35d13e17159a93a4f3f547db67dd97f4cf11298035cac49341735a6d167ab9ddda3b1f8793a6be224cfa51d654473a6ae898a8b733617cf8f645aa93aaa
# ║  299a3563c3d748a693c9d53e7f3c5f1a212e7b964872a5828e9eb5e5f38506c00e3b17bebfd4e4f4a390ed1ceac11ccc3430fa95c6977ca3a12e0101a6528141
# ║  7dd0a7f9798caa3f9171557566aaebe7ca699d3757aec42199a3ccda47a6103b1565402b237e2af7ca3bdea9125f3cd56eaad6d8eab5d4346ff37cf039f1c0b1
# ║  7057f0ce7de5e04d2b364b08a2abe1c50da26b75e44f2e6c2674dd7c45435fb6fdcb6e941d22f29500fc8f33c9ff4b44f0ddf14c88ccc99970b0fda7e12e960e
# ║  74e34dff3c6405479e8d92a6f0aae2362c4bddd748e4215cb138e3ff08ae17fa2822a68d4a6cfe1f8639548a666b4e6fe1b10b81621d67f33aef210e4708d1d7
# ║  8a590dd314b0bbdd34324f138252cb7c3cdaf8717cbf76ea60f7479929b769bded3c5d6d0e351c7417592dde22425c2ed372f97aa5de36b7cf8b4fd01507e11a
# ║  8fe0ca6c5f04907554d1e9d5eeda1bd808ae772147383368500c726b176be725928661e24d4586d38b694f3f33d00bb94c5f721b5b286f15b2f6bbaaea2e65a9
# ║  db0714eaf601bd871eb162c8657a0f7faf50435636dc4fece3dbb38d977a2e8d349a97fe92e29ff83855d09d688c49a2a00726b9ee14c873e473224ca6adc5d4
# ║  d903cff11b0b5f4bed346a52520803285f114b78e891c874ffa68705f642b75b06127fe9e653a9b7cf6351d5fe675405e8b7a2a1c5c0de37b9fca5714b077343
# ║  6b2f93f7ba72aafaa119c70cb968ddf77b31b913b970da719385487e88086bdf62cd507bc65b13f80a36fdbbf2068a349b4adba69a667bd300b710c919ee232f
# ║  204f3c2fc9bc47ba139019e7769fa6fbd675da3d80fa442e9444a1468c75443a041b1c78f374d7dff70e2e21622444410e98960d5049b98c7b89a173e457f051
# ║  09db64d83d3919bfdc8f347b48253b3c923125866127f57497ea99a98801668a98b058078b695a2c50eedd7c3e3fb29547f2ec9fd279f46299733fe9c015ff55
# ║  e2c63b0c81aba4a4dd769655e4829189e98bd1f0dad7bf0b93e005db3c886a1d87ffb7e7a2c014591eed5aa7020d539c2abacc0c91ea0188244531bae0fa3343
# ║  c516d8e36f2a9cbf4c710e5be0e36677a5a20b5cae64587fbdb0c395fccad1c739bd1dce2c1328042296b846adb51d080b34e32c8d1844137ad0fb29fce78ada
# ║  0b1d7b16f4c53e1ee51910396cae4c1e969e3c39c287f4c83f5e0db32ef72ee641b2b0a85e4c98fc98c2a376a7ad1e55a74b874efdfc52d6d0131669f944f5ef
# ║  e8af6dac0245d73ff196ec81c8214c669a5953093ab371b780ad0f83a8ce3b27907f6ab02193e7e16f56e3022938382c833f1a5251ddd4a5c8d0d28086279e1b
# ║  b7aca6d9d35e7848e3a2130c0491d94355abdaae3a18cfdd498d134d8117f0906027dbf32ab718a3e8eae33c6e3521188d231eb5baf457c1fb599b6cb5b6a9ec
# ║  ff215fa5e459021e9d840f84eac7efc2bbc0afe2884a5bcbc37c2e886200a03dfe1883b65124da205509987f0780535b1c49ca2ee06d81c513466fc125b58efb
# ║  9edd91cc89b6b485b23fd504a54e4aecd3e0e03598604d0079929b28c8ab389a99bf8a90baed0c9630288afe0e24a678aa0153da195be21ef1a3e66efea59649
# ║  0b40bc45421281cbe302198e4f012ecea71858355743dbe5612649942d1cceed11c416230566b4984920f7856d1b7f6043f4f7c16c082e598a92ded519d119bb
# ║  c356001f4de394615fbdd58d4e4f963a84c4bec892c12deab4e1a2bda5d3aea0d49767541647061ccf79ae5c66e423d1c16a9816ffbd5245581f62fe9433d89e
# ║  a4f2780ada4b404ef55503e7a4edbd15cadd4e6d6ad25a6ffae9e3d4b273231c2c14dbdddf7cd0bdfc0a821e0215e22ab3bad376763509c68cb5b8494b7abc65
# ║  904e351c001474dc88851980a723089e54c2901508dccf258c019b87c6fb68b4e5df64d3df452a12630cd1ad5b3564c24ae77c9bba28896ccbce91810e56d281
# ║  6ecc892f553f093b227962023ec53909b64011f7f73749fec5f206773332795101189f56183ff07fff1be0a8b6db7535b655fdee6b10da88f8b0b4c7b0b67acd
# ║  7b3780a38ddea2fcb125780242e84e8dda196649e31881a59e419a4a00b3e169c15481a2f7fe0ef9677940bb6e454f105cdb5b444125b17edf42bd87b1ffa26e
# ║  681dd1895a21645a0dd116ea4268c54864d30795e5dd8e43a11ff79d3b2ac7d2e0fd500684396393975f9d264731238e073022cff5c995e54ba172ab451cbb40
# ║  838ce0ac457be36fac75b6c0dbda0b48e82c59597eccec739d2f9196e4f8d2f8df63072a92f1607c197908a07c4120b742895858d865e3c2f6e5c7291719a886
# ║  26cd6a70948731c1139c46d77f79d6bd52e9ec6c049940714b9285abe890c12d836dcf6f38ba0783d964efe9461816b782b95d7ae79a3346527d09e8bc4b0230
# ║  a16ab398cb4ad3b3f000054f14861861881c34f48b406770d546f85266ed8ac9c43fed71c99cb811810667aa62db10544e866d3380dd3977b5e2b68b0c447691
# ║  472cd3d5510da66b87adc9b2ecd2b155fe1eeefc981a7055e031631a4c12186ea80df3d13e5253247b44cef9141b4d7f03ab6529194db85297bab307b002fc1b
# ║  65f18a1df5835445cc04499a36eb318f534a2999135fdeecfa5f58e87a716a30e389c93f7d688e70b0b701607cbaf8f54ae052c7427e6cfd08b228bd411a9df7
# ║  6cd7ea901c4a81a5ec1002db0d1a952e9edb8db4514d63797287ec98eee0c58b2c6258bb21ec1a4459b74879a6c0f392e5b89d0744860daa3066aa439cfe87f2
# ║  094fc88c6800ca0efb5fba786a67a0abce16e32f1db31b6ec3e30c9bd8280c8cec27ece6ffe35ebe7b4187c35d12a2e90b9f1f0fe62cbada0d4d5b535102a31d
# ║  04f143e55364cc67cd159d0b404795d2fec15c6628fa837bd8f8db8dbb83a6448b12f4c9b0cad3cfd0430c986dc2fc5dcad36bafa4e0debb1f5361721d6f1e5c
# ║  0bfc4b9e1e7a40116880a7dabdf34749f1b70c1698873ec5e3663340db7cb4fd0813a349a87762184e1ebabedfcf3920fcf0326e75ca93956ee16df4f40da4e2
# ║  4c6b3b384d9820a2430d8fb16011e81f2900dbf2dc858d3b880f0fc8462f4508bdc2fec178aa8ecb48d8965b68c62ad8d367f492f88aef853c6d2064175555a0
# ║  406b6084ddcb37cabccb9fa29f00c647ca71ccb575374017653b02db1a0a1db550c6f31c24f4b2bbed3eeb89a2312502edcc87c3682bef657a8310ea5c9fe3ca
# ║  c7b5d0a5e282486559a95ca4ad59617810b142282cdefde5c8cfdb171a2b1966e4214da70f0996d3e7f877440b5124f09e02eb3fb212446d6d8a09e2f50e5785
# ║  cb61bd7ce16bd010799b618272fcc9ff86c1cd1ef7b8e2e04af0d4dcaedf7043790dced3e3b9c78632bf492f1cc7c7f6004ca2a408d88db8dfc250f71b116c0b
# ║  8841b953ece139cbaec1ebad30e16ed8c918394bdad9490082b9aca64e0180f0ed799f60fed11289fea71e1188ff26522f5c78f69dc9344aee01984092cebd8d
# ║  1585996bd40932fa9211321594d7fa86f01aeba2f742e6f7a435a0e3417d2da7d0d9dac0885c2663452d793e684b92dc04e2f3314dea6b5da3fcbad3ad6aa050
# ║  11484e5d916cd0a3d8a39e0dff69bccf0143c0233bd1c568cb04ba38c07a653e162674984931f2f619a4ba3cde7e43c3890f5238f9866471bf5955727f3f652e
# ║  1745b96995d50e4cfc2eb0f7c1c7e0e4d646d1e04c7ce23b2ff9f51a205052dbdee03919134aca09639ab417200ecd2d53d87b49501d48fe5818ab142cc47589
# ║  710c95f016506a6ce6021bd2b42e5e18d1754025b3e81904e9c7de5f039541a5ba513b198809685e10a057fb05e83fce8a99690cf5ea14118e88b981062dd34d
# ║  4937ef9a545326e3ece3222b66e4bde5ec44a405cc609dc7f8990390604345f704077f28b8dbf55569c8ec54b7e703272caec3cf8c9215ed394d181e46e77d4c
# ║  f177c28e3b2f12cda50bd6d2868b51c1ea5ea7b80393cd65abc5f071792377d384abc1aa3acc4f8516dc2c0ec739792872f4a8b6e6599b173f371525fcf45401
# ║  24895da5dc8d4787ac2a7c85e06130efa20e76e13ed85c9d57caba2ba87bd158e3c7269fbb04d28337bfb0b6b4cd5add9c3c5539bf28d095abf929425cb09de0
# ║  7f8ab3f1114b7d3d0f0c881138fbe08e6bb2337de1e1581c738b2a62d1eddc563d6b6d3bd0203cb4d208493023404309dd46bc3fbedaba1f6ea2fb0b696920ba
# ║  38ca053311a57b6512aa8936a1771563501fa7ae7dce5e1376f0a89b2df3b0791db5df643f6f1bd5651898b87400fe2650cd5f1b3c0127f72460394cffc9f059
# ║  5d99c2850e62c494c7a510253d70fddd601cd243c644cd063c1538bec3538beaf31880c568fb6c853cd265cdb1395993370bf2f05eff74ebb11ef8909f796048
# ║  2837525567737686c10d1b1d21343e4397a3aaed2c30338cb5c7d3e6ef03040d11527478828490afbbbeeb054c797df0f9fa071a232d52b9d9dc004c5af71b2f
# ║  3b81869cdd00000000000009141d2b323a3e45
# ╚═══ 1 ═══╝
