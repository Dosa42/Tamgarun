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
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  44f40561cae87f3b8d47de7186c8d514b94aa44797d1a627de050b1b1306773b661318496bc87841a53650d16a96d55cb07b576f0c9d5b1405575014f8fdd300
# ║
# ║  45c6cc9b133ba6cb73f9346f96c21ac2c0316393ac8859b0e3110029ac16fba9ea90bf725497ba3957043481646ee7c48e7306c09f9b96c5f51ec783b89f9e6d
# ║  86d8ed524c65f6846cc97973a94a4d6765994341969c1050b42e99a0f58556176ad3413f28fb956fb934774af2d1725265eed58215b1df24d40a5b791f839913
# ║  dc0077a760b64c8df757423b062dd00417080784bd34cc55cf615b9f5c31dbd1145248c129f7286a52d636100a1e55f0ff01dae6d2e4a9c24c29aa63ae518b23
# ║  3d451ff6ce9c44103ac1018208f478c6cf2bc3d5cdbfee454d57ca734a85d43d701809158dec19c69a8eade355a2a59f3c9313ed598748fdbd9d8751752a055f
# ║  897b64e4d285251b4d5cb3803f65f0ebe2abaa85146e5aa7f82adb29be8446662ec7152624f1504e33a367a367f70ae910f6936a1387d2213ab15d11c1af788f
# ║  82d023c51557ec9228ef83b5b7773f754063cfda0a96388ad728ef2c091c43c2a912ece05cbc8e883e35221c9932cdab962637549f100394a8abe664a5dfe650
# ║  24707ebbac93bbf76855742efa0dd47336243a874378468242335988d172a6488867eabde52caeabc42b94b1830ba5b5dd60dd3c968cdd5997ada006e73dcb79
# ║  dd94661bd37ea9ca7ad39666e74fd22319e5042f62b69514f20fd9d26bb9649708579e48a6a678ed255f6ac09d4aea4134a1b02a79e5671fb5eb20d8b672bbb9
# ║  ed1c1ea94bfb241bab06fac4167d2496d5e4bb1d9dceb2dd5a1bacb494c2a639a46dda5ba99651c7d13e3a03fcd9b78b26cd71299e4cea51c05321ad929c2665
# ║  63ede97dc399a6fec724591fda1a6418d02b7194a06f48e1ccd38a1dfe146a490a39f3f5e6997ccb547953b03b699ec6a02881a1d7ba0bf8cffb33767b40f65a
# ║  eecae1cc6aacb66180857525ca2267447940988b358714a3ddc6a883f6488463a0a6a0b110dc625f18430f32a5444fecaf6915d90f47e2a516f52d1518e20bb5
# ║  421b4bf3c2bb6fe0c7337ecf4229b0ae66b1d394eb7b66222374b89377356c7dab45234231b58f4ca9891c07256c97ebbeb248dc4f216d8bdcbe3736e1a377a1
# ║  5ec44d6734d002b07094c393596e3a50dc872c8537180b676e3dffd2de1bdda9247e452a733558665dfadcbe11a9978d8740b171090ac065dfc46cbc9df8e24e
# ║  809741856368aa0b2e06d1d26d1bcc3d59a9da3e1cdfc3162c3169790660a9786b99190e61cc7efa1a2c61d30c4d6f7351cd1be137d1905e2d9052b6ef678c31
# ║  6b2e709751bb428ce18e33fb79902e189bc7ce6b4fbba2e858d0fc782ef8233135f8009e911bec9d46407415eb77abc1a35133654dda4a7acaf6d0e2b10d51aa
# ║  1653f0d9e2794cdc88c88123296e60a06d50c3a602beddec7ae146922c90625013d97f944249f714119c8e28391a8f3d9786765961f63dbe848e9763547e515b
# ║  86e9bd039f68c9cb2d9e1ecddad7ebfa954cac76982d6934dd9319b0c39cf198eb70ce23d6cde0ff6e71e25be4c6f156c2a84efe99cd813268719aca5f5e53e4
# ║  ad72f78f6e8839e0071e284037eb0329fed2c8599d843ccd3000032e35a7d8ca641764671cf70a7ff4c58386e3a36a7f53f9d7516866c05367d72cda0c8b579f
# ║  b51eb563feaec7d710ae8383a1b04ddcd9be238a78c1f78d719e30bd238a6b2379bd445baff7fd8c5a1b69ecb52d46f285542c62e89d32a88fe7bc7a0b6c4b96
# ║  1a62a6c74914b1065b8f91a9ee4c6e2e78d59178e87e73fa7862ae5ff186c0f32d2c50a6e5eb70e26599df87e03f0ba7d63119b230cc29e0cab6184445a53225
# ║  60d4bd6540ed7021bc32e6e6b2f0dff6f00295b168225f8b8df26305a7600738e7b22ab3efafae53261ca08a72be4eb324b08e86ed0f4019ba231317d2bc7c3b
# ║  8fdf1df151aff51e1762d70f2eca0f5eaf00b75ff40c8d0f49bca64743434cf58690683c829dd0ed16cb6457427da98a77bbcb32feeb5f781995e597369aaa3a
# ║  8a8cb23976271103e59b642bd0e2ab034d743cf99f9d2811e0e7f07687c9d3cbc36175068fa17955ffb48235f92008d81f2abf7c5f81c2cd1acba1b87e5c0d77
# ║  839f7e686cec2f8cebc2565b7d9fdd99b3787e6ffd999eb12264570fcfafaa67beacd230080626c35802e0f24a7ab55ff652069630bcdab03fcc6d2633f80cec
# ║  83cf93e93d7d80a4ec53a58ecfafc7c261f3918fca1581af28b3163b8d06c74724acb2fdc7e842593df7d22288007345e6d6c4637d14356d5b9cd579f7daa141
# ║  f64d768fff5038cd991f4f15e5b494be6be7545db05365316ac3bf92aaf0beccdf1f104c8f916f875a1ed2bdf59012a899410cf35c00a9cc2b78a3f8e66a217b
# ║  245b32c2049539772b88f87ddbe98b08f2c27e6fe80dbe99b062ac17a6f9fa222e8c8b66ef5fcaf119e7858c95f867d73bcc23c15df93abc8c8464dd7166bb99
# ║  100a66d9a0a05f7540f35915ae14ae9971376d0688db0f075236ab367a088990e09bba4c148f05301094c8001fa654716b23c7d4c6bf02c53f1ebfda38f995b2
# ║  9a7cb49b04b21bea725a6ca760b185b7e753b9c8d28405e71db1f1c98550645f1a6ddbe78e652868c057da5a44dd874e7bf5065ba5c5325a3fabea83c9b4ad69
# ║  b41d401b0d13caf486d64c37f3bacacc1dbaf3ecc7aca20e0b7b0bb8765f82054fd941b1326b0410f116502fb3677844d49f99ab64f9604022c1999b3cf3946b
# ║  bfca6d327186f1f6da042bb401bba2ca893dddfee0607a09ee125af6a34eb8d8888259e9b511ad5fdf4593f35786d5cfb6ad860c269814932fe4a17cd4d88122
# ║  186e5d4723ed16a24805a124021b3b45a1cacd968e129094741233db312d905953a6ebbd8ce7be173052fce6a485334427eb3becef02bcfb0036edf9b92f4def
# ║  b38ac08bd139ac59f127965588153dbee40ef73f24b8d4674a42bfd036465f64be84782336df7deb46c093d013f67850964e278d04fca174068b6b40054360af
# ║  98eaaafb70d485982a82a822166b8d9eb3f5a4c12a010ff89ba4d2194828aab041fe8056f3971a7686e86f63907cc6f7f401e483003b46f3a6bf6f1bcc8774cc
# ║  ad5221e09ecee9a82b679ab8a5bf5e8d5759f2fd8b318fb7dd9d36814e532e3faec25f65660f17bd4f2c0208d25ddea060f10ae350e4a8bae153f61d399294c5
# ║  e67ad64c40a14f293884d2740b824bca3e27051db430bc864d2c49be6ade41245a791f151cf9de8ba131f2f1df2633c3e5eb885a8c91ca35c9799f114a03f1c9
# ║  a1e3ac77894d525b93241d8f9cc3b9be262708a014ef195fc049083aadb20c98ece41abd696e78fade38e3ec6ad535064848df2c0f4af184e39cd3972793b1a2
# ║  0a964974e2c6dc7c7da9d3b3995b3067fb28f5245b44ee4c405d9e4251623bdb33a185eed293e955a74358c1d0c219483139fb0c070cc01bcd5ad44f277557d7
# ║  6a014055bcccfd2433490ae970fa4c4c0dd23e17bdeb9143bfa5be277998c00bb00aa24aedf1d2c2e9ad787008c1e83fe951c2ed292ef75e8449b605b1548d3d
# ║  74cb49a8d8b71af8c482cbd883748ccb5dd0d84cb954a4643b856b7d2d68e50179cac77bcf45700e9138d33bc966a5ae762119f8e4efa3a88e62f3491cde4a71
# ║  71f2f6d2baad11aca0a8e80be1ad1ee75379c6ff6b605cc955c817e929bc278f3d2663660dc0843ea47932398b192ae29a8c22a82890548130167969d7d97c08
# ║  9c76eba1a8e3203a6ed0044c19e3b73e05c8fb4ff1e4e154d8d748098e8b6dbee8fa981d9fc08311aca967683cca213743cc106c7673fa4b38b4d980062ca4c7
# ║  46ee9b19dc2bf90e4c0a5547a032a7eec177ff4cad746b377bb1002edf2a884d34c1986a1e0eb48dbddc354a21425f4b2c02b53c150a1e03e20fc9d18a3c8512
# ║  ce6e2e86bac1b60ef319585edb0820fac1bbebe54ba9a88d0028814a31566d0dd9fa020598c5d42dced75403f18502ae9d6d6206d62ee68c93f272c9ace04447
# ║  beab0b5da7dd14ff68fd4605bd5906727cd2b4aedbe1e54594af64cc2d257953e1929fa22e313503156c2c3479278c778cfb3eb67b3be0c39a4bcddafce6e512
# ║  fbd1c7a531d62ecdeec4856d1ea371143ac24474e18237ae079ec3ecf3c9c7f2ff09efbe4fc40eefc85ff1c4d391d61217bd46cd08042017cbf8ce7b70583fd2
# ║  dcd8f5e698f96490bdd8fd3620b7387c1e900452ec22af9eb7e1ad0c86c2d710a5802a94498b1821eee9ea0e40a41df1fb91c08975f4d0747f566d70987fb06b
# ║  0b20c7e6b54f02721b9563580c1ae35a615d464c83a093d4dc45de3434889dfdadd12a59aebe85800942ccbdf0e702878b76f8e868ff449dae1fec44d20c3e3c
# ║  e10613c068b41b169d4547f6f201d4dde8dca95864fab651289b639a22f36c4e12b1599db9a781d71cc96fd69f24a5c635358db430e7f5da84472d3b35541c2f
# ║  7dd1ca803f50e36b486531884b16c71543fb11d7c04bd0b489f734ee66eff0d64beaf97b4a4c143836807bdeb1022e1847e64ef3c16eaf127102acf6189cf7c4
# ║  7004e67ee914872d92100827e63582877d17989e4b38b4d2d4f60071eddf14b055b95f2efaed0614ea1d54fc4d27afad3d512ad89cbcdea4d7b6836aba3c72f8
# ║  db1a22859f1919b6e2873d7f15dfc253c23117cadb1d16a5860eba8d0b82035468e00f561ae8daf669a7133addf39196c9d3eb350d203ad47b9e7d2fa671cd91
# ║  476ea6b81cb058aab8f7037e88d53f64fc62ab704452fa64b0e791caa317726a82174a267d56b6e5424935a3e2758f74697119c227ea18dff27d70ee92adef14
# ║  a5ad3592f1e763c757ab4e454802573eb0d24b5558fd488e95acae1b6d42b8d3172437f5148e821c31ab843be933f0acb9c3bb0711ce7f3e5ff52ec18da496c6
# ║  690275cdd73512fadf4dfc288f934820b3b7a693be50cce26afe1f68a24a4b50fb137073120a9cc28bcf404d80bcd303a593010bbdc4a974d0843de098b8a881
# ║  efa8e7d06cba7223a47ed68574ce9dd2f59b220d2ae44f0537980317f004f124a67f98aa0f39975fb2a49da668a07e305d4ecc1f2883aa3f32adb52e94e4bac5
# ║  503da7e173507a63cab1275102d9e667de8f3ca664d79c63c346e5469aad0d0dc787d8b788a8c277b173d8314b9ead0d8df6ef4538bc732a6d55607cac662bcb
# ║  8abe9215ceee3fcbb0baf875aae709c61abbb838c999246a8e17956f911f02358f1ad12f153143638295dfe579c7d6e67a0029bd079424f3182198ca3523bde2
# ║  d460c91d3d0bcf31d8e2a18e65de5959d998ee5156de27239e9a5a68fed5a2365f76473f7ab6e54015cf99d66efb61f02ad41bc4a50ab4031da0b7520a5a483a
# ║  854675879541f037a1c5d3fa752c48063cb5dcf048ac4e4cc22c9649621340e5a83a28f8b69849a0ae7287db86b99a060b30bbbf8e3c0537389b2d767fcd5d58
# ║  6b53ddc5b3454f94b5b858d08f4fbf043ef999b7387ce8de73f2954a6815a34b66099777e51d11ce1855f7333f52f127632d2b13d15c99e9d52c963820c8c197
# ║  48e46be38c0b4fcc14938003aa316db910d7c6d79be0f58cdb4ca3bdf317da2e011c05078f3213c9255585dbb2231fe0b0ba98af6811be4bef00a22087997520
# ║  89df5c765275dd7e4d8cc558a624faf2a90f15f1484c648aab202eeb470bb7290db32d380c2dd2526de35519edba9c4a0bd75384e809878c4109a7914a51ab2a
# ║  0eeab7c9b2136d971be82334d5bcc2b67e39f7bc101eb5011e9d82a507c989997e052da5cfaf74a9671eb6d367b9595474a9241b81a554d7251e02c8ee017578
# ║  cb4068756f210d82387aa682400ced31a1833b2f126b03ecccf7d17024779253d23bdf919811bc13e2072d537e68107f215b13aa304e148a09f511444bc17f57
# ║  454009bebe804da0fecd6ad82fd4fa70c0128b427a9aec59a0e7a71d2963144f0c3bcfd536c669005508bcc27defa85bbd99f0d7d8af06ded75badbc9bb63466
# ║  195ed8d09cf20fb4f19a4bd1b90c12dbca7c460bb82692b2415e313c5e1a0fefae1dd2b8006c1f9f66c575fd4b122ccc7b044d12004cd58f1b60d2b919604f26
# ║  77a7b60d12fed0734a7c87b162c7c16fdc6c848eae45cdc065372c19e72566388db938e443cb1622fafcc056e19f210840f7ca879add3f97aedcf7769f98f9c4
# ║  91e8bfd740bb6726d2da0e8cdf5b648e55b3908bbdb5bf76302c1c10105e3525a039e3fe3a06b0adc04f08b34866ce8ab5a3602d837f5c6d0c13a64c0e50ad7d
# ║  df25657ff9c81e8b4c7967311106778322dfbfffe9075583ad5caab0ce6112bcdbc2aa280d881f679491ac6d2ff0b0de76608023b1eb6f7677559c4b357f240f
# ║  e1bc41fb0426eb8f8902bc2c8547d6dc9412e1ac130fc2f772a125a4a1e1894f55d4e8f641fbe8a1a404072eb59e06f037262eb21fc4a5da8c30ddc7463feb23
# ║  1c3d7f82aadfef2954b6ca013c40858bcedbff0708359eb6d80a171c3ae2184a595f738798baf40f438393bddc091d2e778dd200000000000000000000000000
# ║  0000000000000000000000070b13191e272d33
# ╚═══ 1 ═══╝
