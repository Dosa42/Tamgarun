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
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  4f6d8c353e2519a23a7e33a463bb7adf1bd0a16caa02b86dffd3e7673437bf3e1cf26ecca942fd67f9958067ae4e1fda389b13599aa02f36d69c11f11102ec05
# ║
# ║  a1681cc6f67e7e6a66362e50e1685fdfae3e198ba410d513dd8e22ace0b25d29dea3520b09e6104b00287b4cf82e6a8b5df971dec43563a293a3bd0c4fbf2914
# ║  becc7266e1d8f6d1a7ce0eb412c39e5906f2e2e83c0b8bee410061498f2b5f9e3fb12061a6ae51054da785fe6361bb9814765bee24f37081deda5dd3e7bdce90
# ║  654756b5638686907a93576a6ffc5aa0d04454a6270f774ab220af8c9cf2c3a772ad506500fd74793fb330dbcc83e08b66779ffa31674b5f0ed2fcdaf8f34ce4
# ║  f8d27ec0b088283fda326d90148b4129ecfa82805063bc558803437dd8ead8972dd7208bc46a9347265b3d45dead1aca80d8ded723e37e9aa4133e64a8c2309a
# ║  fa7e619a65e45ec473bc958c2190da7d99a5fd11f4c23784c484b4908664575262fbb63fe8f3d0545c2d0c5f94d930f1325e91172fd4155c98744c71f149d4d3
# ║  90afc24b6580b6385f4cc36a82b08745388d2bc3a64e9900506a3ac9491a8dc5a82db2bbd82c4d85a1a00b31e17b392f6aebf23056f1adad9dc3a0342862815a
# ║  59c92a4141110fa972e846cd056b058c2314346054933ab677e52bde396d2fd03d4e2a49fcd57db9f5d8588e1a60cf72f6d56c86243f5556d051b856975ffcb9
# ║  952f47401100eb35751a082732b0fcc355c18830291c153ed2e00fa8c80563fec95a20c1b466a8b2f8767732c7290249586b8390ce04f34746d97d4c54c6d2aa
# ║  4fa486d7a1473caa66c462cdf4938db984676d32d0ff7a387d54ffc8a3ea9a87561c308837da4e5edd974caddc8458ce5fd0d4ebfdec5fc803bf8c98ceebc98f
# ║  fbf439b40bcd1ecc7446a23456825cd1ab98525a6c9e20dcaea088811c391e09ef729d3b9c7ce645ef2087cbd877981703655b9fddb193d9c3a934a1c7e1a792
# ║  80dcdd8e112cda6ca097683384b220da2e40c7843d45d78f50935be88895c3e52ff22d6fd0536d260ba29aeb866e2fa2758bc4b061756fbc1ab4095a27bee8e0
# ║  a9453569fa28f0c2798f5f643921611ab19d0cb79d7df3c5e2c8db9a62dc48492d29efa683729f6aeebf61f26b4f70a8aedf93ef116ad174c928957ae458aec5
# ║  f8ad77e5e49d70988c2df8a9726ec08fe7179d6ea4665734b432504e348268769b5b511c1ca491cdfc5f268f7408e63018346f15baf10cd109a2795b8da5567f
# ║  77de9480431d85f6b61d2384a7e5c0c7a3cb13c2feb1d25de3fd3da9544f04b3463c45d3ebabe2239c9d0aae2019edb15051f24f996f61c3897c55bbb7c8271e
# ║  ce39e0c9d6000018e9a4a091ca6a46190f3813bbdd095ec3a97d70d96ab0539c566d1344f984e6fcd132e3f5a405e03f4cc434d669afa1913f4e829a1a71fa1a
# ║  333fd83df547af24278bdf74eafb88fefbae745ec72a1800cf54578e6bb2d82cb03f2b8365fb6fc6132f5be02a1bcb2046cffc1c5b57a35ce604ab8091288073
# ║  7275490c81dde0cf4ab59aa539bf6fe2395e2b1db5ade94c6bb91e615c8aef0a19d05f9f77a0397de1dfcbadb79af49de9e8511d6103735ccb1d1759756b7c58
# ║  5336006989ceb2ef7f45555505eb493760b2eed66a41c6673d8cb7cbfad51595467d3860be2b2f4cbb3bcf6a72447c740a1d3822fab5f5ed97946baa75666527
# ║  be4ca03c257293a02910dd9ffc342b50ab15732c763613002ef9a6e1e101024bb08d91ab70161ede0b4eda565f45dcd9b8d6d53834c35420436bd21b0a89e941
# ║  e5c5ea310c887310dca93e9ece07f2c08e668c0530b9325df09e48a06c9970e2125fd7fe96c177f5546c12c491a28215586f703a3c193b27755ac89d7854d7ee
# ║  99992f48b53f33a729168817163a72836522fcc29ce443e3038c4d491b94d218b9048801aced83a87c77a545f917e6b1531eb324eecfdfd99874aff7dfa2442b
# ║  523abda38759e4fef8e5de3a4bf25ec38672dd37a0a2e961f2fbed3737fabf3e2e8b8de3669627f03b4cd1737ddcc46c258d43b4d049c13fc873109e290f514e
# ║  52dc62b885b3f5c3147c627dd3b56136a53a195302968cc49d2f90de7cae19e4e88ec4fa2c8c7fb9d77833dbb6b4ae939ac7e6369738f4440e38dc77a969aac8
# ║  82b03da120b4ac5cb5bda13521f2c3c722638bd42638f0d23717a5d4e97bb657c5f37dda43373cb84e25eac327726e8469f260c5974aadc4942eea2f25833d30
# ║  4e7d7b3d7e0adfc86f195b66d3c398987cf697bc69e1d2132c92e52391bbbdd0d0b067bbd233fc48e2dae26bc0192212830c340a5331862ae6e3254b28a2b032
# ║  3728ce75c10098e119b101cf6be04ea7c9759d9ecdf485094ef74e1ffbe5cf44074db02827d3cfd717076be1f2186e9bac0f9f7c5b8777113a3bc53d50a6d79f
# ║  143616842895b7b8bb966322354bc068ca06e3c68b3ac464472dc93741be54b07d0f16e25e8010698b72063bd39058560e0533b59d542e6be7797afedde94aba
# ║  2e262ce34345632d6491d8a07ce8c0c5064a95bb9f43d845b84060d16d70395716ec39bef1a23acc344f656a60e4bd1746a83f2a873349a4b3169fa616d4c309
# ║  78549992d34db50d4a2f990f59c954907a4c76900868ae66c8ddd50d726a2132699ce5f8d0bfcdccbfafa605cd44b179622de9aad56b6356600f91f66d2fdbaa
# ║  ef38508bf060052cae28446d45fb384e1b5dfa33c794ed9d0cb059e304eb1df8050717ad8a5b87410f3415158492e0e1c085004a1a3106f7a4806f089509d784
# ║  8f00179b3481abff84732c60f675dca51bfcf3c5696fd77bfd185e2764ea7a404c92723f52e0fc5a386f0943a05f443145b96f65fda812c5cd2408620f3778eb
# ║  30ed7838f6310d98485fe602bed022b56faaf3088fb4ef257a79742b4146b1e3aaf0a59eae5553ec64f3d2da8b271fdbdf22d0847440c087a712c93ac0675d69
# ║  fef4e6816721fba20ff210f277cbda6b90fdac672bc2f8ec4d7e631bf20b07f1134180eb5f477a2f4326a6d1dbb09c3980a96b7398e44e6494a9f1a956ed0e02
# ║  35ef20721886d98e9b232fd82002ef0aeeb81b80446f5c422541a7551f5f82ae5a653ead14842f49b6ce3894102cb38dcf8c038988aa3b5628cde3d6a39cbd79
# ║  52edc0d7489bd62028ef248ed474405ab19f35319ad67c373f2760a9026ff380f23164ea6aac2cbb8ab30a91d9d56e8d044732683cd53566b8ba2c39f6c79004
# ║  70259fc0637a5479e1d260d4ab37505f7c197354057928dd18922a35362caf1a57d4c55d228e712bf86be244de852177968293f60e1080b01d53e2c69ec86d58
# ║  aa2edb80f0e27e776b92f4d7471d363afa0212cb84ba414b31a06859940aab544a1879e598135711169eeb8d618dfe790da827578d5e935007492e2a8486a881
# ║  e5b38fa58bccf0c1926e86b97d457428ac8470bb7302388f9437d683689325b09469299f34234b428fbc6ccc256c83a51457068ae1ed33b59bb5ba361c9446be
# ║  8ba7797b7ef7aa580b5c731b16ff6a936a222048be73f32800bc599d772eb81671c9afddbe01d3ac542314f5d929eaa7c61e264aa52e0cd0b4cb09200ed986d9
# ║  3b0bafdeafeaf629233549ca616f97a10de8823dfc0026844ca11a2c3d27267cb07635a58a60adcf96a01fcd43d5668474f069db0451ed4f720472a954d8a4bc
# ║  9658df3dfb5d548c20d1f5529d689b7aa3e4c880ad3a7de91e19a26bfab32fadc75654c652bc6b2d9d619a9653d984c74555e397f127e84a24b5b634c558cef2
# ║  33d5242965d5633a8fba712cbd9cd2fbc6c9e65ecd7c487b8d3b527b3312189a810f2641890e04e7307fdafaf37ee5e6a52f938e551519628f454e89b8bf27b2
# ║  76235a4d4090fa38d944fbb615e7b247151272e232340a8757aeee468c6e04fbb354584f1e5d1e3a29a98197f848ae6e045f1ee979a3bda330717e948cb3ecd8
# ║  6802a64ca4e8f301dafba490c3a556ee759587f9b4712e86528080d5b3cfc072fe92726feb60a0a24747b7728c7a2d38be720d28d8b71cd40166a3dc4e859ba4
# ║  2da17daa4ed09b5d73acbc1bae20009973c279c0b23c3f2e0b372502fca7c3362e0efee808aa63c8dea5b64e17b8b244f52dbd704d8432bae0410a7737d78088
# ║  0f565a3b5fbe6f0cc0ab9b5c11044c9de8b9c438417e78c64bdd5fce3ce4387aebafe24e8c96ccc9a92cf76283b5e120304fc9bc57ce68ac439d54aa309ab11c
# ║  e4209ba85fa144d61eb3390e7137078edb43f0fa25ff2c0846ebab671531ecc945f3a9c0eae71ef971f39f2df3f8b010fadb32982217cef558c315d6834ad7b3
# ║  c890dd9f6d3af3986fae38b0b2c06919442112a43ca1beec56d96f8cb519a43682025602db6fef2c1edf4e08eefeb72a53ccb0ff385b31e7191e2d41a42e8067
# ║  f7c63feb16c762478f0425c93e80a1488738cfd2da75aaba7c36219e5ad329b33d7bd0cfbe9e9117404aa133cd934d3487127fcd1cb3290674ec02c436948f68
# ║  c0e92e5dac24edda15f57f7a6eb5c6aaf5ed6ffec3d5e613652d81d2819ec51dd529b713e9bedc7abf995a9298bedf12a25305509238ae8660610b47a1b162c6
# ║  eef7a32d11dded0221c3e147fce9196be0c6c125120d88958d88428cd109a5791552fcef82be193f2908b95f55e01753d1905d1ece8ed96f1493c742a521c4e3
# ║  b95f8e050e34870fc6d79d23ad0f31af5a3dc77c9f763e9be61b7e8db3f6168a9ebdb91ecb8714c7e4278a93c02767986075e5eb9ae5712a2c6e524ca4640a26
# ║  c051e61631628a1fdf4d4ec44ca6e2f4e5cd23da4d0f11bf245e31451d7653bd05138d24376f4cd70711c6c27cb2f1f4dd25d1cffbc3d0e23a3324c48af8a86b
# ║  84121bee202b64d5235adf4430e89d334b79cb575241866de50c97edbe9b7e8d5231d8e012d4129fa89bc5c4b76c8cc0132e5be6ae7a6d9325100a5f7c13c21c
# ║  12d5407baf6fa3dc2eaeac24542a83b4161c16920feef436377ed252b40e7249a10a5f8e3be09195a3d9863a057fa25141a0c6a4bb130d6a5b3b792e6285d6c1
# ║  b8ae0a711a237ad1d05d6e7030d7f806f9931f2070fbf972315a767bd43aefb051fe622d53ae776a0ca60dad04a793abedb876da6cda13d3a26116d574880f30
# ║  08468cc9218740b6b59b070a2c4bd358ef6cbd32622e54d84985ffb53a8d96bae2f6b469eb39b0ea45afe0bbadf7ca09eb8c4ebe46113905dc269c147307ce6b
# ║  c245870233f4060da2eba9fb08c1a1ba74bfcf083f19b7aae83176a2cd8f916e798f47503616aa0d686ecfafd40a9327007ec80d57d226896e0d530e9d09a75c
# ║  5b00f907d82d4bbb8af21b0acffddd9037e231287d30875f1d9df9295b282a51d18d3fb97ad66010cbe128dca57e0cfb8040fa1f5c9c0152a23561987b0c454b
# ║  58180312af1b17993aa92a7e00d1decd6330cc00993ad352708569b823b6b949f918a448033fb073743b534b3c21bec08605e0a7af05621baef109ee053f6049
# ║  92d3604afbe8ce22120dcbece490d6ccfd46d868116cd94eece0193a634f5575012f3b0d344846d7ce428a819581b697a6c55337f2b9e2c25e982b45c550d372
# ║  cc9680b4a5b23d77d3cbb44f5ae654bcb4f7807a4851fdbb6ec131e8235db420982860dfdd65f10998bc55c2771267b6cb52bf958ba96f7db1801ba8696a6e98
# ║  e97921aee6e3748e0d69142c1ba0990eddb6151f78cc87f34cad4fd99cb4e9ec9086922719f965809e812ba688e3562a278937272858a03b97b5c0a881180e5c
# ║  c58183b6f3a9097d21010ad13d6bd57c25eb3df7c9490f15f551edf42f36d6b17596aa2a028e090b9825e5951b32eaf43fdf66f2857e2176778cf7ac5f680062
# ║  34cd1634692fd04e84fc6bc189c3e2a94e69cc742b98440be1bb07e855ba2195567d7496c7acd09e262e5f221685a8928a3c268e63c64e2fb84596d6e7e92bfa
# ║  f5b9ca8827168dd65e56617246513f421ff59554774944a84a917e942160b9778bea963a8c926681dc237826a8fb369f9ae35d9612d5b6aa6c19941e1266602e
# ║  4ac79db97fa5a1ad69c87ab48cffaae5496a2cedb358aecc31d16659ff5c83de227e5ecb458c98ff7b3b005b905386a1c60761682e7234d3cf3adadb2b3ad1c6
# ║  26e719f960386031b5c3e355012ff03a853da5fa81cc5bff588438672dd6da32d1b9d56191df0b965188edc5a431315921408f9ef8cedff26d80ded5f961dc78
# ║  fde7b1294d78b55046d3346af0a88b4ce42b7df63dbb44f5235755fa5998f0f35f19fe1d218131eeef8f7224fd02897ecfceef0b613d48604d560f3eb1113523
# ║  cc7f4127a68b822b730b9a00c5182202c55b355c50632c1b5afd6343d49a17f3d17088b747f02db4c126c3d3523848cebb68a743a592f6eacea2c7a22fbae461
# ║  420a479ecfeccae5810a132cbac3bedd06ac0d892f72051fd3e36e1502ef66e18bd26e58e5435fc156efcca67538fb518ac2292102962cd18a7b801dce6adbcf
# ║  cbd8f6121a384577a456829ec9153c535e84444789b8bbe0fb0a147f80889b9dc6d416b8c4d100024e6f788eabb9ceedfa000000000000000000000000000000
# ║  000000000000000000000003090d1219222631
# ╚═══ 1 ═══╝
