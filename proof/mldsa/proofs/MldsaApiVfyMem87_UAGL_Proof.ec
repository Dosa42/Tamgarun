(*
UAGL ─ MldsaApiVfyMem87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported verification functions of ML-DSA-87: memory *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import MldsaVfySpec_UAGL_Proof MldsaVfyMem_UAGL_Proof MldsaVfy87_UAGL_Proof Mldsa87Vf_UAGL.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External
  MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof MldsaApiSign87_UAGL_Proof.

(* sig and pk for a function whose stack range is F bytes: 1456 bytes of it
   are those of _mldsa87_verify_core                                         *)
op [opaque] avgeo (sig pk z F : int) = z < 18446744073709551616 /\ 1456 <= F <= z /\ vggeo_87 sig pk (z - (F - 1456)) /\
  bA_87 + 163888 <= 18446744073709551616 /\ disjN bA_87 163888 bV_87 108800 /\ disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 pk 2592 /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F bV_87 108800 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F pk 2592.

lemma avgeoP sig pk z F : avgeo sig pk z F =>
  z < 18446744073709551616 /\ 1456 <= F <= z /\ 0 <= bA_87 /\ bA_87 + 163888 <= 18446744073709551616 /\
  0 <= bV_87 /\ bV_87 + 108800 <= 18446744073709551616 /\ disjN bA_87 163888 bV_87 108800 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= pk /\ pk + 2592 <= 18446744073709551616 /\
  disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 pk 2592 /\ disjN bV_87 108800 sig 4627 /\ disjN bV_87 108800 pk 2592 /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F bV_87 108800 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F pk 2592.
proof.
rewrite /avgeo /vggeo_87 => -[#] h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13.
have := vgeoP_87 _ _ _ _ h5; have : 0 <= bA_87 by rewrite /bA_87; smt(W64.to_uint_cmp).
smt().
qed.

(* the objects of the hash functions, the objects of the verification and the
   stack change                                                              *)
op [opaque] keepV (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (bV_87, 108800); (z - F, F)].

lemma keepV_refl m z F : keepV m m z F.
proof. by rewrite /keepV. qed.

lemma outsV z F y : outs [(bA_87, 163888); (bV_87, 108800); (z - F, F)] y <=>
  !(bA_87 <= y < bA_87 + 163888) /\ !(bV_87 <= y < bV_87 + 108800) /\ !(z - F <= y < z).
proof. by rewrite /outs /=; have -> : z - F + F = z by ring. qed.

(* a byte string that the function reads                                     *)
op [opaque] inpV (p n z F : int) = inp p n z F /\ disjN bV_87 108800 p n.

lemma inpV1 p n z F : inpV p n z F => inp p n z F.
proof. by rewrite /inpV. qed.

lemma keepV_bytes m0 m z F p n : inpV p n z F => keepV m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inpV /inp /keepV => -[#] h1 h2 h3 h4 h5 h6 h7 h8; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h8 // outsV /#.
qed.

lemma inpV_pk sig pk z F : avgeo sig pk z F => inpV pk 2592 z F /\ inpV sig 4627 z F.
proof. by move=> h; have := avgeoP _ _ _ _ h; rewrite /inpV /inp; smt(). qed.

lemma ldrsw_vrc k s u : u_ldrsw (W64.of_int (vrc_87 k s u)) = W64.of_int (vrc_87 k s u).
proof. by apply ldrsw_small; rewrite /vrc_87; smt(). qed.

(* the core relative to the memory m0 before the call                        *)
phoare vcore_fr (_sig _pk _sp : W64.t) (z F : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa87Vf.f__mldsa87_verify_core :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_pk = _pk /\ UStack.v_sp = _sp /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) z F /\ to_uint _sp = z - (F - 1456) /\ keepV m0 Glob.mem z F /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes Glob.mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u
    ==>
    res = W64.of_int (vrc_87 k s u) /\ keepV m0 Glob.mem z F /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mldsa87_verify_core _sig _pk _sp k s u m1).
auto => &hr [#] -> -> -> -> -> hs hg hz hk h1 h2 h3 /=; rewrite hs h3 /=.
have hF : 1456 <= F by have := avgeoP _ _ _ _ hg.
have [i1 i2] := inpV_pk _ _ _ _ hg.
have e1 := keepV_bytes m0 Glob.mem{hr} z F _ _ i1 hk; have e2 := keepV_bytes m0 Glob.mem{hr} z F _ _ i2 hk.
rewrite e1 e2 h1 h2 /=; split; first by rewrite hz; move: hg; rewrite /avgeo.
move=> _ rr mem safe sp' [#] -> hf -> -> /=.
move: hk; rewrite /keepV => hk x hx; have := hx; rewrite outsV => hy.
by rewrite hf 1:/outs /= 1:hz 1:/# hk.
qed.

lemma keepV_fr2 m0 m m' z F : keepV m0 m z F => fr2 m m' (bV_87 + 106560) 64 G_mu 352 => keepV m0 m' z F.
proof.
rewrite /keepV /fr2 => h1 h2 y hy; have := hy; rewrite outsV => hz.
by rewrite h2 1,2:/# h1.
qed.

phoare muV_fr (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (lh lc ld : W8.t list) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\ mu_in (to_uint _o) 64 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ to_uint _o = bV_87 + 106560 /\
    keepV m0 Glob.mem z F /\ bytes Glob.mem (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr /\
    bytes Glob.mem (to_uint _h) nh = lh /\ bytes Glob.mem (to_uint _c) nc = lc /\ bytes Glob.mem (to_uint _d) nd = ld
    ==>
    bytes Glob.mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr (lh ++ lc ++ ld)) /\
    keepV m0 Glob.mem z F /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mu_ph _o _t _h _c _d nh nc nd tr m1).
auto => &hr [#] 8!-> -> hs hG h0 h1 h2 h3 h4 ho hk h5 h6 h7 h8 /=; rewrite hs h0 h1 h2 h3 h4 h5 hG /=.
move=> mem safe [#] h9 hf -> /=; rewrite -ho h9 h6 h7 h8 /=.
by apply (keepV_fr2 m0 Glob.mem{hr}) => //; rewrite -ho.
qed.

lemma av_mu : bV_87 + 108800 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) = bV_87 + 106560.
proof. by move=> h; have h0 := W64.to_uint_cmp a__vfy_A; rewrite lea80 /Mldsa87Api_UAGL.a__vfy_mu at_of // /bV_87 /#. qed.

lemma av_tr : bV_87 + 108800 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) = bV_87 + 106496.
proof. by move=> h; have h0 := W64.to_uint_cmp a__vfy_A; rewrite lea80 /Mldsa87Api_UAGL.a__vfy_tr at_of // /bV_87 /#. qed.

(* tr = H(pk, 64) in _vfy_tr; the 75 bytes h of _dsa_ph do not change         *)
phoare vtr_fr (_o _i _sp : W64.t) (sig z F : int) (k : MLDSA87.BytesPK.t) (h : W8.t list) (m0 : global_mem_t) :
  [ USponge.f_shake256 :
    v_out = _o /\ v_outlen = W64.of_int 64 /\ v_in = _i /\ v_inlen = W64.of_int 2592 /\ UGhost.safe /\ UStack.v_sp = _sp /\
    avgeo sig (to_uint _i) z F /\ to_uint _sp = z - (F - 1456) /\ to_uint _o = bV_87 + 106496 /\ keepV m0 Glob.mem z F /\
    bytes m0 (to_uint _i) 2592 = MLDSA87.BytesPK.to_list k /\ bytes Glob.mem G_ph 75 = h
    ==>
    bytes Glob.mem (bV_87 + 106496) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_tr k) /\ keepV m0 Glob.mem z F /\
    bytes Glob.mem G_ph 75 = h /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (shake256_ph _o _i _sp 64 2592 m1).
auto => &hr [#] 5!-> hs -> hg hz ho hk h1 hh /=; rewrite hs /=.
have [#] *:= avgeoP _ _ _ _ hg.
have [i1 _] := inpV_pk _ _ _ _ hg; have e1 := keepV_bytes m0 Glob.mem{hr} z F _ _ i1 hk.
split; first by rewrite ho hz; smt().
move=> _ mem safe sp' [#] h2 hf -> -> /=.
move: h2; rewrite -!/(bytes _ _ _) => h2.
split; first by rewrite -ho h2 e1 h1 /MLDSA87.H_tr MLDSA87.Bytes64.of_listK // size_SHAKE256.
split.
+ move: hk; rewrite /keepV => hk x hx; have := hx; rewrite outsV => hy.
  by rewrite hf 1:ho 1:/# 1:hz 1:/# hk.
rewrite -hh; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hf ?ho ?hz //; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiVfyMem87_UAGL_Proof.ec ◇
║  kapsam ─ 8625 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0d3642de9e2d157f8af8afd9d52ee6203f0ce8ccfd40c773e1a629653f152d43b3077aef95771c49c05436ae8b94b9b632252530f82827b9ee34db7e41fee006
║
║  c9b0a38fa4560a152980a96b46103a7efb572c82df02ec2133ea20cb4a2bd57c64e902b8f7c0e0fea37730c8d9f57aa6e05b90807a6c893f5f27bc8e3046b728
║  923b8f752a49a0e9622973f01972463eed9e036b9f4c414a8629c4e40dabb098100a17813224b2de7c5ee33779b8bcf5a874bfd3f5d17bbfd21154a025fb9c9f
║  6a821f6aa437eb6ed4059f39150a576667ae14747be92106fedc99a0296141a642a74242c04bda2a2f03898984f87ae4c50e7442bf9d2a76b8a53144df25acc6
║  4a945fcdb7af625569f29236d57c6c553568fc173a3c80ce7b13995cf4df05df67f20bb1158a971dc4dda824155fbb8edff4732cdf2d2231904f4e66d7ede5af
║  81a4d5ad381a788d0f0b1cecc9bc3eb0d0ff9ee75f3d6591dd9074b05edf24397938f7e821c4e611522594caf4365fe392c4beffb13c8e2489585e63af2fc269
║  1a53b6de0d460e9dda4690658094bfe38e72d0a643df7958e4d06c175a1cf2abf5ad4c07bd6fcc3648a1ceee46206d7a63e4ed178f3134dc203fabdf7f7bca69
║  6d521e01649ba0f554ce85b690316616b4223289e853a08d1ec858ebf54168f1dc31aa03a5870da433cc6ddc428b38b0723a1f821c1652317edc833d1aa96df8
║  0711d39d632869d7bd2650344ad7b131f2ac91412949d70e5b7855f68cface376558932e56e19f9cbc07af2923eb9d8ec1100f61f69f5c4f420df2593368c6b7
║  124ab984b49abade7bdbff2e3fe49163b5d72e3d648f9520efe621f4b15977f98f1c57200200e68af06a35bf284632fe10cc1951cea1a925f6d9d9c5cd539b0c
║  f9b3897d6c67f952f4932e09010a7f03b5a42e3381ae12126342ae1647b70ff67505f1a4ee896a6083174a10c5bd9f43d78b675b09c10fc8388df7c831d7f03d
║  63d11c3137b110632491193fc2a80fcb28daf9f20a080296a9f2c9793468cfaf0489655c5fefb79201269f30ad7b6e1e207854f6f23a7f298146791340a5bcb7
║  ad926a7f58920d72639e3f5d570b856a2bdf77b73f1fdf590f503c3900cedf1df3f15abadd145b9775350d0139be6ccafb5db70de204f9c2b5edecdc49b92d83
║  06a08208c41654bc945de868cf94e2d940d18d0248b5e0f6d7a14d709ba9560da5baf5edc8fb668ebb98bfcc592e3ff15fa9bf6ffd733fe2b42a3affca76f5dc
║  493f02997e684dad885ddece85b894d25736307a779bbb8c21e71adc051864f57117203c60581fc3aff5fbdfb75f843076b227c0e1328f190fb697d751459ad5
║  1c833d3dd7c6541a5fde8826cf3dc4418b656f15586b2abc6c8a40bb87cfab98bfca9669285fecf531d0d45cc52d896a8b91cc2470eb1d55077567a81b8851cf
║  15af472b82aa4c721b06a12ff2a03fcbc745258e1985a3dd7c109e8fcb374c86ec701625de7220ffea0dbaef95a30696bdd3d739a63ea8e9d5206fd3a4b78c43
║  175098cc43272f30b2fe7d34f9883ed9379cef62bc9aa07d1eb3420b8742128067564862917d250fff272ef46f4034311c1f2c5bb46a052147b24d8a50b58e05
║  a4114439fb452268158524d6fa1d31f254f7d6da58f8f65225fc85fe3b9eba43bfac17ee92b358ae6afe491d9832c68206f76ed50d3bb2a3a3a3ce8ae8b32d92
║  15a763aa0ac30edacf077e7c78ac4edb69c012bd0c31d24990e1e4da9aabacc9b8dbbe76d52701e8effe8a31ee168831c566cbb437e3e1016af1a63cfd2f8b8d
║  022ce4dcf1141c7b7c87d430f09ddf33c1cc21776601990990299b8ec6e8d6bdb3ab00772b8e7b7d8857023d7dc5ab837d6ebfcad90e9d55ee040a94d0aa49bd
║  752fa77637069c937fd7aaa84cf52cca0b5246754bdb3c9f088ae9e6fb7b8b42963191dfd9289e6191e3d2c5cc1d89dfd0a3085a2764b9dbefd17feae8250d83
║  50ac95d1c18cc06031e077399d691e319a5facc52d9629a21b29695cc70ce5ed1b659530b2bae5c58d0d1ff994a84ad1102e77cf0bcd0add97d021b333befa2f
║  ddf39df216abb60384a9ec686b2c911c640c8ffa01bbcd2b38fb871195180e89725f7e27e0ac8784296392e6838c839dc4c249f14581e43fe66fadfa69d0d828
║  65f2d1457c445207ba9458a6c0949a44e8bc37850df4c5b3d4f62efc9ac1cb12fa0c1d95d8b6c72ca59b8ffdccba9f1e79a9a0b6675ea2c6d14d1f5568f6b110
║  7da243907a95aeb4e00070840521199597dd15c7fc4b07d6d4ee3a0965e8d9bf64f46dfef3d02b38c8366f73792c6318f1f541028b2a75496f15bd6fa2513e44
║  007a67d2176f00c3b2d171d6fc2f6902044eb675afe68fa1381c57b96c929438fa85a3c2d1e3c0e1b613f3c18298a0b2fa842ac236febe8a74a9311468fe5bc1
║  56a972ba345820a33bad3ff600771d15b1b0a4f0b0ed6eafab13c01f4183c4a4f767fbb94b703eb838c14b57de3e9f210c104f2a5bb5852faec2e875456fbec3
║  b2b715db78a215882fb4172bced717fcc12edc53087ee4474394a80cfa68ae76204bd545b02d3e208bc409feebf87269a9084a0b0a779bf7d4d542ed21439db9
║  e8e11afdb6fd791ad65dd3f8da3faf8c0b5ec481d97537565d9329079dd0a7ef55f940f5973ac516ee61f99f3022cbb0a73edc624dc29e1bbdc3ba64ec4a45bf
║  ff305156c913b5be12d49e03e12143092c275a760fdad428b238283e3afb94e3f50303e4022fb8033b388f953240a895213292642e1085b8c02e23a398ff9594
║  28ab52b41191dc7088badbcb1aa0bf122b09ec8ce26b0df512d35bde371bafc7b9ac9973f52fb7e3bf388d167fb043bc2d98dfd7d68f5c239b62f2d83f4f8f00
║  d4bf360963cebab03a27d2e6eb3bbe0df907ac2506d7e3934af7c108945f7e5c2c04ddbd5a434eb51fe3bb1799377da9ddd1b1854ffcdcc32d6766fe4b505cd1
║  7a11af91ea58d1c870b8c6ee65b915e0c891d128efcf9d96e1be764fcd763ae02582f1cb82a63c5d5662b5753272f97e28d42eed784aeeba25febd049e0a8e9b
║  c984cd9f8d4ebb307b27978b6fe39a0ec919cafc7558b49cf95d92f712ebbb6bddd0094710ca5687107ef336e18966446f28380e976a93be6204177e06e38f29
║  9077371ceeb8e3d14059cbf6930a4cc049512147fcbf299cba58be3f85fcdcf6e24ddaed577da8fe6b2a0e797f39b06ed39347546232ad52765182fe8d8a2476
║  07bf4ac50d407fcfe6136b6f0c33269948741eef1167cb6acc451113f850a8aad81d32d2450e7722118500483a231f97d1f863f165739573a0edcf97bacdd2fb
║  fa5d70eefde4499d2f9ed6c33f00ff2440e0f4fd250be38a25187595237db89ee1556643ec3c235f70a86083d33cdff7d6b10205e3a3e674259c6d6d8bfcc6d8
║  18b64d6489702f12961b943e00676cb19a4c3dacba980b22f88190a4929d9a866f3680b9964c62b1d07a71df2453d24edba73b12f237d0e73cd987198fd99afa
║  215f214e4bf34dfaf132175ef04ad07781ebf4ff4f35c7c2e9e4b00260e5ff9a0ce554fa7d4614cfa124f56bad048bdf900984826eb5211e2452cf36dbd2beb7
║  9b2810a26f613d9b0af1299a36b58b815fdfd18e2f995207d772d55a23f75c7a1bec08d1e8f2406581776aef71dc42a424fdc54bcce5a61ad70d2ffce1f17a02
║  3511b664e2ebf98c4885ec13fe685c56c58e6b1280b4dc43202e1bdceff4bf367eecb73d8e248db22c1d27e8e818f279db83ff1866ec9c709526df2d16a69aee
║  47fbc555e6607b6c070a0ed047bde8089e6b53d8ed7a308ecbe5a932180e00ca62d96eb40e5e08cbabc6657d4792ae809dc1ec4411379a32dae252f39a1557c9
║  39c70bb417df19185e29bbfe591709b8aa9ced4cb1c38be50282b34677390084b9e1a0ccce293cfa57fd8152f452e2aab47d23ef926b54ee7ff305fde9398878
║  25df2fe902b3b33a034bc6c42c591e20dfba7eb24b158f5e635cf4018da6e19ef80b3202250163ed9ea85592be10c93e55342cff3ce39e424dc82041a7ccc6dc
║  f3eeab6851a91f66a2cf2bdcad4ec906b174898a7dcd39f57257941d0551edb06d0ca168692ce25bf755bf95b214f41b13315cef921329cbd28c4b08e4b4a956
║  43647694a3856b5ff854b833f6bb97d123f781349aa29e03d6c2b39d17b1b952b8e3767cd6a1ee39d7a710b8397cc3a262e41513ca3c45c19ec00befb4332ac1
║  494cebd2ae359f7cad57797d4e10334b48b63ba39e492fcc87d28c67950cb3d20becf3738eaab5ec1a4718b89f934495d4f3c1f082053d159b483868e77f1856
║  87260b7d8b1eb1bc537be843c5f477ae5a15deceae5102039ce92d88d755e76bb07d294243d27b13f541b8ad3665474f85059565088ba9a2004d6f3638bf0664
║  ade943c47078b994cc452b9fb85e0995319d5cfd636f005738c0d5f2eb70a35ace6a5fa90bbfd8034fc3eea8a2151526b47539e691fcedbd70b3b8249ebd4140
║  5a22a1c43519e25fa1b955cb1af59f0aaab275002c94687c5ef014a823f0b2bc032adb8fbc43f7d54b65a187c258b0fb714097536d31ea8b4d14ff4e2cc1991e
║  21d4136249211b48be909639cd571408acd5b952d32be36ac2fb2ec4b1ae35b1fe5f80f3af6ca47d412428780c33483d535182c8ae2a4a5671259e649bb185c5
║  71e65d3e2e7216b83007bf140864f5fa2ff8734c9e4fd484a30020d837556d9eaeef05c4f1cd194d47143ef4b9c6585431f44b1641bf79ab83448559e1be11a4
║  7ad5c2cf830537dacbac6ab956c5852506b1f752ad4a0fce3af3a7023b057e3dc67161551fbdabbfdff21c042b500021cedcd3545152dc037eb72a5b5de1be5d
║  058c8ce33d160b3f0612bbc0eae5b7e7768691ba4bd5ce79fc923a36f68b7f236be69791ba1a253a60392802bfa755bcc6ccf169732f4596f3c635fb877876e5
║  3ef4e2517161c3d25f7e6ee86f5afee80986497d839bc2503d59aeff9511324d52fba0a70eddc90362b1f6f125e6718a3a3a9a26504ba0246d6b70dfb5b1847f
║  e4cc9a2e5f2ea9ddcbb801ba7c9cb3bbc19976cafb276b2ddb4959e929f35acb562fe92a0708219b43e43aa6746279b0000c4791194d461654a8ce704b41d8c5
║  ed089da39daca35b4fd3bace26b0759fb2617bed14fb40bc12e8ad5fbe2c61f83537bf135f7bc988890d3c2708328b31c41953fcd9533e44518987eec3321d7a
║  1a93f0cde0a1a8773a95c301933ff2c86aab4f9e5b655d4251927cfe3dcad79f746653cdf890829d86626766f9975122306f97b7848827339a2c8a2b34e6b15e
║  8f882eba42a87c2fd3f629d430c8dd47f21c43a7cde2e9b7b6c9193033818641447bcde03a75ee28bc970d6cc9ecfa8bad7d261ca28ac5faf71b0dece78dda99
║  ebede6d62293a73b542a1de5c440bb7e83746bd4c105c8263ce8486463ce9c40029cb75f16a245fbc6be4c68dd9fe885621a37a5794e2ce04769d107b66d8353
║  751c268bdab475f0dfc04d1cfd33dcde61da9f98ccd8e945c45ac7f5e7da09eafaa8d7270c5cf48739b25a8d066c41c2cd73a2aeb0ee95b92f815a5f03415fe8
║  10ed430c001eeafc93c2318c1073924e23495daac6f4415d5a7d6112f3b90ff08b862a4952a2f96e01946f4477b4859e5096d86ac243b27ffe37036b1ba3fb88
║  4a9de04f6731e2e37ea2c8431ae10148f805a6392efc39bffb68b5e870c48781152d048a219b90d44340fcc1cbee71fcecd4950a97a228a0acee3f0ffd1bf782
║  f7c132892a81d06ac888609203358f701f287605e3880d77d4da18ab5544ac82a983584b9d35ff49c4e92f4a7b64b6d4d458fe62793ae373d1933eccd0bc3b68
║  87f6df85037cf06220edc922e730e12a4ba8857206138b4d587ae18b8621fb45c3200624a4436c4b286754ac6697ec30638aecf8a40b533d60f46a2f540685cb
║  c15546b71457ff5e21a62bd36379ccb2d8badb818683992cd49825eba6d35720e3c93d24987c559ca170efaecc7624e4d792d8739d777d295b4fc5723da69a93
║  35f0e3d9aed07a0f1d124d81aab901b7a4053e18c84441be50f16cd4bfb9fc13a45a64546dfaf51153ac7f10a95ee8b54451eb5ff63e285e631eb14906149c8f
║  ac7aab15ec3db9bba4a220e61ca58d1c97ed67ab3afd5e4f6f7e19a4d1741eb1b127acd67af57e787e148a13cefdceb9390b1cb2041cabb5cdaa5fc6e899f24d
║  2fcd666024fd10abc3d41929cb3df7252f2c4afd95d013083283eb01876472086309ef7c3e5943bec527c87f5208cda746ce98d6423e996f9eb9a053b67d5c70
║  d0bb8370d30f754083baf52d37aeea24aac6c72ec3c70937df0bd79fd86ba0f64aa0fcb84894d46f2e3308a6067e29a66b5e97fb7dca41211f30a4195ed9cfc1
║  752383c8f1885c3091c068d7a5e99f726e250f1ba6c730339a46acf7223a2c4e65aa7b2ed96ae02c1982424a219030dd3fc6f0a99ede955ee4f4d5052ed7c773
║  578dcae1f6525677869093e32f8a95a8bec9f10d1526517a2b2d313a9a9fc0cb0d32565872b9c7def2f8284385a0fe0d27465d6882a1daeb0000000000000000
║  0000000000000000000000050c1318202a2f38
╚═══ 1 ═══╝
*)
