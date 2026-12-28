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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  25fe3fa1ab4c7b2ff8cb3c4d66982e3582e6e4ba81566ca0c8e0a9cc5c9d34bce2c837ba180792dd0b8c256eec1ada5d9bd231510af1ef9479e266db7e9d1305
║
║  ec3b9c2c6c91d9d88347704613ec7a8693d32b8aec6edbd62ecb799810620b2926500f78f4b0ead0567aaf6fff5f37a01359263b6e95a89fd04922506e1c8d7e
║  d6936357124e8f3dce9c791f4ff090e5773815c65d9e688b567aeeb249ff6c634aca1550967c3972388b53674816f7122ec04c3fd956819806ee94c53cb15f55
║  1fd16bda03827aeecbbb316decb5cdf0f23cbc81c940a4a06cd8ac1b4a75d9f97e6129fddeeaa994491936f2e651f7966c46408b7b494452655afaf60f7330d0
║  2d1e6164079a87dad66c4841b97dda74b9fffb8f691abd92f6d458e49b811f2c7e88a1fb54d5f0372149ec4bb256b03f1a18ce5fe5a41819c66435e069378230
║  0ef030fa82a3e31fea673d4e2b919753a1755455a130e4d6c8e9acb0ea784080732aa2ab1785ace095352456c885118653ae0af81b29ee715df64526116c9d7b
║  b167bba1d45bd19ab332da1360851433d8d5f09373351cb2a94fc44aeca1dab24c85aecfea800577719a802844f59c112c4450cca67faa4bcc51a461e26c5b35
║  53c7323e474330d5acfaeb10935f2296701f3c3ad409c196110680ed32f81a4048f12645eb7182d819158b9709f8d90b57e31684ed94c479ab16de0f64f409da
║  a08639a716f46b0b94e685b49a7881afb5e68a2c91e5000ecab9b46af3f97620e62235080ed205f20fa694ab1e268888a6ed32907208e8133eccda2bb84c3ecb
║  fe7659802d3114e589b8f1882f7d48eb7cf7972c479e3b7760369a0ea07bb52b6058abf6ffecd19de51df0c0a7796f86ad25161b2f26f65c3c1bdc2fe46b197c
║  665c8931ea7fdbf26e29923401f47d6d2e727156358b0c8e855b3b358abd33546ca5a7fccf013930a04ae1009a0fe0ac52311f33b90a2bb47077b41081c138cd
║  e0728dc8bf5d46170506f637e52cac1a39da2da8e775d104c38a6a71747f7f23859a762da9bc72485f8e91589010e07154c3320cf34a930592fb470aa5bed551
║  1f75de8b8fdacf49ac0c25bc255df07c5e63c12e7fa08f36d70dc4b95b0230d7d8209d6bc47256e893358ca08c438e8c5a7ae7fa5c8ef1353e0bee0032b99039
║  a6583d1d2b96ce51ae1af9c030ad6a8e8263db70676828e11e171860f05b0e9d4c5958af60d3206c3dfdfe8df336c4893af4309816b65a5dffb9df5ef4228f33
║  463f89483c83dcd4c54b2d3fb9d41547e582c5a092b72fd5bd751b4cc4ba79163b7d13a189c7bcab78338b7ad6e7816ec7e394c5c3588ad4bff67825127460ac
║  93d94325799669b8fe68665f4966552713a08f19548f4065bae5804f15f6bc23c4bfd18541e41720b1b0561a00aec7efaee27b0b99e26a22da0f0079d7c59166
║  e0d41ed92c4eb006a24930e020f5cfba459fd04563250d47d1be180b024c6c87611fb02d566cbc10769d44393da02a2533a7ea19aaf1f0288fd971f129b67fa4
║  7b826ac2a4a66fb1aad08a08a47394afc65506daa604a55145cd291b529c2acfa8202244172ea44d40b515bb7b5525c6ff28c2dd2fad003ca5a52e56592b75ba
║  1a053f923c3d49abe110351a8ca9867d62a86da76f5ac0d72c46f207d8b6b26e1078d538c735505d94051a0001e9f91c6ef1962f7148850644c46cba09253ba2
║  6619169ec1ca7fd3e60d266c9770086dd94b6811e3ab14d1c83f909fd10a647974a560d16cc6f17fea20d77e55a2325406b1aaf4276c1757882375aed3c98cef
║  78bbab0d9b62581677aa8577244277df555f0a1eacb4931e26094bfb238f64a3d4792a003c6ac07b296e28d2101e5bf1eead9f2c2c77d3041a0d20b3e0a93deb
║  aa8d1fe59c50c43608b43df22aa9715906cd4a190fd1ce0c11d4c1c179cc443e9f392d9a3e2fe8211ba63a1af66bac3e8e2a9b45b34a05098bb71b0b3c39bb02
║  3abdc777bb6ba62cb9440bb1a0735a01f32c67f824348a2a49d40b1cd3d8dbc677bc3a596f72a70d87c1da2772b7b17a85ed737fa3fab8b512c40c843f6ae900
║  3298de5cdb41e5d42e4b1d8ac702e66e096a3323ae111ccfe2ed7c873b222f0b5d30e8182d81c4534ce351866392c8e2b0616c02fba38007b9e511bf46f66c30
║  a1194e6c58bd52d3866986733e1d616dd65ee02f200ae7f5b7343d3348e17ed2646ac19c27ac5d8392b49440b5bf762f4c790ecdac7429b390743b53c80b2a57
║  8d435fd22fa2779ad08eeec3371160ca7a9d7372e6e0c2402b811fff397085f5577621a47a557489cbdfb8afcccb2b1f999ba8017417e95fb656922cc4d8aed7
║  0ffded7f1318ae179a685f8fd6ea068b14c5a031251abfa0b82f62c5d24e46451986510797782a29bd087096baaa77161e15060e0c1d94cc0e9b7f99e8418ca2
║  c405655bd7cc7527aa98a81512835ff5ba0e07b95a1883003b98e2ca3d8d156d042b4247bf350cd70b8579abfb3c8073e0ca46eaec4e1bd09c7c70fc153a034d
║  fa102072bef729cd21e5ac693a1a031eec8363c36225616d5299ea71939b0a8e7443df17517f85e294dfd0a7fab3f8b64a6b674ddfc4590a10d3acdc76aa62bb
║  1cfd074220dbf2df4105d7be308dae7c46ef42d0a5bb475e4e756a82b3d39b6c05950819a6438bdbbe98f8f6913220b08cfa8185308e70cce7c07330a68dad1c
║  0dd87b63c364391d218164202f9095296c6fdb4bc05af1edc8d490e2513ea91f28e58bfbd53045b5d69941780bec68101f0a96ec871081201372c7a044799ede
║  604f5c21538adc76fa83c8b67f4fffe97351dfc40f010299c877d792403001cc068d3a19138e795cb7c33078a7e36d65f4ac2d6cda4fa6d001ebc0daf1c546a7
║  54790e9d48cbad60d634ef745986cf084e8ed359f27163e8f20651b7d5e048b34719b040519d7ea67bc1fdc84b3220838b2df0ada532f4201a458e909ab8cf48
║  4d7a815d128bb76bff15e2ec130429b8ad0f1fe85eccb1ec9dfcefd25fa9a4768c5a8b0ca2d491ca34442020b330b42de4c103050c708403b85ae6bd48cf289f
║  4cf58961752b05719b5fc973054a3647405b6a37174b57f5b7d054933a0927cd018ebb806a2f9dc42190394e6b175af5e32813fdb015bf49e5c5bd7bffc61dfb
║  2a9aa666f425fa554d0c6ea8b802600ceef1cf97d6bc351676684d655ecaee59e64669c0385aaae3a21e378cbfbf4a72ce78ffba3596a43499b23858d69a6338
║  147e44de69a19e665969ba4dc6beac1ed024b19c2ab8999b204599ee31d428ec97ee1b5a991352aa4e554e24fd7da623d2c8d1f9f86ec20ada18d9f78b5fefed
║  75ede4e009464e764e41715ae765a8ef60457b4dc60e3c19416bc62602b08f797b746e9d616e03c03ab932340e0384d81a7c6b2345ce3b3491fd720932a5f027
║  2fee759cb6158b936bebc5230dd4e1fe90fee7094e1286e49a04af7bcd4ac1d8f77186753e7c03dd5df1925d29c7d23bca2b71b6aa5ee35a8f235d1a8bd3027f
║  b862d9175d40a84e2a02d852a542edf746bf34c6a3f9980b77ac3ab18150d0a7cb295c073a9857a1296c0e53483ec64542e23d8ebe3cf71c2f3f55be78bc8c79
║  b6711d3d1dd88cb08ceea5d52409cf84f88d1643b4e748e4a416133e88c52965f69015630bf39668e0742c6b45b1932d83c2d50dd4f730fe3cf24bb0ff18c6c9
║  dde6ca7e4ea39ef721a2af646d4ba225e0ac5866a4a91bbc32723be91b1689bd59d954952cfa84a975b4a3fdc6a4a1110ba8f3f8e9f9498d8d893bfb97e373cf
║  50a18a882ddeec5842c982e3cde116803dc40f6956ec1da7aaaaf7cda22ed653e89e1f8f1ff329810e87ea54e4c508c0b2be46ac6571585da235e4ac43a8ba70
║  1b069a16923bd5adfd2fc698a31485dc904d75cbfb179a06fb6cf8de6189b877a26862f9e65aff8a0095f016bffb92bb7efdc80180b7d9350ed0d136df839c3f
║  599dcb8549eaca946cf9af3e0f6bcb78e87a4918696f7506b7960c7208a6df9b5c303c1a3c1aa276d8dc9a5520fa03aec86cadf9971cc45f1d6b44580438db99
║  105fa53426bd17d49da8024f6b9ae7a4d076e2e721e940a9a6d05e2b29dcaa382b1f38b66c4154b0824ef0be8273a7da3660c6e334e0b5590a6b064882ebc6ec
║  f1e283c691ff80ddf5aa9e71f7d366e575a98b74048f9e96e2acfeb7728828b17ccb223da78d7f2e45d954600c8f6ab217e14589e91496809f65753662b425c2
║  ec87dad84afb241261f01a59fda541d6c0e2b2c5207f32eda16f978085932188570b5ae6207130b9c5b8ec2023b8403d313c827e025d47b8e6e5e71c49909dc8
║  ee4796899467634bc32cfeebd567eb92211802c626dec17dc269c0aaff5115f14df5abc4c251924aa01c0a03fd7597f22795a834840f1f16c4dbfe9cc963a034
║  a524e5985ee184619565d1502327d8b6bbcee4e37af7a2228b182aeed350279eb90490be367b5e9b6f3200b5c50a7dbe5ebf3aa931ff694097f92603c1609190
║  07ba2df712f74f4c0ef3332428ada474639b432cdd9724bed4a033a4ad051a877bf10e1470f139d56a489e981ddea05d57f17788c898a0dc958dc81dca736c4c
║  a3c043aa5ec7caf4aa5e82c9815f7b6395b92012c4827011e7b1ad50b9db72849142050d18c8141bef7357ba23aef420c9433d6e3a718176b01fbb384b39698e
║  c5d663976a2f508deeb2de9885cf11b0fd7be960fdbf4418756beec032a505b83aa2319bece4137eb5bca96097a5a730c9fcbd30c4f47bdd1ab27f1e811f0016
║  4c8d4212b231d210c6c28902f52c6da02ab88bcadaed389e68b63fc2576168fb4eb160e1994ca3ba263594e58265dab5c46e19c21925bd38ff756007dba846bb
║  6440d25744d1a7f7561bb62310f04c83bb31aa394437062566d00ea4ab4f77f61ac98bf0ae32e099488e600742870e52ed9f2e41f094686ab5f06716dacda0d3
║  17b69441ebea7b24b1a4ec706b56c1268a97e154e31f5d5f274995d3ee943c5a0eb32c7b6215e6af45d025de3009a3221a5628ac0211e1f817fd5fd3d5437d49
║  0a0ff1c84b522901665d3352a713d5099eadfb34068ca6464be030aad03a2c3653aedbbc18cc52bf02db35306e8c3e707a2b7be2dcffc32518c0d9de25d1d20e
║  87b018254afbc8ee4083f77cc8cf6600cfdca1de97891054053425b5ac5770cae9beae9b4d688ec1d9a3695194453cc9cc2124b85dc60f8ae1dcdcd63bde7951
║  96d96c0d570d8ad5ac95b5fa96956c9f87705bb1ac453f98ab663c496952def679dc642909369080bcd2b428ea807f141405df199d45d10f0cfb8835a5ba98df
║  b8428250073e34412719b83c72497bacff0f3860287f278547c6268d33269cbbf1b70641507f0fd39d6566aea178d9d9cdb638e486b0dfcaf92ac368313a5d8e
║  059c330fecf29defc051c6286552882cd368ae87210abff13fc4d35ad711551171b41d69ae99db776f640229ab663571f8289a30550e28178e1104a8dd62b254
║  fe082ff9fb00e74b781deb9dd2096117af126cc269c2648c2053b25e0f7c031558cb8a49b810fe9d78b299dd43c4283539ccfb9a3a44d19853ae8d8de415d1d1
║  efaef093de710a82473f85d98dc7b646acd6415b666c2b602f964cb994f6e11cab28ccf6a6fbd94a7ed42db0a9df9fdecfbfa68450204989da54c81f0ccb244b
║  b80a0f335b702388f1cd3d14a7439e9d476fdd166a58bd703a18dfef586423c9551c5827e6e9553fb01e0ca334540cc4bba2e650afeb2ce7829af60590e3268a
║  3d35847853cddb44681ef70713bf5537ced1287fc4411cc37f3fd8ebfd7e0945154ee3cef50460f79e9ab003b368e3d7f21d0503c687dc52e1aa879be02e8d56
║  9bcef489b16101f8ca497f1f24c6f9615b43d62d2fdce17beb7ca7f9e70dbcfdd0bb457f2507e62b9fb768591a957770d3c762ef5be7f8c5a4781b14ef4e6510
║  5433534ddf5d80cdb01c9e8b57823f820bf232374bd63fd66a30b77c6cacb20ef0f48d2aa80c129800c9f29d78c62da1d35905317ce4f368585a9bedeb164d6b
║  6dc3f07b2467f0f80a82bae6932fa039d4e59cb8de84a71efafbb78a2b77f9b81065391c2a9eb417bdf77467ab741e90bb9f3760cf45c29033279235062e5b80
║  16262890c3301853043d3731137c397389e32c7d705e97258177f9e43dc68e2b8fcadd1ab614257cd19db6d6ae6c6174a6fbf1e11a274a5bcbd2529ce9d4dd85
║  3dd6876e59407c5b48c3db353ce0f1792a1fec965412559c237e70674d37977d1c1d7174a5b550ffb20de57783f799966c9a47a2a4883146e58f79123b09ac0a
║  a8e53fc18be28f7076b2bf8bfba8506922eb7dfbcfbc944cf838c901a72ca33b027759ee84b900c3eb83b41cdb379d2962e8d8ca8f7c95c87d01092438077117
║  a196ea8390450dfad760d06a53a87f2417565a4b6035d9d5834a7956a7180db24dba09bfec08d27b495ae52a2b91f93becb344381e644b96a13a51e6739e006d
║  00084785d8ecffa1b0113a476c8295b4cfda0016182d79dfebff15d6ff526da7d9e4ed197985eceff1023845476e889597adafd1e6e7eb000000000000000000
║  00000000000000000000000709121a1d232937
╚═══ 1 ═══╝
*)
