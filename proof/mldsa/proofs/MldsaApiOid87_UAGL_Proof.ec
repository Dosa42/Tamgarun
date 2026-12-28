(*
UAGL ─ MldsaApiOid87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* OID || SHA512(M) in the memory object _dsa_ph *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof.

(* the table sha512_K, 648 bytes: disjoint from the other objects and from the stack *)
op [opaque] hgeo (z F : int) = pK + 648 <= 18446744073709551616 /\ disjN pK 648 bA_87 163888 /\ disjN (z - F) F pK 648.

op [opaque] keepH (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (z - F, F); (pK, 648)].

abbrev G_st = bA_87 + 163488.
abbrev G_ph = bA_87 + 163712.

lemma at_phst : bA_87 + 163888 <= 18446744073709551616 => to_uint a__dsa_ph_st = G_st.
proof. by move=> h; have h0 := W64.to_uint_cmp a__sign_A; rewrite /a__dsa_ph_st at_of // /bA_87 /#. qed.

lemma at_ph : bA_87 + 163888 <= 18446744073709551616 => to_uint a__dsa_ph = G_ph.
proof. by move=> h; have h0 := W64.to_uint_cmp a__sign_A; rewrite /a__dsa_ph at_of // /bA_87 /#. qed.

lemma at_phi i : bA_87 + 163888 <= 18446744073709551616 => 0 <= i < 128 => u_addr8 a__dsa_ph (W64.of_int i) = G_ph + i.
proof.
move=> h hi; have h0 := W64.to_uint_cmp a__sign_A; have e := at_ph h.
by rewrite addr8 e of_uintK pmod_small /bA_87 /#.
qed.

lemma oidE : oid_sha512 = map W8.of_int [6; 9; 96; 134; 72; 1; 101; 3; 4; 2; 3].
proof. by rewrite /oid_sha512 /be_bytes /mkseq -iotaredE. qed.

(* the 11 stores                                                              *)
op stos (m : global_mem_t) (p : int) (l : W8.t list) : global_mem_t =
  with l = []     => m
  with l = b :: q => stos (storeW8 m p b) (p + 1) q.

lemma stos_get l m p x : (stos m p l).[x] = if p <= x < p + size l then nth witness l (x - p) else m.[x].
proof.
elim: l m p => [| b q ih] m p /=; first by rewrite ifF /#.
have h0 := size_ge0 q; rewrite ih /storeW8 get_setE; smt().
qed.

lemma stos_bytes l m p : bytes (stos m p l) p (size l) = l.
proof.
apply (eq_from_nth witness); rewrite /bytes size_mkseq; first by smt(size_ge0).
by move=> i hi; rewrite nth_mkseq 1:/# /= /bat /loadW8 stos_get /#.
qed.

hoare final_h1 (_s _o _sp : W64.t) (_L : W8.t list) (_m : global_mem_t) :
  USha512.f_sha512_final :
    v_st = _s /\ v_out = _o /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\
    size _L < 18446744073709551616 /\ fgeo (to_uint _s) (to_uint _o) (to_uint _sp) 352 /\ sha_st _m (to_uint _s) _L
    ==>
    bytes Glob.mem (to_uint _o) 64 = SHA512 _L /\ fr3 _m Glob.mem (to_uint _s) 216 (to_uint _o) 64 (to_uint _sp - 352) 352 /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
case @[ambient]: (size _L < 18446744073709551616 /\ fgeo (to_uint _s) (to_uint _o) (to_uint _sp) 352 /\ sha_st _m (to_uint _s) _L).
+ by move=> [h1 [h2 h3]]; conseq (final_h0 _s _o _sp _L _m h1 h2 h3).
by move=> h; exfalso => /#.
qed.

hoare oidph_h (_m _sp : W64.t) (n : int) (m0 : global_mem_t) (z F : int) :
  UMldsa87Api.f__mldsa87_sha512_oidph :
    v_m = _m /\ v_mlen = W64.of_int n /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    inp (to_uint _m) n z F /\ hgeo z F /\ disjN pK 648 (to_uint _m) n /\ disjN (z - F) F bA_87 163888 /\
    bA_87 + 163888 <= 18446744073709551616 /\ 0 <= F <= z /\ z < 18446744073709551616 /\ z - F + 384 <= to_uint _sp <= z
    ==>
    bytes Glob.mem G_ph 75 = ph_sha512 (bytes m0 (to_uint _m) n) /\ keepH m0 Glob.mem z F /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
case @[ambient]: (inp (to_uint _m) n z F /\ hgeo z F /\ disjN pK 648 (to_uint _m) n /\ disjN (z - F) F bA_87 163888 /\
    bA_87 + 163888 <= 18446744073709551616 /\ 0 <= F <= z /\ z < 18446744073709551616 /\ z - F + 384 <= to_uint _sp <= z); last first.
+ by move=> h; exfalso => /#.
rewrite /inp /hgeo => [#] i1 i2 i3 i4 i5 i6 k1 k2 k3 d1 d2 g1 g2 g3 g4 g5 g6.
have es := at_phst g1; have ep := at_ph g1; have [p1 p2] := sp_sub _sp 32 _; first by smt().
have h0 : 0 <= bA_87 by smt(W64.to_uint_cmp).
proc.
pose fp := u_sub _sp (W64.of_int 32); pose mO := stos m0 G_ph oid_sha512; pose M := bytes m0 (to_uint _m) n.
have hM : size M = n by rewrite /M size_bytes.
have so : size oid_sha512 = 11 by rewrite oidE.
have kO : forall x, mO.[x] = if G_ph <= x < G_ph + 11 then nth witness oid_sha512 (x - G_ph) else m0.[x] by move=> x; rewrite /mO stos_get so.
seq 24 : (v_m = _m /\ v_mlen = W64.of_int n /\ v_fp = fp /\ UStack.v_sp = fp /\ Glob.mem = mO /\ UGhost.safe).
+ auto => &hr [#] 5!-> /=; rewrite /mO oidE /= !(at_phi _ g1) //= !t8c //=.
seq 1 : (v_m = _m /\ v_mlen = W64.of_int n /\ v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\ sha_st Glob.mem G_st [] /\
    fr2 mO Glob.mem pK 648 G_st 216).
+ call (init_h a__dsa_ph_st mO); auto => &hr [#] 5!-> hs; rewrite hs es k1 /=.
  split; first by smt().
  by move=> _ mem safe [#].
seq 1 : (v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\ sha_st Glob.mem G_st M /\ fr2 mO Glob.mem pK 648 G_st 216).
+ exists* Glob.mem; elim* => m1; call (update_h a__dsa_ph_st _m fp n [] m1); auto => &hr [#] 3!-> hp hq hs h1 h2.
  rewrite hp hq hs es h1 /=; split; first by rewrite /M; smt().
  move=> _ mem safe sp' [#] h3 h4 -> -> /=; split; last by move=> x hx1 hx2; rewrite h4 // h2.
  have -> : M = bytes Glob.mem{hr} (to_uint _m) n; last by apply h3.
  by apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 h2 1,2:/# kO ifF /#.
exists* Glob.mem; elim* => m2; wp; call (final_h1 a__dsa_ph_st (u_lea8 a__dsa_ph (W64.of_int 11)) fp M m2); auto => &hr [#] -> -> -> hs h1 h2.
have eo : to_uint (u_lea8 a__dsa_ph (W64.of_int 11)) = G_ph + 11 by rewrite lea8_at ?ep //= /bA_87 /#.
rewrite hs es eo p1 p2 h1 /=; split; first by rewrite /fgeo hM; smt().
move=> _ mem safe sp' [#] h3 h4 _ -> /=; split; last first.
+ rewrite /keepH => x; rewrite /outs /= => -[# x1 x2 x3]; rewrite h4 1..3:/# h2 1,2:/# kO ifF /#.
rewrite /ph_sha512 -/M (bytes_cat _ _ 11 64) //= h3; congr.
rewrite -{1}(stos_bytes oid_sha512 m0 G_ph) so; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h4 1..3:/# h2 1,2:/#.
qed.

phoare oidph_ll (n : int) :
  [ UMldsa87Api.f__mldsa87_sha512_oidph : v_mlen = W64.of_int n /\ 0 <= n < 9223372036854775808 ==> true ] = 1%r.
proof. by proc; wp; call final_ll; wp; call (update_ll n); call init_ll; auto. qed.

phoare oidph_ph (_m _sp : W64.t) (n : int) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_sha512_oidph :
    v_m = _m /\ v_mlen = W64.of_int n /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    inp (to_uint _m) n z F /\ hgeo z F /\ disjN pK 648 (to_uint _m) n /\ disjN (z - F) F bA_87 163888 /\
    bA_87 + 163888 <= 18446744073709551616 /\ 0 <= F <= z /\ z < 18446744073709551616 /\ z - F + 384 <= to_uint _sp <= z
    ==>
    bytes Glob.mem G_ph 75 = ph_sha512 (bytes m0 (to_uint _m) n) /\ keepH m0 Glob.mem z F /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (oidph_ll n) (oidph_h _m _sp n m0 z F) => // &hr hp.
have h1 : inp (to_uint _m) n z F by move: hp => [#].
have h2 := inp0 _ _ _ _ h1; move: hp => [#] *; do ! split => //; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiOid87_UAGL_Proof.ec ◇
║  kapsam ─ 7681 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b0bbf354f0930baad2f80a9604ed85993daa833fa42dab1bdf28cb62caa65e8676708f3a6338103ba6c94c3ed69efd23e22daab17c642296e509c72d695d3708
║
║  532e44ce2f16557607fdfbc84a3b8336bb5b28522b16e17e7145a5476dca808f1621e9725967a9f1e34eb536bf09d2d6af77f0841b7b592ca5224fa101f652d9
║  c8138e59139e4aaaf623a2f29cd4ea4f5208a95b90b469adf36d7f2bbae4db10f49c49e7b72d261a692380d779f8d867bf5ab49c4417a8c311dab8e3c0500f5f
║  745ac164de68a5868e7922efe1f6e1e1fe1b9790618181665ffc402a3f911da246042fda93107f362f06c9ef1824e9807ff6269f1472e15066931bc4f2547248
║  c5e2c556119629a85e8889c1fbb2f8c18b5e5600ab521f13e2820c9d3feb631fba0c41c0d066acb4d695c91a6e07963d78dc6c182a3718a5ee4aafc3fcf28505
║  816b2fd293f266c05b1649a8d9c9bd5c1a14e20e833dd082854c08be5918d8e280f57b22e26fb678fd937bfbef6d99e672917a064841731c9d6307d0e11b1173
║  1b75bde56e0a6589fe28f7cae5e9b3d52074e8800bdade40cc79ca972d5749f86c75ea3d9c866a6a16394f86c39679be28a8c045307e5bc5f716e956bc283ef5
║  95cc9d1eb0443a3caacad6cc28e47b9d2b08de8f228c3a3ef0dce76171ac1350aba41ba811e4023294be173337b709554b95efcddf68b5fddfcda7bb1b45c135
║  176d0c39be07a30fc0acd776f1ed4869e36501ae3117b02619e02f0564b7d78a3ccb4491b9701ab77a54a6fd7fff9a5692ec020e35012b9d1c1634439e00fdfb
║  e2712b6fb2305b768a78bd7767959483f60d28d71ef4c9f7d254045f40f03f4496548a33d24f9f0318d87d3621679ff8efe05acb5d4d98bd66f568fb5c6738e1
║  a8b939b64f8355498a083140c30cdd8d994a8190cb381d3bc80e03e55da9f257072d287971af86c60323a6615bd8f89261217410c4730c23244aef52e3bd1119
║  c1c45ec781d25a4849728eb9bfa012702da2587a758f1094c2c1632e83faf194c111da5df2aa5437cd5cf9cbc150814ea6e76f0031c7bed19c62488a880b51f6
║  aacbe1ab3a0243d0ae5b4bad7e42418edf52efefe0d8a03253ebedb10f9ea69f72586d9cc2cc6abdebf5ed0233f3302bb4ba1655809ccc2a5fa02b52ae42759b
║  8fccbf5962667eee79ea28b9a9240e8ac9ebb0f04f4507dd644a78c792806ef03d3f5ea89bdfa9a079d08b0e1a7d9f4a4565bc97719b04a03c6dea54159ad484
║  8a64f36650dc2ecaf09388fd655c655c7ac489bad48448f2247c2f12b76d0fc02b5148d1ed958420e6108a01fa2a12f45ca494cf1f3d1710bb1c52f3365a40ca
║  15d223a935cf0fc9a9c7248a983b2b3e149841a0587a177451a7a89e33ec302571ebd47f8e22b22857e2e0b3ce861dcd241b27135c920e0db0b7acd7ccec5bbf
║  46921700cf258f66cd32d4ae784233402914c3c02fceb05bb8a9a48be86c155112d5382ab2fe10512cac00611fea2f43a04c33de143c1fefdb9398bcdfc0aa93
║  319e333af55894f21d48871b7a4c29de585c95236999b49e23a4f26bfed73ca95ae65773d2f43f9044309d9dab195c83a3f60e88c38d2aef687188ebabc3186b
║  d13431843b2fb565396b15f102c234b88aa9e8bbf554ffdeaa6be61481c846ddaedee3f60b81c61824774a82001363a712384aadbae2ffafa430967c3e2a7d55
║  1e0490a336b351f80e0687ff2478633c47f31a6da6e508448c1f64394d72d6ba78096ed5f24928cbe29a3911ba13fb0b7ae932502b60762650ef7a17f8d782a5
║  80f828687268e0113564775b32e22d88b482d13f725348db3358152951e6864dca9dbdd3cf493331d3cdbc523438530516ab9e2320128e7c10839a853783512a
║  2add3d05b27b943535877b532f91045b441e5a02c927bea733dfdc1023a57e10f207fc1e70af8f0b61454670f06116e9852059058f04b0f6dad87cf701527e4a
║  75802b62453253177c7fd08f364e3c3228e1e44bf4f5b5225b48cecbb09a29d0791b3858362070649e08182247eb487bde199a6cacd775386df7441d32bdbc86
║  4f74a1f353b8a8d78d2630abc286b8b57c0345def451f73e81a32d3c95e3c2197eaa7691ae927d82f56637c2f7f7ad501d8d2d70df8a8e874a581cd0aa0fb692
║  65b04a88b7058c11d096807f72bbc498ae4169056b6d65acf9564b0bfc88791df8c8ddeb79771c82b15ccc6981a1e881334d5df856acf4e0239e2bb63b454997
║  4689617c9e7dbc0bf03e07c15f926d94276f438ee0b689adb1ac1d9bf5219ac2e3287daa0e0c45d8bec32592390301d4c57ce2bfadad04299cdbd9df13da8ac7
║  40eaef5b68f7af4d5feba83158778d14f65f3e825beb0ad10e8acafcc2b295f14f435114a86b4d6538fd60baa63b01efce60f5968d0e3f0771209e337ff18759
║  672c7eaae97a246b1d11f0fc809c4523c4cdfac6795efcdd5b532e9653eb2c48a8ce4d8d6c6071f7f2ad1975038347fbe7f3c2d85bb807b92a27796722e77263
║  c03d0fb69ffb3de656b3a56dc8b5bc705ca41437fc75fd52a23baf3d92f1bf6ec48e4cb53532a033b943c822404f6768e1c6545b9554e09e1cc0dabd29154c07
║  0f0a22d9c138eb83fe57a91ee0e5348322edda0803a2a06a52880d2ce9a958b950d1e086ae7bb0375af864b5411c68c880442cebea95c158ec4b6d93309f4d64
║  7cdff04dd5db7592e6e5e8085a12e6c4538ce99d673768fca4e2336e4bd388988686db648884f3e4b60730f1aa190de1b5144ac0c412863eaa6202dedfba7296
║  26c4c83a17064c6e58054c8bc3b51ef0bc04db8d21303765feba03076cb0f10870b5343c3cccae6a0ccf6200b66be70129ccecf421db2061104d2b998f976118
║  1879439776c0cfbe36b650e9f37b9423d4fc9037baa5821a0a1f13fe7ad38602c47f7f5ced0351f02c42dfcbed8488c67ea66f79d337dbd02cf373ee4fe3b1a3
║  238f6060bff09e385f3902cc755afe70646f89823fa61970762da6314033d215a6eededd9b2f0536ded20d456efb9bca815e1223943c714b85497981dd342e5c
║  6305f9010327521f250450c341f0542de8795f32b260302ce62cf8a6bc42d4f64cc6263916f2a75cef5f5db157169a770625aaeb7727f06ea6ce2a2a62d888ab
║  adfb2a79b2d47fb6bea774c6248f61fdec212d6ebffaf2100985290b2abfaa9b28fa9ee6275c0cb9f7c3b9d979542869479521f8dd38c0dd57a4da3f9af5ccde
║  725bd32c1fd50460d71196a37708700435badb5751d109d2266f60fb602661de91c601cafe3c8bd77e479a2706106acc56e443c2350f9201c99e972d391155c4
║  8553db596b11c4b68852d6b10f81aa857f299900566f8a60ae4bcf57477175e46a9e856c39f28b54d445d5d4d8ad2a6816e990d85bef4c7cbc79ab86d1056144
║  fb20b83c899dc35e74d2ba2cb4cab8c63ae64a8ac72e435ee4aac792ad3bd13e8d0645c1a9e75eb45e2842c0b763076f33dc7ae4ecf4d97bdf481949ebe3f707
║  d5ec4abd5eaa8c5e9c8c42a2ca897d922203aed08175f5c00c14346f5573c1745f4d117112d7d2484f2e88fc4a66f21e04fbc96d687f2ea9c4241774ff2309b3
║  9c7f41b06b34c4f9691ce74cf4807832e079fd422309544f2980bffdc86ff95471464526a98a321ea69cc656bcc113075f30bf420ea25842b405b341e748e228
║  31b1624d46f654f9fad46b5a25ffa541c2e1cd57ff3ad59a15a88cd104ad1da6b7a234feb07be9a0ff2b0a1df252a5ee14dbe1304448577fbacc991de752f5e4
║  97bac1f5c9043f6142c4ad4188866c0727cc47fe7b8acb4932c3d10d7545858669304cb56d75d6bd4279e334755e516ac0f5dc4e8370b7f4b34715e185786158
║  f1482aca1c75b5706ad91508b415b28b1ade278abe35d2709c2f254ebf685201a5500d2806db64285669ed8c09aa96b486a32f00568e0154d5298c19a6147b32
║  251c0b35d62a19325432786fa3676358c88de2758093757cf4b912c39f1147980fb0b5690b69c342477e1949554fa07047bc22a2376533039171dcf3df7efbf8
║  a9314213e8fef05f0f2dda3cc0a8aa8d42ab09d0f629fca836b69bca5fe89772d20f62389bdba3720508440589584784b53edb69509265bd37de4bbd56d45b85
║  8e36a48659da6792350d5d88fa51309b4676cee10be40da0ac6397e12e2c77c899460b42b792092e822b33637d702a699f83b1b4a99026b3b208200cefb7596e
║  3cd45ef4abfc56c1a63e21da2317155a42ad27474d1497b45a908c24be38571df5debf9c9a158e87b4479bcdff1a6c1f53f533b62fabd7245d839c0cd48ddcc2
║  ade2fcfcb7ff47af731b3ed799cb148ea52f1d976d64865791c622f9bc852cae4fbe9dc7e18848f6bf61df5a6e6ab4bc6bdf8ccfc7a36913a45520322b208644
║  27d70aff58051e33eb70ac1cc2c29dbd8a136a2f60dfb712185c12d5b172828c5c241c7afed18730d24eb14437af844433b19e1c22bcf24cb3776385663d0588
║  eb311c1f995998544c7f41947171bbb91a847f43afa77733fa778c792b559ab4a0926ba028c80cc4d34e8f2da608d918aecda8ad12d7d59cc1dce43e61de932a
║  591cd6dd2e92e870112ac16f89adfb0b4b83f3b5c2ee90ad283fbecaff9066af0f576fe7acd01b0f16e06c9a39e07b7b9ca3190279b070df46bfe4d1ad9f1834
║  b5901af9f69d0b3e60f63549192720b110a907656efc39cd9a6033a404d0de854931dcdce74ba5dca9461689918c0d0e8170bd0f4b390c65e8c242034daec6f0
║  649c860c53367028ae29e218fba4250f1486540e97d5aed43799d5ab98e7fb894eec7b762978a7f318ee5685301af279b2b7a62083eb3088779080c6e2e1684c
║  626e7ba01dd13007f6eb90c9d953325aa641e5c57f1d7c3fed911cdf92de3757f12d25fcfe0ab839f6b6164378fe2cc34718427ab7fe27e95482021213e0bc3a
║  cbcc972e1890268472032172c20efbd023e7b742752daf144d9e0c6289fab53dd1cfd524b408874ff6a7c62bd3b4ec88f921dd4151cfa1d6e8c7bb87db71743f
║  634c827edf7c891bd267be1f3f1187ea10a83ed61453f657afe399edcf750c3fa0265b9ab402cf6660bd2dfd6025d03a967bf3e44521165a6b44816be245d36e
║  25e3f814fb63f1f7cb788e16a22a363b6f720bab8523bf819190f7a7a4f5c32fca22fafd25cf8f1b4ff7eea7e917675eb22e2b8cab5c82899397e85a9ddc0830
║  a35e4d162fbda149819cc9087d9b8b993bcc359c05ff23f446f427ce6e9574d8f28ddb1284d7e3b1a81d7e35f080d2dda0fb12050f300deb160545d36180d9dd
║  697b3a3b7ca956b55ed0ad7fd378b0f760a9c438e842e005963eaed1a4e0159af88d72924d81b1927f5b6aeea10bf13e3453e8bfbba2441b3224383800685808
║  9634a3a65d6069043bff814cd2a7d04749f245c28a89e6141f15e2c67df242919c81e996fe85712ed95ef682675634e843ba52395339b5049bfdf305cc10b5fe
║  f6d9ba623bd329a1d0a1726876b42f6c86015f9a8d33c109460838514820edf87f15f4a3e8bf52fed7f1b7ab6bc0e1dd1bb1a2b5573c3a30e1c21110d0114adb
║  85799058fb929efc366e28ac11ccb5c4f22cb1eb666e8fcaa80818f7f37561e14d866fe43958c9463d080ee39b11e43cd551bc01f6a2dd133dfc8c43f4cbbd47
║  f9277683c1e98b47337901a8eb9c6ad4a4684044cda6aff07a53ed8d69b213c7b2e8ec19e5992a7a323178c1763fab18941ed6614d4a597ed6762554b0288347
║  643a306084b92e087fa6749ca34ad58deabcbc7f3ca316bde2beda68c771337b3c41febafd1107d5e4e05b2a60e75db28e733dad1aaf9497b2b26759a57d4a7b
║  460228d6e2b13a70e7e49b1deecd577447b70f2faee724692003f2fc8c24a79b092b96d5416b80ff3efb9c0c468ed133339052911a0776c60cb34daf32a0b361
║  4784d5674b1d498fbb0af3c47aa900d858e7db3b1278a54f5154f9242024ad1352d7e3bb9e9eef1a5a0a9f09b73cce84ac11e0ed4a245197889b76d2bcdd41ba
║  dba729d1b6c55c308cd059062221c8ecb3db62d5bf8cbbd4a4ac2c6b565edf00f0be1d4d5239182e75404a1d3abd128d16492cc1ee63b8a31c6a310668bef55a
║  90cbeae771711d1630214f093974d7288dc16c662e5a0382d043bdf15a148312d4c455360b8de4d1a82dec145c5e6655decad764d32e84dc780c109e69555631
║  901f5eedeb84e4268d38a1e994f13987154f7ac96539ca897dbea659fd076b20329bb322c01c9ecd93c6619bf2a72851a9f45aaac319e78709b4813030e2e10f
║  f9687b5dd5d934b5940ad8a8d32f8230649cd045df64334ac1eb9615d6023d3c687b19d44627a1db04d6834a9c63667c3a4fd70d0f9cf4766717e455a85a4c47
║  f78f447e8aa57ae1f393582710293fb72be829c7fb2d3b466bbec2b1dfb0575f5b19e4b8bf9a23a5e86f07173edf379d88df2a3efed8db01675f96a5a620f463
║  409396adc5d5f1fe234d5a76b50a384145a1c4cacddbf2021835518cf01e354649535d71b4dbf4fe096e7c96dbe9ecf0444c535bf5080c7f8adde90000000000
║  0000000000000000000000080d171d2830353b
╚═══ 1 ═══╝
*)
