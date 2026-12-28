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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  6be05d799c8717e3812cb06c119d0c3c543086dc29edf968bd0fa13b87988ca83340fece4c4a120c5541feeb6a131d228bbe7a80d3a4c1a0fc73541e876a1b02
║
║  02ff880a5216864c865b7bc01c69b7aed1150151d281d7a1f6d014854e5f2e384491cde2e1bfd0902e45d0a084ab6293abf48a84a5d379dd8c68ee0e24aaec8c
║  b15a6a73dd1c168bd0f36c16e8ed349d605ff1716bf121239c1138445d27a6d07ca0fb84f3809728e368942ec81c58b37b79a14432af15e1a553b36a9de2c86d
║  b86d7dd323b7558adae4dd84fda08b6612b92b59abad358713f1ff8a4634f233497a87287f4204b133ea3881f7da23c45115428d918173fe815745171db3adba
║  7708e8f3cdc6f19b40b768c5ab1dc777197d566a3cac98454a0ffe131f17950c002b65ebc3744598ac3137a67e4fb5fa33b14791548c0590737eba8449f6ed6d
║  e97f8fb174de7d5f4df7e3471ada0ba8d216852c05226db80d81a907e61d3fbd3477a0304a3f3b7da149811e674aa83c8910f779e7d3d7348dc48b59a81e6d80
║  9a37b95693bf24ae1c85068040a891851847b8805f310126dde11ece4b4124460adcc444553ad5fcf03387fca3d33d5ba97c356390bc7af3601ee05264c14187
║  0378dd2f691652a97bd2456b71bd0f391ecccb7b6608038fb917a5439fb8fdc0c79d01f669c0969ed7b3c4d031d22268dc2e859a03e7bacd22073ee95273e653
║  9c96321714efdbc04d4213c5102376139e98e2544e9e3b789a87fec4058b2fa20ce3ab69510a36bc489f20b14e2457e87657a21a6214fae4149ad3f275b956c4
║  4dc7495c9b9b93fd3268cba0a588d35d13c7344e1bd1807838ef33a434c6640e412a2f944e0aafda17da5b87539854fe0d10ff0c01a78760dbd7ab7102755c43
║  59ff37e933c45fd7a535aba157e924329d1a685ed40ffc5ccf3870e1a7667018e3fae5798d891a1e4327456ad11b350089a2be0ebb1c432b6d2db398da464ed0
║  5f965fcf2250c5561c7e6537654716411d1eca083073f563c024ed1287fb5b6b0f87e6e3cad5b15aca2310541b2532692e7261b39740f4428aa47fd12f73172f
║  5ec25dcaa406b8c0989d68008befb54adaac1e70c7230936f28ef72fbde2701066fbb7f469477bac0be00c814160284c2a821a999e7bec3f8a1e0b312ec34dc4
║  0c3da4f2fd5cfbdb618d393e3e08e13a212974eb4cbdbd072a99f458cfd7f33ba13f7a5518fbd3550c8012f3f372b7414f57cadf1755774f1eb187f1d738530b
║  cbd1a9929a00b6f2b9e491060d20677f578a5867db8316d5cc10699fda895ffaf266f871e3bf54b902f89542401a883f2e4b066cf15c14d0c4cd4fdad7cced82
║  0c787d95fd9e83fbd725604b018b3e3516a07a4dad8e0f20e6a9d724b208c192e2f57dac5da4769e0c0856c4b8accd34b58a1eefdd67259ddeefc9803e219262
║  c71ab01432160ce128bf923136d97b0e54f58df52c6954d55da7b917de4a2f3e0ff1da6dd0ad45e9246b4a5e256d3c8ea255fe1b8653c68d2dfc58d236e37d9c
║  0ac74fd99b6a9e180325d5edaf41b5b3bf318c69e9accc4352c7411bd266893bf46ca1200945cdc90ddce940e081d77d7167a47a0b073ac9a429a908cd99f7c4
║  022a92cc2de4888c3c2c60a37d8f4827b262d58870eb87b33c86394ac93e2ff21bc77bed0020bc70c9c8656ef050d093ddd1fb475f154ba94d082b49245e1e14
║  e018ed2423ea39a277b722f0c6fd3223696e6ee3a52e100d8c9ec5a0c1b774acdef0736fad74dd34fa445c7a6c04cfa78b7241ceefc95781d479ba054d6ce35c
║  21461b214c781235dcdfc76b1aa2f2a685d3966aef332d89b81be8c4097e2eef7e744a1ed808bf8a301538651693b00ff01607e0557faaa195cfc227f89dd545
║  12d8b55fb7bdbf962f708ef8aa7bbb7f43d9a6cdb911d7d4e0efc2026f433a1ad0fe32a6532950bafc7d5fa42731dea8a2ffe0cf26ac9f567c8f81bcf3db8bb1
║  fd536c3ac95c1abc26b46a8f936f76a92cce50ca1541d519b42c1798efc76bcd9cd46f2917fa3e76263777010e40c2a76ce3f646c59374681cf4fa7230977c29
║  162accd48b9cf18c0bc4e52d5acefe2328010e70708dc98aa348971a9c9c46631319db2483216df938e08efafe79e07e3f51faf10c46f47743e9051c8bdd35d3
║  ce2b4ef4e667b2f0b1682383fca3fd057480c8b74249ac37502b6d7ab1575e16c74bf5ed591a5a3c7a400243b9b985492d27826eec41fd5b9dfa07e2191293a1
║  aaf3e4f02e498852d318151218072d68b8e98821269c88caf56bc3995e2b9b3bb146cabbbb3cbe32b8fde9cce8e4311a3bf475ed4bbc102e1bc28416320e0dbd
║  a7b571fcb880a9d39dcfc3682ccfe08a955a5dfc47fe1b2356634cdaf7506078b9e4235e9ef4159275de4d5425916d907a625f2efc2c3e8e7b32b17a6d3789df
║  463b13f960970713ba5fc8103b6541c43931df172416fd3419ca8d5b33ce1b61fd8b279e0880b16b9cc729e6d1686d0ca3bd3d6a09dbd59ab25bf3f1fc062898
║  7523c769303e02c7eccea7d3e44a7f63cc5ffe58a090ad139a11b328d8bad0805dbcd591e78863589439cc021d58e8a0d48c9bd4f1dd9dab0e30931e173b46f6
║  1ac2672509438216fb8ef5f796c2e9d169c55e0b965323abd9b02acdc3cb94e6228b0a6e520f28b30541e1e7485bb1e5e82e435e4c5a2b6fd27bc1805d7aad5a
║  e3284f7baffd6de67be70a242c473c141f09dd8c4fd43fe2723eb7aac6c79c4b40d53c3caa1ed0ff4eba49bf4bea7c1ff578c2a095c0769987750ac0d949222b
║  80e86a8679ee025b97116a98731bd24578fd271378fb76b3ae68f28d3a2b2f30940464cb2f83dd337e554ba5cba1392ae4dc83e31469a14c7e20275741a3e636
║  52517737337339e4fe8f3dcd9350d32d80488920402510de8a4a07b816994c0ec46a89dae666beb9ff5a13e9f369d91935234d62d1132e4079b719a3ff74b384
║  fb678096e126002f4b7fa2faa334a623fc190e215d23eed8d68d3194e1c6ea3ead57425dba09ee3ed892c7b765629b1faccad6df54da2b10ebf861514d5428aa
║  ce30fcb36290ae93719716b6df5b62eb7e62a1dfb61125a8129186ff1aa0eba0fcf47f5f12c44e47275a894e873357be1e9eb461b8cd809b928086334badb8b7
║  08bd2355cd959bb752f2b56d05152f73b5724f1dc90774e8b73f0fc8d15fa594e3713b2079fc9ccc499946006a7be2d7c6fe0bae1f102ad208bc989e326a3fe4
║  185a93ff04724f1ac331d4980907faf726ea1348ee8ccab771d86664a63a142b298e102afc018dbc7ee8dd2f0be18e82eb0c5f72fc6b144acc3e9ddbeb691f68
║  bfdd946d13737c55fbbdf07b569e2cec5132bd17c9c2b8528d62aee12f6f641f9ad26442ed574f172941db01fc090a020f4e64564ea816641356925685aed830
║  ade9e4e6643b6344eae13f19ddc15252dae4634195c87380f76417e3947a18c683fac32b12b6cd4cbfa29d9ab935469f04e18310c5accd069f02d440b41641fa
║  23d5172c180791d109d8768ddcae73a2a9be444963b4375452efa8158b87a82dd7b9b1711b7bdd9671153748f08bd2b6a209865d244fe07cb4c44a211bae8982
║  8c8ddc5a196e6858a836a806d23a1d17d9f47be9a7368c022f79b06d646de3d83b5bf1fbf0f91329f899742bcae83947cee91324d519f2745229e8a9c4961c06
║  9de1e414a694dc5466993b22bccb96d7dea280e1a401aba9c96fce44ec400dc5afd982bc3dfd253ac235909a42e8f5a70e5da837ea3bae7714549b7bc03be8b6
║  415ffa307d2cc3d33385f8a7a1daeff7dc349d4c67f75a66bbfff117c43582c2c6e080550f888d3f9f95c4264cf7eee6e0ac5ac07fd72c0368a2ec5f3c222f75
║  273383ac231922885e8341f481683c52d5e0311acf3f05a8f5105626931b6ba09fc9b955c7827468471da2d308302692416e00c70d078679c6b1b449958281be
║  cd2aa17cc164d0109a5e4030cee023349f8fb5483f3d2378f3a2678fd4518feea7212e43266ad7b763ea2f79011017ef73f062c9ae5e80b8322853494155febd
║  3454405667e335a6087a133f6f670f0176a3245805a50422e4ac55c95ba58e53dd3731f2d1f054551400257df05108eefb1b9a20a87ade1e528658cdfffd0d42
║  cd6b65308fdf9c0c136fdecd2af438f3bf72e929d212d79e1823119f23f960ed5f0839474a65e8fe31a66149d30f7032cae582165058f7b6ca1cbd121685d4b9
║  354166eeb85ac345544a8ff27d3999ba68e4cb35b79c657a53aceba8f5c86b92259ecd814805306dc5da4e42826c24fe28b0883081288343ea6aff51df61110d
║  ca6d3ab532bfc5320ad2adfd4ef6973f02ffd951c6f12bb87e8c8e410f49414761f8690807716ead88d2764fa47ebcd805291a1bb2eec5e95cb2198e54ccd7c7
║  9f85aeb327b4b768fa2b5c0966df7f6a65327426876421c637b0cc319c857ead6464e4d3146b8b74aafa724f9e8a9e23fb62a8870b3b37564f22014577ad14f3
║  9dc75147f38691ec0f6d57f0646746a29174348f99ba39b0ad89aac6b7729edaf472505a31af77bdbe0e1a15b90995387568bea2eb4964e64e4fc9aebd92f7a7
║  91241175bd4bc363cc985ab0bc825350cefa364781662c49b081c94fe6b443a078f70e5557590e6fe7b1a7b7acdf02c558fd7898c91f6bc793d448fff2fdcb32
║  c37d5e805eaebd7f480bcdd316798b23282a6166611414dd058cd890e9d4fd9ade836eb05c4424891ed33f1d892d8344674c272ec21e8fea3b8735619962ac3e
║  a22777a6f55d7e52303c14794bbfe8e71e77678993b95d89fbcb82e84b7c35ca9229be3df32cfe1225771de9b45d2fc0cb65ac34c4f13dfcef125fd0c84f154a
║  2d86e4a93e9d266712863e6f324c9fdabebab953799934c4529bf8be008a427b81244ad09a95da4c1bfa2b388099b76e44c1d45588c8fb383272305161137756
║  356395700a112e029acc1a59bc2252dbe0fc69b72c4eab409a210748f28a8ee1050e5d971afccc0a6e60ef35844392d6b17d318d134dc27a650d1b8d10deab3d
║  dbe5c5d8c0055a51e866517b6f79dfc0a089af00be07d736f23bdb472ef23947a94f8f7f3e6ea45cb6b09e9c91307641422d2f79c4c66754c84eb2a3dc55b810
║  1c079b7c0cac79c4b4ab1f0a567fc6338d146fb48a7f6c609ac129ccaff4eff3d93c1f6777189868acd36cddf38ea4c707a86e6f04c40fc8ff798df04ef938a1
║  25ff54e8d52c571741f1b68331a3b7fdba8fd2ef3ccec6c1fb332e300956f722c6d5d7bea91cac1f283637698616563700006b6829867c8c8f94cd1f5eb1ec9b
║  2165bb81fb6386a9c88dd2cdfc3aef0bd1f70b9d8850149a2dbc6f165cabff42a375d6fa5ac84132f2299749e13f9b2f6819da4bcdeaa3d09d9da1f4175cf9c3
║  e83a9fe430a36724537042c724df0a13cca86120906d487e4a5c2939ec0a4ffa2819b643faee389f631de45f4cc4fb0a3ec10d0db7cb162cf1c5e0c7c4ce2408
║  e119a21cc1daf65d13b259c9ed95e6d31e0d76d97a0542467f07a6b8b19eac22bf6799e3e5b5c88bf46f3f28621d8a9b5553067fca70c66c23042b7410c8d3eb
║  2de605330466f763522552a616e7bcfed7dbe31e159cff2aeac8069b55f89bb90fa0551cb0ef0318aa7385a26601dca4441f26a6280e8d1e6da16e7391292bad
║  6bece835e321ee7c0b0ccb39d78535d2de4401f02f9dfa53fb69a356626ec6d7f2342ab95dca58fefb3de488ab0b2c5ea5505844e521cd6245d295307d06c282
║  03ec47f191f7df7856ef004dd4be97487107ca60eacdc4da0042f49b215532b9fc6a46eac323ee79d1d8e9182b885d1b8a465e6124f13a63b7acf621a3035957
║  26af60b1ebf9224495ad73865f460916a6406a03c41b5549ce20890bce582f85202f908c69f3f608771c245b9b23b92b7660b4d9cfeef5734e84f4ff10340792
║  b6820ea6226cdb3d6957266b940abcb75c4d4e601696c25b84943a1cd7e1dfc994c6a1fe37cc6f21b6f7fb23cf8f3b347c6153ac103311c34a665da9bf5e4823
║  638b6695b64f0778f597c870b3269368d4bdec205610cd4d6f941a78a139ef8ed7b86954eb73ce684e6174aa8985da0014b7844d80376d95a54053823a711d64
║  d798417ca840becea3db746148d0eca6723be88e854f0c6faaf8a145cbbaccdbcac2f0a16af77e417a2396b7d61042295fe5c922a04725f22012a110b145a7c7
║  e7ff385e54b075572e8794f6010b7c9714c5726bfa7b0560d00534b760296ecce182791bc95c979c1a596931640dfe952b16c301e4362357525446374eafd9b7
║  4e45acd8dc3907afce0448bd1e9ba674cf4ae7a66fad36d47487f9bda2a3fb503a7418ae2ae06755cc194a2af9d87a40ace091d5483234bdb42ade3791d2b3e4
║  39e928fb3118c0ad9fef6416c26da8c54c1593415a00f47b1072a83f612d2bd96a948a5af766d1484f53bb04e9bbf0fa27b1a3c78cf579b7ce3c8341f4083f00
║  1d255c6169738b9bcdfc5a9acce5eb0209253db36e8590c3d1f6114d73afe3f70090aeb3b8f4f82e37779b9da2a5e3585d71a100000000000000000000000000
║  00000000000000000000000a0f141a20272f33
╚═══ 1 ═══╝
*)
