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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  cfdf9d45ec5e348403a340f5a968021c342b15c81ce02094fcd1a0ad78e630e20c3c191d849f3c22321ac8476f2b39ebe07b83e24bdbb4956d6949ecdcbc0f0b
║
║  31a1f8796f4c1d364edd771c4333bd994e94afb88326cc6728b22657f06fc1b6e222731273c57e2564b3a4c556b25aaacbb9182015cac973d06ecde70290e963
║  516d186d8f68bb42b984e5051f9d0699ac04da4f72be05f402668a8999234ccba6b7c07fd72e71bd50c38a34ff3bb4ff2903f7711f6abda3e43c5671e0042e69
║  12bacdac4317f1d3eed98b3e8163d182f4082b26f08f56754fc9453e51423cc04294b0358d9d79ebf1e01d22d309e8415d136aa94004ed9aff388c91a15f66d1
║  a9fea60654546bf3da9996abee5678267a0cc98e2f8a276d6d8c425a30429e7f83a41cb38a124fed929dcf347e57fdb902988b5f94553701d9e8ac43225e7592
║  7980291d9905979909e9a5ab88ec9412e261640bb0cfc9adbb5006bad80e631142004a812d44715787b82f71b1a79ff4294360e4b6b59d5d03759a98a4627067
║  38da960908436ab67b88dfd9fdb98c2148e22530e50d9ccfc25767840438050653bf93a95faeb8ad44c7174f866f2d3d547cc4cff40fbdbc985529de078a0d7d
║  99dadbd54423dc74c40fb15c8a76d993bcd89871576787fe8377db13eb83ad61df801edebe6c507b563d062160d47b96dea9a23cf26ed46bd3bc100108384ca7
║  db3a09667f620d10b72b9d59e13a09df6650b1895e3e67ff980e8965cfcd7b2f7afcc7145879f637527946c45af91285d68f7dd10ccda2f9b6f695a4bf39a185
║  3aeb3f6dc9a92e42efd40d494fb5f3af304f0f2ac13897239665d74d8dcee32aed7d8dede147a9582aac347e2b6305b82ee24d2a50606278aa6358825f5f60cd
║  3982b644f9089461733482e0f032d8aed174fe49b8ad74a142a4c5cce37b90c329486efc85b3e483ad2c5ad0ba8215e1b401884f9a671e68801d947d49b6e1f9
║  1563dea1f74f9f32d9c14d7f79d8ffe907c332c5653f1037c04f0021bc65692bae4e367292309b48844297e17236bbe214445ef8108acc1d0fbca84831bb13db
║  fded86b99ac4b2f614977b359ee4d828b8f59cb10670465868135bcf054dcb5c692d73499cb275db81627dd33acdb29c25d40b6c573117b0e9c0dad42e21c3ab
║  17b0a5015a576e21b40861d2054c3e8902390ca6351b2ea43177f7f3b697eb67a987f19583ee76c6022cc4828b99a4e047c7777d161ce9b1c1a72706f67dc9c3
║  6aef1df5f04edf3b774a7fbcc352b64073705486b6aecc69cad5e1b6e1f8f3c055c3f73076b6d11481152163c9fdae6d5c190a38679ca087d8cd9fc3a7d86c92
║  a0729f1a5eeed1d322d1512a60370ba8e35b3ef2e8257abfff5479b046af84dba8fcbef5accce136674e44ddbfcc6510591134db56dfa76acaab0ce2d53e8d40
║  f8d91f11af1b98be0f704a9bb1f1039146179d0dbd022f6bfe8f4bdab1d805f3c916d50b296845de6fd80bfe6ff43565489cf6cc6cb72024c81a95b99c994650
║  e89e1e8cb3c3eb02a967c58d922485ba270cd4e45afcc6ef91e58054802ebd98525eb12fa916e5464880ba024ed7a4850e2a094abb81767725b70b0fa3078e8e
║  860936a1b8086935d7aa106f22283961cc9efe86cee79ebae4c0ce5b545fbc9564fb3d770eaf359d520e497a280d218f02ec6c4304d6b955f4777cc2dae9f737
║  ee890818875baf904622615aa184b34f813c2d0bdf7d96f6f17ffe01218b72b8fc0efb5f33f3d1d2e846fad1f386e9a94ce117cb6cdd4d7788efa1bcaeab3580
║  e8abf3334f696e0e9bb8a97c4670587c37d290905ed12422d2c98f00c2cd4037d295417c8ca6d7aa1239b2cd435fc37cd501df282e2fa04b607c366bfd7c7b6f
║  001a24da072840e7bb41dfee51121374f29a5bbefec4770d4830021c4c7107f2d0bc50e50bdca063da0a9f9d50419286f62d7f486bcbf140c4ca740fb949bcb9
║  a5564768cd303406bf9c6a151b9351725c692830a9fd3b166d64055007af2aa396bb865283a5726354af2fdd1ac7c3850aa21aaca27f577cb4baf1747fa0c260
║  f98f2c5f22d95c6f202445603e8b32e3764d30e23d1476a29380a8a728dbc70431d6c773140ed701b1ab207b1f2c5d3aa5ac459c883a9ffb914eb9fcae473b42
║  95607d5011c0e30e034b31b597655712235b98609ea0c64a2ced2e91b1cc7fe0fbf98a5c62fb258a57c7ab31cadd956127815df8d52b715655714cc341da1045
║  accad27393ac1a39d4948aedc6a3e717caaa3cc470230076f15eb0bf05f2d908977df9c60e16dde8b6fe3cca8f8712a86e8ab4ee59389d6fb5575960bd36e8f0
║  4cd170f7b09856c53157cc51dbabcf29ccd5956c0ebbe9cb204e6047f0a6982ec753074abfa626e0c670ac4898e7a4b796cd6ecd58ca22a5ecbef87ac0ce72d2
║  711074da92a233f5414a3bf293097183431b4bf46ac9bea71cfcb44eaad1bfd59e8dac1b6a8df7b6521c6a508b50b8a0d8218baede58b0f0fbe4280cdedfb737
║  c08e4150095a3483b84c98eea6e5e32e4a60a76237dfba7c7e2b951de73d629453db5a3f301945189fdf7e3b875dbd90c77ffae0518aca6ce295e1c57b48f891
║  f5bc98424b14a01f36f9363e46e60d578ab2b3166d4ff5967597eb9ac1d8a4c65d365dce428e01701f427409f2925fae169b38f5075885760e20e9a7c2e4a865
║  5c008b99d8e84cbb5691359ec23e73664bc2571a0b01379fc1f7adacd56db00dd6fdf65a3d6ab7eba0fc54efad317c068359585fb2855e900bbd2cdf3bd77888
║  1391538edfb76c1a45806e516305f83bf29e6fa58bcde75cfc7754df4af31ee6e8e2c9224c63a7802b23f51f5ec4b84a24bbe6d5ce2086f7a466a301ce7cc689
║  8fac181b56bec0d05fb06526ca3b9b654bc069945b09c8e2312fc4f79ac4cbf6eb4b3bb92e096ff9c4c05156a889e61fdcd67f3faa9c8a703ab6721553a53aeb
║  68cf928dc0fe89082cdc35dcb5f16546e12aca52bd3b986fa011a549383276e456e90efed55638a2d2000356ee163d93e01a69b87505f9788cf0cf89d9098f57
║  2e7fedafb8fc9a2f851bb1478cfe4ee744beb2e9ce5fe95038c781fb0d9f8fe9b445515ce4bf99546e47b9737a3f71cb8414190ca7bc844bb8268603e2fc491c
║  dd592bb32906743d8e6f2a3ff0e0ed306b1ff5483f091a232986ccb85aa242102df86c7ffe07cb0905f302d175357913d71536a762fe4a384d0eb20b3ef5ce52
║  101ed9d24d5489907a25a2f986052d658bcf3ed582b62f939caa38964ca86befb7ce6bc945c4fbfb88c33964214260631200e1567a04d1fac1f6925e0d7aad1a
║  1ca2b7cd4ac09be4f4928ce7a17669874ab9267de01c94db7734c03acee1c2f81f2c6530338ed509aa76e70b6bc86b223662d7ac2ec27dcc654f07545ef52916
║  1507480de5b09286a07515a287a022f10b8304a04b2d4d91725ebaed29a9f55a574f52459400b2e4a3bd176c13970af38ef71ad826f2abc1db05b562a06843bc
║  4c4ca9e679892f7139c610c1922f5af73c4d7f5b68f6a6e472a6247ecf6db146fdb4b52d26a706cc06e1ef8e590dfc7c0454d42d6877afd398e00e43c0a78e9b
║  38a2cec29c279d9974f1bc9bf13bdbec3dacd4ea0982c2c5b44d85f52df78ed92bf968d627cde51b15038bbce040bf7a6398fa40c368aa9b7186ca4e4bf55b3f
║  a1e334d8aa3b4790d49ec0fb83b5d7c302bbd5bfff962c252ff87bc24d2a68f84072928b0da29181754e25b7ad539862565fdd124ac5af7862b248252a949ed1
║  745bff13e5cbb39675c760248dd606030897043961794d33b6e75bef34cd8acfd18b21d8043c010b60a4c468e287d8766006942be90f405664ca9de2ad0caed1
║  b09d4e2c08b370298a3e6ae23d0acf9503897514367252d0e332ea61acc3df25e73fbbeebe0fa952e65208899ffef2b568892fb1275482f1dfd48158901aaaaa
║  befe0f9c7b2192c8370eb66434afb2341475cbc21c9e198dade583aab7ba171e6304156e6c7355b09a4729621d3ec187400504daf122b24542c6c8b0a231a0aa
║  056ed0cf0a57ddf9c1dfc532e4743343c7ed7c0a9d6b1e2a35c0cc36ac9bb4a07430bcc584cb930045eb63e23a700fcc63e359636fbb4d9807373aef037cb67a
║  d1006dad00c0b75e21e015b559933d84170c6c736be0c1a0523f3c1be57627eba71a7025becd9bfd2a70924c5104dc909f252ffdc95919563c11f08f195e4293
║  06d591aa5f663f8415341e489dfcb9ef54f2018683f1146c718099137c833da3415be6f84287a38b733620d1ed05ab6466d6cbb7dc46b6631b835f3219de86ee
║  6cfa610404abb848835173bb2c5f543269a5d314152059341801bc1d4159a86cc11b4de612709510f1abc20da65b862cb7f95c792d48544e7d304980bd0a6e35
║  cbdf24e58ef5a7b13dae803d827fee2f93347493788b226a610a9d51baf8b62816b22f54f917961505a8dd455f0508e8c3b8b8ce09e7a6310544c7d6c35596ca
║  a5548970a0ad2478f48d0705c38d979c70bd7d2e1cdf25b27b9759b9cae93fe6c8a57f1beba6c0125d8e0a1587adaf51ce22fed9a90eb59d725e66031e7ea328
║  eca5d1d8112e631c6e9243707cf9539d016d61bfc95c8e1088423c5f9cbc2fcd035a42b1eace0e74b931963f0b84b6da0abee41e0ddaef1f1bb25fd2ef49c565
║  67834119123d636b6958a46ac5ff712d309223f92de23bb490ff1a3b84b17faf79159c742b46730f109347b17d2f73551b2956f99dca375991394dddb6c9bfc1
║  7a821b54d5d01a70996d39b235ba1199d0491448fe904e015266ab699ce4e8bc8f2eb15d81f47091d9ff5520cee0cb96edd0fbb182ff1f1c3bd9177d84f64577
║  62b6bd77fe91ba9451b9670e377db1a232d5ca786396c0dc15a9eee521e3a86f38f875a3e3c3db4c6df207995ee482db98c161e2c50a1050b0590930f2f54413
║  e48e2bb5099a8c23090c40b8dcc6b685ad85bf19ad7fbf9c6c30a307f9d4b9fc1550b47b95f17d4fb8ee1d606f12ec8a5321c9a0641eedcfa223196070299fd7
║  71b4a42a6da89623e5d8a3a5c2fcb78d4cdfb43793b482d11c821b674092829da8637824f7191d2813a7573c20e511122c05060d58981d4f9e27fb16598dcf0f
║  c96237a375f833f14a86d1c4805c57410215efad70ad290c5d077587f23584499c2bb6667b73a096aa13b2e7860254397e8c850aa3e97ed460aecb595e0e91e9
║  d84849a12235d7a864c80701c43cbfa4c0ca8a837283193aa1e7cea8c1087192c4a2808da75f0bdfdcf065f080bb6c992e0c3f63c7e4ddf11109274f1b9256f4
║  300be6b4991d132d4dbbe8efbf17fcc23ee610a49ae9ec065c9b632b03b13c9fde9f22de559b0a36a5375f47e7352a781a51c8ed6c8fa88083aec95bc7343059
║  e1d157944802547f759dce4891217696badfba315ff21b9e364ae90a69755d02035504d585826c0028c8bef2b79a61f9b86e13ba25db239300598720cadd2e46
║  2b8cd07fbf50ea7fa229da38ce115e4e139aae7364a8b920f374d5d83db7b8316ed09dfe6a4934f676a45f6d9bd3bb9a2ee7ec3ed30bdd81540adccb945fa46a
║  d04530c31f8f832a2004d6441a1e893960a58e4f74800aa9e6ec04a6127e57af3653fa09811e3cdfc16af995a61e7bf27d1c5f9023d5af9cbd42f5f7942cb607
║  a4c29fa6f9b9acfaed2c16f200e6b1b481d87584e1aef95dc9a45344237a21d60b5a8d2155e9d6f7e5cfc5736d0f70a1619089440fc3db0f35f22a1ac962c63d
║  20f354aec6d7c0bfd4fae6383d363e35362ec652e78ee3a44ce38ca96bde17e400a459e912611264bb278d74159947feaf9a6f68c84332534f6ec8a109346b39
║  227245ed12e8a11427b883591dc1684911ab4c4f77cb04fd5c1020fc7e5b026386da48070e1a9876590fc27f34745dc361cda2c935528f914856507478ca2775
║  62327b9a7ac69beae37b823015d01941ac20864a35efb921a13b8badce8dc92f6c06e81d672e3c4aebab5406cd0ea7899209d07fd357195d096bb134a139c66b
║  72ccee92f57a9e4118009802702ba51af08ff669b2043e79cd1c558e6652d7b078d3145b400a2414b22ad9c4e2211310a152f1e40b51e642e4d4fc1207459b2c
║  3c1fdaf5c8605da93a4f7cf37cb02f2e512fb613f35a3924ba0f011eaf7b24830ae83af2b31439abe0fd87bdde91686173c2068b823dc44b544337f5e7114e9c
║  7580e62c7b9e1849d2876fdf5a0156b00ea3a7ea0648be688836a21a89f34e4b3b30e80c958033b0821979b9bc7f282e5e526128287a5ed9e8360873e913a2ab
║  756e8067ef0d3f86342ed377320aec2f8399135ac91a261495f63f78f11944c1c860878af47fb04f4dd197a5244fa2202bc2c172bb9992b0b6662e21496b3792
║  9eecd2486f387e181dcd0ee1fea64f73787b6661a4e6cecfcf94204052aaa8773990ea7d54bdc270bc78dea254169f00c33a0b5038b352bd22f651ccebf5c07e
║  101923383c72bcd5da373f495e6f79c8f1f82c7d94bac9d848525fa3b1cb1c3c5175c1c3cdfa0e74a2f91d2a2c46d82f425b848899bf00000000000000000000
║  00000000000000000000000912181e262a2f36
╚═══ 1 ═══╝
*)
