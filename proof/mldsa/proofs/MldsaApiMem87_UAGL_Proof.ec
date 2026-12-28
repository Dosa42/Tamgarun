(*
UAGL ─ MldsaApiMem87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported signing functions of ML-DSA-87: memory *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof.

(* sig, sk and rnd for a function whose stack range is F bytes: 1456 bytes of
   it are those of _mldsa87_sign_core                                        *)
op [opaque] asgeo (sig sk rn z F : int) = z < 18446744073709551616 /\ 1456 <= F <= z /\ sggeo_87 sig sk rn (z - (F - 1456)) /\
  disjN (z - F) F bA_87 163888 /\ disjN (z - F) F sig 4627 /\ disjN (z - F) F sk 4896 /\ disjN (z - F) F rn 32.

(* a byte string of n bytes that the function reads                          *)
op [opaque] inp (p n z F : int) = 0 <= n < 4294967296 /\ 0 <= p /\ p + n <= 18446744073709551616 /\
  disjN bA_87 163888 p n /\ disjN (z - F) F p n.

lemma asgeoP sig sk rn z F : asgeo sig sk rn z F =>
  z < 18446744073709551616 /\ 1456 <= F <= z /\ 0 <= bA_87 /\ bA_87 + 163888 <= 18446744073709551616 /\
  0 <= sig /\ sig + 4627 <= 18446744073709551616 /\ 0 <= sk /\ sk + 4896 <= 18446744073709551616 /\
  0 <= rn /\ rn + 32 <= 18446744073709551616 /\
  disjN bA_87 163888 sig 4627 /\ disjN bA_87 163888 sk 4896 /\ disjN bA_87 163888 rn 32 /\ disjN (z - F) F bA_87 163888 /\
  disjN (z - F) F sig 4627 /\ disjN (z - F) F sk 4896 /\ disjN (z - F) F rn 32.
proof. by rewrite /asgeo /sggeo_87 /sgeo_87 => |> /#. qed.

(* what holds before the call of the signing core                            *)
lemma core_in m0 m1 sig sk rn z F k r : asgeo sig sk rn z F => frL m0 m1 [(bA_87, 163888); (z - F, F)] =>
  bytes m0 sk 4896 = MLDSA87.BytesSK.to_list k => bytes m0 rn 32 = MLDSA87.Bytes32.to_list r =>
  bytes m1 sk 4896 = MLDSA87.BytesSK.to_list k /\ bytes m1 rn 32 = MLDSA87.Bytes32.to_list r.
proof.
move=> hg fr h1 h2; have [#] *:= asgeoP _ _ _ _ _ hg.
by split; [rewrite -h1 | rewrite -h2]; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 fr //; smt().
qed.

(* and after it                                                              *)
lemma core_out m0 m1 m2 sig z F : 1456 <= F => frL m0 m1 [(bA_87, 163888); (z - F, F)] =>
  frL m1 m2 [(bA_87, 163136); (bA_87 + 163840, 48); (sig, 4627); (z - (F - 1456) - 1456, 1456)] =>
  frL m0 m2 [(bA_87, 163888); (sig, 4627); (z - F, F)].
proof. by move=> hF h1 h2 x; rewrite /outs /= => [# ] *; rewrite h2 1:/# h1 /#. qed.

lemma ldrsw0 : u_ldrsw W64.zero = W64.zero.
proof. by rewrite ldrsw_small. qed.

op [opaque] keepA (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (z - F, F)].

lemma keepA_refl m z F : keepA m m z F.
proof. by rewrite /keepA. qed.

lemma keepA_bytes m0 m z F p n : inp p n z F => keepA m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inp /keepA => -[#] h1 h2 h3 h4 h5 h6 h7; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h7 // /outs /= /#.
qed.

phoare core_fr (_sig _sk _rn _sp : W64.t) (z F : int) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Sign.f__mldsa87_sign_core :
    v_sig = _sig /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) z F /\ to_uint _sp = z - (F - 1456) /\ keepA m0 Glob.mem z F /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes Glob.mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\ gres_87 k u r 9362 = Some s
    ==>
    res = W64.zero /\ bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    (forall x, wreg bA_87 x => Glob.mem.[x] = W8.zero) /\
    frL m0 Glob.mem [(bA_87, 163888); (to_uint _sig, 4627); (z - F, F)] /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mldsa87_sign_core _sig _sk _rn _sp k u r s m1).
auto => &hr [#] -> -> -> -> -> hs hg hz hk h1 h2 h3 h4 /=; rewrite hs h3 h4 /=.
have hF : 1456 <= F by have := asgeoP _ _ _ _ _ hg.
have [e1 e2] := core_in m0 Glob.mem{hr} _ _ _ z F k r hg _ h1 h2; first by move: hk; rewrite /keepA.
rewrite e1 e2 /=; split; first by rewrite hz; move: hg; rewrite /asgeo.
move=> _ rr mem safe sp' [#] -> h5 h6 hf -> -> /=; rewrite h5 /=; split; first by apply h6.
by apply (core_out m0 Glob.mem{hr} mem (to_uint _sig) z F hF); [move: hk; rewrite /keepA | move: hf; rewrite hz].
qed.

lemma outsA z F y : outs [(bA_87, 163888); (z - F, F)] y <=> !(bA_87 <= y < bA_87 + 163888) /\ !(z - F <= y < z).
proof.
by rewrite /outs /=; have -> : z - F + F = z by ring.
qed.

lemma keepA_fr2 m0 m m' z F : keepA m0 m z F => fr2 m m' (bA_87 + 160768) 64 G_mu 352 => keepA m0 m' z F.
proof. rewrite /keepA /fr2 => h1 h2 y hy; have := hy; rewrite outsA => hz.
by rewrite h2 1,2:/# h1. qed.

(* mu for texts given by their bytes in the memory before the call           *)
phoare mu_fr (_o _t _h _c _d : W64.t) (nh nc nd : int) (tr : MLDSA87.Bytes64.t) (lh lc ld : W8.t list) (m0 : global_mem_t) (z F : int) :
  [ UMldsa87Api.f__mldsa87_mu :
    v_out = _o /\ v_tr = _t /\ v_hdr = _h /\ v_hdrlen = W64.of_int nh /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\
    v_m = _d /\ v_mlen = W64.of_int nd /\ UGhost.safe /\ bA_87 + 163888 <= 18446744073709551616 /\
    mu_in (to_uint _t) 64 /\ mu_in (to_uint _h) nh /\ mu_in (to_uint _c) nc /\ mu_in (to_uint _d) nd /\ to_uint _o = bA_87 + 160768 /\
    keepA m0 Glob.mem z F /\ bytes Glob.mem (to_uint _t) 64 = MLDSA87.Bytes64.to_list tr /\
    bytes Glob.mem (to_uint _h) nh = lh /\ bytes Glob.mem (to_uint _c) nc = lc /\ bytes Glob.mem (to_uint _d) nd = ld
    ==>
    bytes Glob.mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu tr (lh ++ lc ++ ld)) /\
    keepA m0 Glob.mem z F /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* Glob.mem; elim* => m1; call (mu_ph _o _t _h _c _d nh nc nd tr m1).
auto => &hr [#] 8!-> -> hs hG h1 h2 h3 h4 ho hk h5 h6 h7 h8 /=; rewrite hs h1 h2 h3 h4 h5 hG /=.
split; first by rewrite ho /mu_in; smt().
move=> _ mem safe [#] h9 hf -> /=; rewrite -ho h9 h6 h7 h8 /=.
by apply (keepA_fr2 m0 Glob.mem{hr}) => //; rewrite -ho.
qed.

(* the two bytes of _dsa_hdr                                                 *)
abbrev G_hd = bA_87 + 163704.

lemma at_hdr i : bA_87 + 163888 <= 18446744073709551616 => 0 <= i < 8 => u_addr8 a__dsa_hdr (W64.of_int i) = G_hd + i.
proof.
move=> h hi; have h0 := W64.to_uint_cmp a__sign_A; have e : to_uint a__dsa_hdr = G_hd by rewrite /a__dsa_hdr at_of // /bA_87 /#.
by rewrite addr8 e of_uintK pmod_small /bA_87 /#.
qed.

lemma at_hdr0 : bA_87 + 163888 <= 18446744073709551616 => to_uint (u_lea8 a__dsa_hdr (W64.of_int 0)) = G_hd.
proof. by move=> h; have := at_hdr 0 h _. qed.

lemma at_smu : bA_87 + 163888 <= 18446744073709551616 => to_uint (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) = bA_87 + 160768.
proof. by move=> h; have h0 := W64.to_uint_cmp a__sign_A; rewrite lea80 /Mldsa87Api_UAGL.a__sign_mu at_of // /bA_87 /#. qed.

lemma at_skt (p : W64.t) : to_uint p + 4896 <= 18446744073709551616 => to_uint (u_lea8 p (W64.of_int 64)) = to_uint p + 64.
proof. by move=> h; rewrite /u_lea8 at_of //; smt(W64.to_uint_cmp). qed.

lemma hdr_st m0 m z F (a b : W8.t) : bA_87 + 163888 <= 18446744073709551616 => keepA m0 m z F =>
  keepA m0 (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) z F /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) G_hd 2 = [a; b].
proof.
move=> h hk; have e0 := at_hdr 0 h _; first by done.
have e1 := at_hdr 1 h _; first by done.
rewrite e0 e1 /=; split.
+ move: hk; rewrite /keepA => hk y hy; have := hy; rewrite outsA => hz.
  by rewrite /storeW8 !get_setE ifF 1:/# ifF 1:/# hk.
by rewrite /bytes mkseq2 /= /bat /loadW8 /storeW8 !get_setE /= ifF 1:/#.
qed.

lemma inp_mu p n z F : inp p n z F => mu_in p n /\ mu_in p 0.
proof. by rewrite /inp /mu_in => -[#] h1 h2 h3 h4 h5 h6; smt(). qed.

lemma inp0 p n z F : inp p n z F => 0 <= n < 4294967296.
proof. by rewrite /inp. qed.

(* the memory before the call of mu: tr in the secret key and the header     *)
lemma mu_sk m0 m (_sk : W64.t) sig rn z F k : asgeo sig (to_uint _sk) rn z F => keepA m0 m z F =>
  bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k =>
  bA_87 + 163888 <= 18446744073709551616 /\ mu_in (to_uint (u_lea8 _sk (W64.of_int 64))) 64 /\
  bytes m (to_uint (u_lea8 _sk (W64.of_int 64))) 64 = MLDSA87.Bytes64.to_list (skD_87 k).`3 /\
  to_uint (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) = bA_87 + 160768.
proof.
move=> hg hk h; have [#] g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 := asgeoP _ _ _ _ _ hg.
rewrite at_skt // at_smu //=; split => //; split; first by rewrite /mu_in; smt().
rewrite -(tr_87 _ _ _ h); apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8; move: hk; rewrite /keepA => -> //.
by rewrite outsA; smt().
qed.

lemma mu_hdr m0 m z F (a b : W8.t) : bA_87 + 163888 <= 18446744073709551616 => keepA m0 m z F =>
  mu_in (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 /\
  keepA m0 (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) z F /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b)
    (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 = [a; b].
proof. by move=> h hk; have [h1 h2] := hdr_st m0 m z F a b h hk; rewrite at_hdr0 // h1 h2 /= /mu_in /#. qed.

(* the stack pointer in a function with a frame of f bytes                   *)
lemma sp_sub (s : W64.t) f : 0 <= f <= to_uint s =>
  to_uint (u_sub s (W64.of_int f)) = to_uint s - f /\ u_add (u_sub s (W64.of_int f)) (W64.of_int f) = s.
proof.
move=> h; have /= h0 := W64.to_uint_cmp s; split; last by rewrite /u_add /u_sub; ring.
have e : to_uint (W64.of_int f) = f by rewrite of_uintK /= pmod_small /#.
by rewrite /u_sub to_uintB ?uleE e /#.
qed.

lemma and32 (x : W64.t) : u_and x (W64.of_int 4294967295) = W64.of_int (to_uint x %% 4294967296).
proof. by rewrite /u_and (_ : 4294967295 = 2 ^ 32 - 1) // W64.and_mod. qed.

lemma bytes0 m p : bytes m p 0 = [].
proof. by rewrite /bytes mkseq0. qed.

lemma t8c n : 0 <= n < 256 => u_trunc8 (W64.of_int n) = W8.of_int n.
proof. by move=> h; rewrite /u_trunc8 of_uintK pmod_small /#. qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiMem87_UAGL_Proof.ec ◇
║  kapsam ─ 11025 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b07c550d303dd6ea6294f337e1b2586e86a2252c1576a91a577d9586ea0f43253ea6225c4299796f1125074594383ad875d23810e750bc3fe3a36d02087e8d0e
║
║  abee014f2a247ac864ab038ecbf21530eeade812be4e8671726aa218bd4105cf17a06aaa6d84aee041af9db1db7381e7d37dbd08f4459d9c6934838386289916
║  e460523cfe16cd6a6d193f817da05ad83d6e8ada35fb1399edfac0b4b45e2a0a0e526f7b06da3165f36f29b178910126433cd79589c9a456d20f688522a3c214
║  51f37fe7a184023165b534d4316510835dc8fac4059987a7c963023a89dc5bc17caf75ed574fc897d76ebd5d44ad7a063a02b5dd6f0d99bee1c19a2ad6467577
║  8b55299516d213dd6805687ce58ae03974fc535907f913964ccbb477d138881765411f2d58cfa3a7f86c870b203906a23f172230385212a3496042ee08c2e0ce
║  51a6657c1e72f1346bccfd069cbc61c46548ae694566dfe3c542534acb0b92e9efa94fb88a6a3db0d30be0399597058efc81bb3ee2677042c8ec863504e51a5b
║  e58d5d3184a651e3e26bcc7ae81d064166588616ab1474f0700dd2bbcb8b6b1c017ce1072dd8e681645f1f072dbf73d4542166da02c154d70b64097ebbfb3754
║  0cb13dce6ddc8617a87f1f52bbd0bbaf6807f25c007a69623af1cf1babba074e0ef130c9bb5bad54c5a8394753bfe54b1543b8ff32de538ce254c9fab1daf5aa
║  f6f1a4b1b4293cb0f232d2373e245e7d1b0f2405acdf069ae5dbe091d3f3a719c5acf0a7950a74663688ca3e01c25d0801e1d247e11f3aa6064c7181cf22b6f1
║  70e34c2dbafae0f87289c79189e972da2a7e80293fa773395084d49ded8c757bb1e2062efc49150d1c8c409a13f88ffa53b8d3894ee1747c64afae15c18affd8
║  5149b178281dcd850b331e4c9e38d1af9162b4dea6c1c0fdc03ddbf32cb588ce703692512605748eb189154788c5377cc424abc9d6e63b3dd66f149fa3a1b92a
║  d55e6241119d3f4d6a43c24c565d57805825bd89e733e974e2ee7f2c4b68f0d635abec81bce29b9949d7efb43d53f4ee6a209e0030543b7b860f740efa2fca33
║  2c72572a368769c6791c1cd5b5b9c88f69465f37c1e2c3b18456c36079c512c7199c5b10a5a950ca7099dc9922f3593a998e96b930066133382ac8ac732deb51
║  d392524e3c359bb37230b5690fb9bf1d11d2a9342681cb1542eac6f1b5b4afeba88806e39eb89b05249178f7b0ec3e2f1ced601a43a82eaf9f94b479d9727986
║  5ba52dcf83e6a12066067735f7a2c0b9be3580b9f6f9059469f98750413ded12f5786ee4820d0aa49c84c10e1e10ea8b748b0180fb84d6669609919667f50458
║  657dcafc1ba26adc771c773183bf2a1847e82e0645ed31aaeed7e83ef585a286dc0c12310310c8a61f302a7475bae54c3b7359aca4f45c0a6199a5a41f202963
║  32aa1ebaf9b8509a63eefb665e37cbc98f1abb97dd308fb9c1bacd42a2eb8de45793db57cefa0f5429beb09be836af5f3cbdd864ac06b72c0c9febcdaa7b32e4
║  6b790c971c8e8bef224450cfb0455c34c05d1e33f8bf88beb192277d806dd53f06ee6623cd708fbf80fbe173fa5dab1abc84992c52276ef576ec120382a93d95
║  d6d7cd388550b3f7d4ea8dfd26c50d45c06ba889a85b86d0af44bcc5c971e5262bffb4756c149e883f25b7583ac7511e3c53ee86fea6c1228297a6c0b11c5dfa
║  a34087a6e8bda5814468cf5f10c596743f31893d17b52c88a22a70a172a688258bad6101be245fce083921f2ec061816c0082b1659061ca88d5bc11d0cfa3ba0
║  d17bdf097dd61d9c63222783c232cc6b7d3879768732564b6bf5188cf3968c38172d827cad8866fcab26f6270123760e8a3f9b62c3caf17ad60153f85f185130
║  9fb7b0143e44fb5d4d0c07c6e2f2aa755bf2d9f4cf01f7af980497764c2105a697132f100354a49c4fe474e32f1dbdfb29d1d9043db017e7d952be417e0f8d37
║  273c500e9273d3696d018cf6b34fe0923505f3eae23f2498482095b923e9ded88a3a2529a90fd75c36440185c71f1ba3c9881c14224209b34aee433e171aafd5
║  00dab540bebf74f4d3da73346d88b52fdd943ae50a446011be2cbe9c58b019c45aa016f8fb7394a84fefd7040f077d2c1c4a80a3542dc503c35566be77f9382c
║  645acd6dcf0b2d801d95b0382dd271614bcd3016db4d72060d957dbc36673254822a8fbab9cc7685d1452d12dbdc2209cc8fe7c0ba4bc8816df832b63e4fc8ad
║  3dbd8f0cf0a9a570febed7d23e56c7466b189d47fee2049a892f70c9308073bf004c55bf4d6a9dbbcc8a294fc28ec7d7b705f9583620eac68123f91df020928a
║  c0a93991ff760d378234277236ea07fcf1b682433d6af3f43131f6b40ce63e4bf1da2fee1275dcae58b4eddb995e3d2cd48bcdc240ae95c4231c2a87e0d2ff2f
║  d8eb3bd0cb68cc932f4a68f5778f21a5aecbb870441a2439b7babe2a2e3e6e77ff3baffef028a04523ddc524b252284578eb8c8bf54fa92d83fd8e65524be8e1
║  c1b513cb19f5ea6fbd74a15180609781c2c33c39c10116f5c4aad537399b2cba3de5e6568eaed9fc1e0b5a52f5b323f9efbf41e14faa9f9776380418b6fc08eb
║  1b41362eae23343b58a2aa7a4f65e60eacccfb2d3bb2a02b60c72c966cbfd916063d9552101120bdf8cc74be36ae99312da2e823924c7f5a924dfb177d4aa578
║  2573728c3ada893a8c63efd108fae445dd3f702c73f6fe1a59f3cb1e4117cb1d7ea7de52ab2ec6230817a9d5d4eea5b096ca851e68a1707ed44ed7a935a09052
║  3f6badabe8034b438d79c7b982a954111ec2102aad6cedd334c64efdddc91e0386788e5f06ef9a9dc2fac10ec421cf8883eef6e44711bcb65ab09263656e7e98
║  437133ed95a872c1105577295435800a88b7b32d593a5b964dd1bce939c82570628bea619e9ff334d9122c8359f5eee3e050725b28703c766d4fba3b717d59b7
║  db8526e42de353a265cf36de92cb3a0edd56ab7b57dad160e6c2ae8ec0b8c249b5f39556788122b788cdc12a643b0a1e9d79fbcf88c9eeb39f17f82ae8adc426
║  d2e0948eff5df37ef22d98a7fbd70d8e0af08438599f7af9671e863cd97f0d18152cfbd0bbc69ed01864f1c580998b8c035cf58eef2110edf6d33864bed8796e
║  578e39fb9a1cec735fd996addea2259d586a836b8d4a70dcbd156e3218a82442328212f6058cfe744ce1c0a14a8f71193506d56eef71ba27ba5340a90f727b53
║  efa757ce9f69d7744bf8044bac840b848609467c952f342d0cddfe6076a5ff9163779044029635488ad2394fdc6b4a6d334b9637c1ec6b69c7973252c5333a98
║  c630082bea453d8285f3083c5fe77978ee57da9f9b5275524c034d8deef5045f2621f4cf446114e9224018245085db9eb5da3b65357541e91306fcc363f374e1
║  b86868de5c61ee2b9db1f3820f66f5ea72f0a5cf0415dc53ecae10fd8759f672af161979891da7baac93d85611e988e380eacfd508c3512df386222b541ffe91
║  e651ab4fc61470d7ff1cf56b1c18ade3d9fb0e939989c9b6397008ccdf470b38df21557f90149e88597013c8b874598b0ae478bb5f5b8917a9d3aa4a68b71a2a
║  f55f6ca3777f77e25810227bf8c2584ae791f1d452c4b3d81c843a3e4fd0383d2156501143eb380e308d9aacc16c402ff0722e2196f3b75d45f0cf0f8b768381
║  eb8a78fccf7415d021c07748350e0765f01e6f57c5eba5982afc2398d7c9013baf9d2e2486244c1c45491f9e98322fe0153c479207c5b955b646ecc910aad982
║  9d3b014de16ded66a6b18230a56d4511d09f4a2490d5a6730ff706af8beeced40cd8f1169a9ab1694c2ef2d2d67e687b51c49ce6cbdf99dc61283af7ce48f7b4
║  4891345540a0b5900b90f5a82d8b12a7583651cb4705ffac034b6f677e5a3e57b6e0b5a0b742e27b20a3218ecd57df0bc23cf85a059357f0a5d54ac9a63bfb0c
║  54ce7b81c70f81cae10cacaf96699cc9f9f55622e7662323fd3cf6fae080db2f9e9aaaf854c5be852da45c449a25fb0094d2c688485e9f60346b04da46df7c7e
║  82ae4c4ca68d08d8d140dfb11d91d0ccc8996a40ff5b3434a902ef8be740e20d3c71e4b0e4f6ea9f93b00993a29915b0e3b7ee54156320f7a035fa775d79fe00
║  100c63f4fb4fb5840f8386605fa1336fc0b80e1c3b4d0ea8ca6035223b8fc4a1f05ad1941f240a002d3d6022f53178df24c70f798a22bccfe716b871d71f83ed
║  4cc0053a79f59eaf2bd7a9b9a1cc16b5ce0d0f0cf58a190de4f3d945476bb686000610db0b10d0fc9c9e165b6beb45a710dd537a101fe00b71df8e2dac8a22b4
║  b083ba960079710b2626f3295e3d7f3c3b9414410ab53df31a92b5e8af29f5631fbc2156faa9dccea407994da85ccb0cc17df96aceb75d77d43b4a250079f51b
║  05dbf27ccd055444b9548624b7c1c231a6fbacf9d46812f78aca4aa0c86f5db422533f5b798ba3c31ec0fab7c817b8b31d54e567355ad05c6ce84b015e7c0a5a
║  f2aa7fca39acf137bcdebd1bdb62623e730c70049431eaabc50d9647477d487c81b4c109195672eade1a00f1fc66b1b7718827f3a00ed9a33c9c935a1371ba60
║  d1e6a4d606e1a01a38058590aa3498a0d316a7c5ca5c2ce96f4a3189ace8ecf5e7fc97acc1dc4ba9e9868543e1d858a7deb17d030e8886b93f336d22484430f5
║  2bb3aae28558b75e7b7e9207c1429b1680a87698699272f93df9b013825d4792d44ba31bab0b8e73e6380eb171e968e0c2e41a5bc401a7e45269249c54a946e5
║  c4a88978cd281b53cef658893ff8d7e0fa8dd1fa59a03dc5f20d9d03e9ab272102804a4268e6f6a24db3688a24cb672aa997d668b1f731ef41a3ec25ab8004a4
║  47791acc4c5f3d72da553da47fc1ed27c266845bc879adcb47f5e8935467a690341c39af21cbafca4bf44f1bcc4e7015b9789db6d51f95cd2252970e543a2933
║  d83f437150f851bb8c0992a576628c0d0a5badf68b728eabd77deb7f2545460ca31dba8c8b4b8a6b4c03d7416e5515c835f0a9184c7e9d09d7a4ddac322eedc4
║  77375ad23bdf5aed89b1cbe297d47966f2a34573d44f5e05e668f80891652afc9bcab0736ea42f76844b6e98b1ca8d79405dbdedcad6cc407326f1720cf4ee06
║  ca8c9f965bbb10414ea4c7e240ffd27a293f10d5198f4e6bb5ce16185f355092eeaaf886735acf46a821a914a13f2bbd322e6389cf61387bc965d5b2a30b6f3d
║  2e88a82c0a16340cd200e3bce3745375a9e99435abfd0dc5c093e46feffbcf9a420abfdac1a52edee5a618960c06e3a769b4887611bb4d41887c258e203dd630
║  a9e9d78df066203251906130f31479a9aaac65754b0015f1eece533c000bc6da108427452fab4ae549b3f64536679ee4ffd13da492a653cb3c73351941f02fc8
║  0d3dc55edd3480d5b11279c1cd00521411713aefed4d618ed5ecd6a17e8c6869d3bbb6e3ac02becfb89fbce5b41ec347320da8bee81937f33bd1c20b546eb1b8
║  dce9b2340ef9a8df960c3bf3d1720c8f0bb8009954257d45bff4bf88d83cda646056e4e0b65aae8d49fbbb21532f8d31839d353f64606cf93c23fdc5021a00dc
║  5b8502e96a9672916981852db773f873466985df3df830e806e833280fbe30d4a95ea411d62d4619dff4000072830332d686e78c8206b732cd0ac96422a595e1
║  8bc2a9934ab9192e4b4c58b6db38474a7e9e55fe4ccd4e488e7ccebe6dc53469ced1d8902d064757fab327a163b352a88bb75daeac79cabf7740bb12aa9ae79b
║  c5c85ec7246fc13982b27d67d7b255445eb89087d27db6cf5a6f1d88f9c5514eb01be1c7ab1c2a4db367329c93bb84752a374a423130fd05d31f0d49fd56880e
║  1b2407b5affd8111d9395af1b2414bd88909ff7921f158d914017946504c47652178b07c1430af2f042aa565a6cd04696da9897b23b7cd9caee93f48ff81b857
║  110acd5f90fe2f2c3e02a03c95d838fc26fe58353723210c7756b831c5be2e11e54c929eb814e86466b41432d6226bf706a9aca644f3ebfbc1214c5106ae56ba
║  9920360d8e47abd014b5649c4eb2557fc8506384a9d33a7770cf91f62b9c2c40791391e191f34fd9ef156d28bb6d481821745f6434b92c673a501c2a4ea16976
║  ab25f2030d5619e785548be42157895f1dd97e8e2d3b9eec4a1f65e4d4c0224ab3e6df08db5e740afcd934849352d5d7e8c167929504eba2db06b8da3a156c3c
║  2ca6b9fe031aecf93ed660e3d3a97899ec31d0e47b6c7141a9912468d358c5895788659e91904ca218cbc6f7589b387a9b328b8f35d4396cb83dd4ea3ac7ad64
║  2bafd8f966d5e88b6eb5a295eb14ed57c3567cbb032d0aef50b8b7bf5ea2069e819f2e419f15d73ed8bd10094e490388a138b1e448fc8b75383745dee768acc8
║  e7cde08633169d66b06dd82a133fb7c34ba16fbeb75b9197da7e261437fcf0310c7d4cf7e12c675a50147d8393f5d992a273379448040099fdf3ae8dff3bf1be
║  04070e144c5c818ab1d2fc0767889ec40f414a50c4fc2d4da2b0e8ef2e30315564868b93a6b0cad9daf3fa2c304c5562c8fe536ca7b1024b7a80b9c0d5e7f0f4
║  00000000000000000000000b10161c2b323640
╚═══ 1 ═══╝
*)
