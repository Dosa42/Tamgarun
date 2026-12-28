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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c882116f7f24e4d42aa06217a3dce1c14badd45b57e225bb0c257f36c954701a110beb816014eec7a795f8dcb11acaa36f91cc8156ed9388b53ef33e2194da0f
║
║  23022033a3ad111b199f7ca57cb1034158c3e6aaf2be407566bd5b6d5df1bf862e268f9448660a78f2cf04c996b0f63a783ba2fba70421508966f29d05ec31c1
║  d492d9c80c47c684944a0929ed6eb4640251ed1e9160ab09d6626bae8f6f850a64730ef14dc06a475f3bab8b3711773ee5178acf062b90d31a782fc7ff545912
║  17770da88393749192594bbfbf01a45ad3cd576a205c204aa0a447b8fc268b9a908276696740610bd827dfc4d913457e01329a13ab87ba696e45e9025f9f8cd2
║  15057ac3f3cc72c50658702e56889bbe2f04945f938692988118577912829a69c54a5fd5fbedc14fc54549620dd19a129f20f6ae6edb3e2b49bc641a25e0a8e8
║  3c7a15463ff9de24c41ac3047e27095f370587599a07ee2c67ceef40a0e39afefe92ac3c29ad2186aebf5b54db198498d6f0566f21e04e0bb9e7af7f374df33f
║  96fb8742d0a0b17d821f37555aefd5007c77298f0768fad911fe73275abf4becefda0b2d4f28a023d8a8ef203bc05ca173797b4800c6ca42b521cf6539be0fe7
║  555e938a51e09e9313b202c1ba0a9e647c9b3a3625af1755f9cc3c524d3903fa0115835f80d680b8a3a85e750eeea32f3c8a87cf7a38a769fcbee890b53b9cfa
║  c0b5f4d9d7611365d827ae5efe8931759cc3c8a9e8900524baf07ca6686a4a7397e8f669c7ac5bc32fc8fab67ebf97251e5cb821341d64882d6f6b4bcdd476ed
║  e7c0f07475e770e289618636bc5171eb3e2e388f7ce7ed4ba563084f4fa915048e2b5c07c90035939ef418fedf6a834b7b27e81980b862e873496adaea09bbd9
║  86e47a68ceffc1f92d9b7e812100fc6f47784ffbd675823e9b3932b82ed8003de0d9cab573ab3f3ddd92ce55d64f8c7375ffedee03cc12c97b2480c8acbe1cf7
║  d6acea792f9d8288c9ce7ccbfd87952ddae2577751be7ce68cf7844022626454c6d55832c3a7efdde5a2259e306d77e7a1ab0213870b3171308441af4ed073df
║  7d304de0fc4fee482b0b4f63071ec1e1e7ef387d9501880e88e026434ac754d4c1aa4830d4c8755df3f0cd611f30c560db26c7a56526f3e88eb04c094e16fce2
║  d97ddf1e34dc4dbc1f31dc45e0672327e372d86b6fbc2efd9dd312ddadb3fa5f4a4bc27351f51011acb303d0ac3175a690638beb63c298e54ac70ccf46db45a2
║  24ea955934906c2834d62e568d6804a0f9638569602b24082d055034d19056bd4adf7cb0c82f4beee481818c7961acf508b6ec8b2e80bbc737eaa6c42584dfbc
║  44994c7fc57e558d17e0af28ef6b83c4c0d2746c63c6c3ab9b8dcb397fd99f2a09783de66d81ee48dd8e9bcba1ac4d6fb61fc133b1676a4cd20dd0812e205758
║  4ba62c0f3117dbb71a2cb3a060a0dc2f604a08523349fd8750a5bfbf5ee8162f6ebca4749646010b908e315e931bd3550f3758de4fb037bba5669cf9746a4e7d
║  e571c690a56fa4c64c673e812ed8f757812b98c724723bd87677c32400eac4c4c0267db93edb7b93ed3cc5eac1607d9df172cf176d132dcc32098dc956acbbff
║  86a95f9d37fa24c473541883c8a112b05f7881659e06636f92194677bc7213615f19d52edfc41a0f2c01c98985d6ee491ca70b2edac7ed07efb806ca1940fb17
║  95a32ba8c1bef10ce2e86ab5508c8f0c36d3d30911f5b0f24f46688611697ba1d95b00dfe24553563ea402c4b92b5d66dff12587c8341369b858673e25fca947
║  bac1e8a5a52ecbad7603df6d3b4b89d43edddbd53d2a1579f74ffb3ba28d3719ffcf16dd80d65ca22229776c0e58e7957e325ee6057a602dc9d4c4be05d70013
║  7b28a4a6d6fb5aaf0fd2887eceb2ffbc27a46f2cad0d4bfc6c1da537ea92bc1446cb3f0bed7920b4d744d613d782fef5b58b2f9551a99fba026d0c30767c5c8f
║  eadb057e863526cc1943ad7c1879521ae4613a0835d40c47363c2f5434477db89f0665deb312beee5324afd76690b1dae40c44353f27f9b80a664e9131bed46b
║  3286c3e366a8afc08981d77aff35b773f59581ec2263d825318cf8acd7be5fe8da7c3c947134625dbf602944e4ae39d9fa4f6b1a023e5c00ae64352fdd5d3ae5
║  efbbe785762513324312c1df2c5ec1def4402c9038f7f0e95836c70250d6877ecabb590dba02ebc327442ee3f16bc345e1f61c3f44f43f218ef29526554862f3
║  c3d41e1b667f1e0d00d593aa972ba6220e6ae441b7023df41af4b3fe65c715da8e92320bf7174067bf70361eb0e85459f70654227a28eae20ae3c84617090797
║  34403e25f4c991e801b9121e07b84ff42f7fc7c26865da2dc8ecb0ae4ffc8e4bb7b0db78e1cad68dd8f86fe655876a16cc05c063e7c7423a5564017976cac425
║  4b8366819b59efdb31fcae1913e06faf1dbccefc412e5d0568c68f2ba502a6dd126f44d1412bd234aa7ae6f05383e9054b613944b9f35c784f09f20cfd0a409f
║  18dbc76b5cacc2604c596c50ff43777b01db6107c0802ca6b647c71bb813595758b00293e13bd6360384821c411d8bba7ba7270a4378886e5c079bc2047c170f
║  378a17e063dbb3039d521cf819814550e41bb7c5d27cd28e653f66503ee9863347d2d247f8583171ecfa37b28fba294e06bd32b2b910e2290ccf6ff5a52ae577
║  177a9de14db096d8a8c3f5d037d05e3b0feb446c83542527a9cd1740899765c315b5383cdcf42cd324de4085d4351f8656096b71db2ea7d7ce3c641f93a05a9b
║  a8bdc498fc1c3e8d95c21e7ee04eb357bc7bca053b66223413ec949de496fcd95c011be6369a12403d4632024fe85d12db9038df60a4f18b4bca34f7a98e0830
║  3aea46219ff6bf455f2676c80e9deed620e7962cc557dcda8cd16e5371b06d3101ed92646a86be197dff9114176b0c96f8cee03662081858339ed347f0e36b6f
║  8aacc576d6f614edbf8597894d2e92a5af3af4d8850f060bc83990cd5248931fa59127b1c4f931e69b0da54385454935a7bed2127c920125c4e4adaeb830a5c4
║  24136a68a5b9112322e3f69c75d62b2b15a504183c89d3c2f201a876fee3fe53f73cda9295115d56294fe333783ab3ce733e1ae298922daaae341ffe398d3a7d
║  2c8b8adad7637d5f65bb8628b4275563b3b69c5b430e648f8aa2e08466d53860d192c2ffa1117e7a7958c15ac861f1ff5937711401d5ae085c22e139d238c57c
║  78ad2b27535f0a1c796be2a5dbf07ca1e5f0618d9728855e8c01a32e6b62c0cf74323e19dfc876c9adcf0ded106a99c314eb1910086e58bfc7baa4b73c944ef1
║  f846a6950eb30c7440c9d7d9f0698d9185b87cf6ccab2cb2f8b7c37fd307b9b0e067737d9466cfd782308ec3870d2390abb302cfb35d7989f58cab39d662da78
║  d335a9dd8ea8a6fc1125c3f3d50d6a75a7501f814bf2988509c7bac65fbcafbb2b1d476eeb07e66694710a6702329242abbc6597cd00c4e5bce5cf28216629e1
║  2e7c370d086b124a50db70976e1a3e868f670bb13d6229036502397e3d5555bbd2de49e88699a608f4d38e575efb87d1e6418f6a196397ba8598ec68ff51c608
║  7589c8d45ff9c42bbf2644d2e0fcbd07f7f4f0b80d123f1ecef5c527d286f5befd0b136e9d62897d598e0e2de04d07066c2147f2b4298a72159639afe7b765f2
║  7e76529c62c2d4db349820316bb59fb935cff747a3982cc9ed4a23775856b30e65d98d8cf9714162d28b1ee4847e3254784f68bcf0d1cdeb338ddb0bc517ecbf
║  c72c95377fa62da01ce52a18a68ee0adc0d5050f23038374eaa4cde9ed3a37d336b42a671dd528fe6270bdceb701352e9ef87c21e5eb5c4d7e90870e43a3356e
║  2bf523e576632903d704b3c7050efd71d0074001fcbf0484c65d9023737638a15e08eb43f9472b74a9a8c2cd30aad979de25102d658e9b31d8ef202b16ca628e
║  a7a7233a193648fb4a7fbee14264b9b68ba885fe9ccc57f81bd370c10d844979f813bd02109774e2b2caac59a01c164ce4b7df212323186c9ea91e2b3c5c98e5
║  27b61f44b1087565ce1e76dc62a44a3eb1e4ce6a9db023cbd82b4d5c213143cd3539f8c3607884f0e471e5f3f7adaa9922327a7ccbc0b0545d1538f641a5b08b
║  1825ef804af33a168aecc93ecf3e24b47c6f0f8306781d1893acf0dc24390daeb8a1f98d6ed3ee14f75c6c1358f87788a080ab9a89cdeef31570f626784eb6a9
║  9483ff83186c32e8cff7300bae0783365c311732b6e23d2d00dcfbd85e37551d321ce94b4213623238ad3d1c4cb9e7409aaa410b610e51181d320bb5658c8c10
║  061b5aea9901173829d7d9c25ba162541db4dc1f709ff99b494cb1302e55faeab528a8b1af57b7aba382e885ed83584152c393081d551df4b94c9c79e60ab052
║  2a73c0f3a13df58dc49e5e18651697ca27fbbbe95b43e9891bc8eb6efd248c530cf7f6573f0fae93453a415490334b42adb9d625803e7adfeadae3ce4cfda6e2
║  5f3c5e6aa4c3a0a45dfbb0d27726b91d1d3b5e07671c75e3e5e2d4f4cdeb4abcabeefda7d34592a69e313f45fb84ea732a030a46ad1cdfd7e8572f895df603d0
║  a082b389351b21be09f3e0b7b0714eded1236fa1ab82dedd4d52fc5fe392f69b6dfdf9d0c8704423b03c01d0daf98c8721b3d6862e5d4cd2cb612878b647dfa5
║  2d2cb6437c2006cc030b3f22cb0469ef51db1c3c1d78aa16044854a3a2c47db76bb395c1e633879fdcffbe70882057514a39e9cc92e885d6ba5c31bf2640d642
║  7ad0014aea47ad98fa8d9649b14f860c7ac5cddc122f1c83f9e4e232636e9331a59875ac1fcc245e6dfe1d3a1f08c6237f537be055f25af4537001c5260469ce
║  ac10ccba8c26d0c3a4d13ab961897a59d7a215230d49d76fdb52321dbf28466f220ea6c484e40b27977ce32a8525d34271ff357926936ebd7423e1cd0605db5f
║  5891fb62e00175192f7810a72582dcc92a54cd356977df15d7ec2e3785ff7c38d9e2966c2f58867ce2b6fa6a05ad40dc8de14c63dc7f6a2b509f1238aee563ca
║  80dc637ff1eee236a62323268ce8cf422ccf54ec94d88cd119b53cdf74927e8bb6b0fb975ebcb9122043c1346173b50d61b456a463d0c9e76d52c64e640c4993
║  a66005f1d6c51fe9a052d0f397d72c80e489f5f0821197e7f869cbd946ad375eb264b74025ea908de481d76c65e3ba23fec0873426a085e52e21b3f172e4946b
║  67203c7487d7ac4d2f0987394d1baddad725cdf601a575ec0cfbdfe16634b1705f4419b3cbac5741163d800eba1f7f98f6fe47d97e8e0d95f5dcb90cc14e4d3b
║  f5c742ac5570cd7acfd986df49e614922bf2b8dfee7c3c5f5952ef8bf660808d26dea37cb7a1a50f3173934b6b20d891402cca33e45463847ff7faa9ead01f27
║  70194ab41d1525342948a87a4ca725acac7b7341b370e412dcb4ed9ce509549a265f45f373b28770688e178a9d00b53b0c0e2a88022d3f42c0451ca4c8d05de7
║  2c4e57b9bb92f0ccabbee4b19cf620acef9944a9cf443be9ebdf8d92381ce614a75f5645123e72f8e385177873cd4a2441913e958bbe4e964e8a3a696bcf51cc
║  8dc8f41cc176a4d55d4bb4424585be3a856c1ae747760bfe2f8cd1cd922590b0f5226c9f4b57cb90655c41c4cf49522e59ce1b7afa4766ecc79ae82179a20cfb
║  87d526a7eabe56fbaa5a99296e4337f34ad9d43724c1249dcef8c5cc5feb830502318a28126f787b548ae66ebe526e7ff128fe670f86ddd2bc9fe620f9d04718
║  19fbfd9ce9c43f6f6bdb7e3bd8ffbe99a6733e9a63646c1ac165a6dcbb1b1111f132bb0ffa3b181d70d7a3d9a1a26c168eaedd94e0581f570d6fd14feb2c1bfd
║  ac4ba55857c8916080dd585bf6a8bdba82dcdf69e81dadccfd94b5050d9bca61df80cdf2fe70096db7cb7b90ac9ce37bf143676baf93d65b312a0596ad3bb397
║  2c1e8e863fcc2b50365da476fb02a0d2d84ebdd3c7faae54875af0f058e87375ed289d30b7d4e8a245733ea5aa1dca306fb594b158f3145c57caf9ce4fcc7726
║  d1eddf710eec34320e91c67e0929901d86e4cb3cd884e2b6df48d2dfadeee2c8ef431eca2a2149c7d9f39daf9b5bf41e3d33d16ec1663e05d54970a122a10797
║  39359bc4bdb9d509da35622af3a74252a724e5711b06e564300f41dc55f09d9822d213d2991437f198eaadacc6214bb7face004cbf18b88ccfd8047f26033bb3
║  c0b8827b5171910a87c99329d83c1dbf1db332a778e47e576090d5b2d54325c8b1ea0bc72083ee7982346acbaf39cf8adff7fd5531748bcaee34e32dfd2467c4
║  d1e3b0f129d204eb11ad4f1049d5fee49e26baff710136d3a3670fb55c1a1e8a18ce84d888d193524e5fd7f06b03ee017b3d10d1081a2b5c59f6c75790b5608a
║  444600e189c7b0b5890d8fc6a22928a821038513d9cff64aede849272459b2fc4c33ffe22adbf1e5e54972fd4d785c7785e694affe1c497d1a3dec817b29cea5
║  2836c6243b4554787b88a0bdd8012730546371747889abbfc7d4e9f1216f7f1735363d718d072f4880dd025d728e07193a626dc9cfd2ef000000000000000000
║  0000000000000000000000030d1c1f252a2e37
╚═══ 1 ═══╝
*)
