(*
UAGL ─ MldsaApiSign87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported signing functions of ML-DSA-87.  s is the signature of the first
   accepted attempt; the program returns 0 and s                              *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from Spec require import Spec87.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof Sha512Digest_UAGL_Proof.
require import Keccakf1600_UAGL_Proof Sponge_UAGL Sponge_UAGL_Proof MldsaPack_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaMem_UAGL_Proof MldsaSignSpec_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSign87_UAGL_Proof.
require import Mldsa87Sign_UAGL Mldsa87Api_UAGL MLDSA87_External MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof.

(* the result of a signing function: the signature s and erased secrets       *)
op [opaque] sigout (m0 m : global_mem_t) (sig z F : int) (s : MLDSA87.BytesSig.t) =
  bytes m sig 4627 = MLDSA87.BytesSig.to_list s /\ (forall x, wreg bA_87 x => m.[x] = W8.zero) /\
  frL m0 m [(bA_87, 163888); (sig, 4627); (z - F, F)].

abbrev mu87 k msg = MLDSA87.H_mu (skD_87 k).`3 msg.

lemma dsa_msgE d ctx b n : size ctx = n => dsa_msg d ctx b = [W8.of_int d; W8.of_int n] ++ ctx ++ b.
proof. by move=> <-. qed.

lemma asgeo0 sig sk rn z F : asgeo sig sk rn z F => 1456 <= F <= z /\ bA_87 + 163888 <= 18446744073709551616.
proof. by move=> h; have := asgeoP _ _ _ _ _ h. qed.

(* the tests of the lengths                                                  *)
lemma shr_nez (x : W64.t) (n : int) : 0 <= n < 64 => u_nez (u_shr x (W64.of_int n)) = (2 ^ n <= to_uint x).
proof.
move=> hn; have e : to_uint (W64.of_int n) = n by rewrite of_uintK /= pmod_small /#.
rewrite /u_nez /u_shr e pmod_small // W64.to_uint_eq to_uint_shr 1:/# /=.
have h0 := W64.to_uint_cmp x; have h2 : 0 < 2 ^ n by apply expr_gt0.
rewrite eq_iff; split => h; first by smt(divz_small).
by have := leq_div2r (2 ^ n) _ _ h _; smt(divzz).
qed.

lemma len8 (x : W64.t) : u_nez (u_shr x (W64.of_int 8)) = (256 <= to_uint x).
proof. by rewrite shr_nez. qed.

lemma len32 (x : W64.t) : u_nez (u_shr x (W64.of_int 32)) = (4294967296 <= to_uint x).
proof. by rewrite shr_nez. qed.

lemma uK64 (n : int) : 0 <= n < 4294967296 => to_uint (W64.of_int n) = n.
proof. by move=> h; rewrite of_uintK /= pmod_small /#. qed.

phoare crypto_sign_ph (_sig _m _l _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_crypto_sign :
    v_sig = _sig /\ v_m = _m /\ v_mlen = _l /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) (to_uint _l %% 4294967296) (to_uint _sp) 1536 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k
        (mu87 k (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)))) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _m _m
        2 0 (to_uint _l %% 4294967296) (skD_87 k).`3 [W8.zero; W8.zero] [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)) m0 (to_uint _sp) 1536).
auto => &hr [#] 7!-> hs hg hm hk hr hG v_fp0 v_ml0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [h1 [h2 h3]] := mu_hdr m0 m0 (to_uint _sp) 1536 (u_trunc8 (W64.of_int 0)) (u_trunc8 (W64.of_int 0)) g3 (keepA_refl _ _ _).
have [_ [h4 [h5 h6]]] := mu_sk m0 mem _sk _ _ _ _ k hg h2 hk.
have [h7 h8] := inp_mu _ _ _ _ hm; have h9 := inp0 _ _ _ _ hm; have h10 := keepA_bytes m0 mem _ _ _ _ hm h2.
have el : to_uint (W64.of_int (to_uint _l %% 4294967296)) = to_uint _l %% 4294967296 by rewrite of_uintK /= pmod_small /#.
rewrite /v_ml0 and32 el hs h1 h2 h3 h4 h5 h6 h7 h8 h10 g3 !t8c // bytes0 /=; split; first by smt(W64.to_uint_cmp).
move=> _ mem1 safe [#] h11 h12 ->; rewrite /v_fp0 hg p1 h12 hk hr h11 hG /=; split; first by rewrite /dsa_msg.
move=> _ rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

phoare mldsa87_sign_internal_ph (_sig _m _sk _rn _sp : W64.t) (n : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_internal :
    v_sig = _sig /\ v_mp = _m /\ v_mplen = W64.of_int n /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1520 /\ inp (to_uint _m) n (to_uint _sp) 1520 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (bytes m0 (to_uint _m) n)) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1520 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4.
+ by auto => &hr [#] _ _ -> _ _ _ _ _ _ hm _ _ _; have h := inp0 _ _ _ _ hm; rewrite len32 uK64 // /#.
wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 64)) (to_uint _sp) 1520 k (mu87 k (bytes m0 (to_uint _m) n)) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) _m _m _m
        0 0 n (skD_87 k).`3 [] [] (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1520).
auto => &hr [#] 7!-> hs hg hm hk hr hG.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 64 _; first by smt().
have [_ [h4 [h5 h6]]] := mu_sk m0 m0 _sk _ _ _ _ k hg (keepA_refl _ _ _) hk.
have [h7 h8] := inp_mu _ _ _ _ hm; have [h9 h10] := inp0 _ _ _ _ hm.
rewrite (uK64 n) // hs h4 h5 h6 h7 h8 g3 (keepA_refl _ _ _) !bytes0 /= h9 /=.
move=> mem1 safe [#] h11 h12 ->; rewrite hg p1 h12 hk hr h11 hG /=.
move=> rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

(* mldsa87_sign_ctx: M' = 00 || |ctx| || ctx || M *)
phoare mldsa87_sign_ctx_ph (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_ctx :
    v_sig = _sig /\ v_m = _m /\ v_mlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4.
+ by auto => &hr [#] _ _ _ _ -> _ _ _ _ _ _ _ hc hn _ _ _; have h := inp0 _ _ _ _ hc; rewrite len8 uK64 // /#.
rcondf 4.
+ by auto => &hr [#] _ _ -> _ _ _ _ _ _ _ _ hm _ _ _ _ _; have h := inp0 _ _ _ _ hm; rewrite len32 uK64 // /#.
wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k
        (mu87 k (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c _m
        2 nc n (skD_87 k).`3 [W8.of_int 0; W8.of_int nc] (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1536).
auto => &hr [#] 9!-> hs hg hm hc hn hk hr hG v_fp0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [h1 [h2 h3]] := mu_hdr m0 m0 (to_uint _sp) 1536 (u_trunc8 (W64.of_int 0)) (u_trunc8 (W64.of_int nc)) g3 (keepA_refl _ _ _).
have [_ [h4 [h5 h6]]] := mu_sk m0 mem _sk _ _ _ _ k hg h2 hk.
have [h7 _] := inp_mu _ _ _ _ hm; have h8 := keepA_bytes m0 mem _ _ _ _ hm h2.
have [h9 _] := inp_mu _ _ _ _ hc; have h10 := keepA_bytes m0 mem _ _ _ _ hc h2; have hc0 := inp0 _ _ _ _ hc.
rewrite hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g3 (t8c nc) 1:/# (t8c 0) //=.
move=> mem1 safe [#] h11 h12 ->; rewrite /v_fp0 hg p1 h12 hk hr h11 hG /=.
split; first by rewrite /dsa_msg size_bytes 1:/#.
move=> _ rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

(* mldsa87_prehash_sign: M' = 01 || |ctx| || ctx || oidph *)
phoare mldsa87_prehash_sign_ph (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_prehash_sign :
    v_sig = _sig /\ v_oidph = _m /\ v_oidphlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4.
+ by auto => &hr [#] _ _ _ _ -> _ _ _ _ _ _ _ hc hn _ _ _; have h := inp0 _ _ _ _ hc; rewrite len8 uK64 // /#.
rcondf 4.
+ by auto => &hr [#] _ _ -> _ _ _ _ _ _ _ _ hm _ _ _ _ _; have h := inp0 _ _ _ _ hm; rewrite len32 uK64 // /#.
wp.
call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k
        (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) r s m0).
call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c _m
        2 nc n (skD_87 k).`3 [W8.of_int 1; W8.of_int nc] (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1536).
auto => &hr [#] 9!-> hs hg hm hc hn hk hr hG v_fp0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [h1 [h2 h3]] := mu_hdr m0 m0 (to_uint _sp) 1536 (u_trunc8 (W64.of_int 1)) (u_trunc8 (W64.of_int nc)) g3 (keepA_refl _ _ _).
have [_ [h4 [h5 h6]]] := mu_sk m0 mem _sk _ _ _ _ k hg h2 hk.
have [h7 _] := inp_mu _ _ _ _ hm; have h8 := keepA_bytes m0 mem _ _ _ _ hm h2.
have [h9 _] := inp_mu _ _ _ _ hc; have h10 := keepA_bytes m0 mem _ _ _ _ hc h2; have hc0 := inp0 _ _ _ _ hc.
rewrite hs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g3 (t8c nc) 1:/# (t8c 1) //=.
move=> mem1 safe [#] h11 h12 ->; rewrite /v_fp0 hg p1 h12 hk hr h11 hG /=.
split; first by rewrite /dsa_msg size_bytes 1:/#.
move=> _ rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

(* mldsa87_sign_mu: mu is given                                              *)
phoare mldsa87_sign_mu_ph (_sig _u _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_sign_mu :
    v_sig = _sig /\ v_mu = _u /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1520 /\ inp (to_uint _u) 64 (to_uint _sp) 1520 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes m0 (to_uint _u) 64 = MLDSA87.Bytes64.to_list u /\ gres_87 k u r 9362 = Some s
    ==>
    res = W64.zero /\ sigout m0 Glob.mem (to_uint _sig) (to_uint _sp) 1520 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 64)) (to_uint _sp) 1520 k u r s m0).
auto => &hr [#] 6!-> hs hg hu hk hr h1 hG v_fp0 mem.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 64 _; first by smt().
have hd : disjN (bA_87 + 160768) 64 (to_uint _u) 64 by move: hu; rewrite /inp; smt().
have hm : forall x, mem.[x] = if bA_87 + 160768 <= x < bA_87 + 160832 then m0.[to_uint _u + (x - (bA_87 + 160768))] else m0.[x].
+ by move=> x; rewrite /mem at_smu // memcpy_get.
have h2 : bytes mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u.
+ by rewrite -h1; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hm ifT 1:/#; congr => /#.
have h3 : keepA m0 mem (to_uint _sp) 1520 by rewrite /keepA => x; rewrite outsA => hx; rewrite hm ifF /#.
rewrite hs hg p1 h2 h3 hk hr hG /=.
move=> rr mem2 safe2 sp2 [#] -> h13 h14 h15 _ ->; rewrite ldrsw0 p2 /sigout h13 h15 /=; apply h14.
qed.

op [opaque] sigoutH (m0 m : global_mem_t) (sig z F : int) (s : MLDSA87.BytesSig.t) =
  bytes m sig 4627 = MLDSA87.BytesSig.to_list s /\ (forall x, wreg bA_87 x => m.[x] = W8.zero) /\
  frL m0 m [(bA_87, 163888); (sig, 4627); (z - F, F); (pK, 648)].

lemma keepH_bytes m0 m z F p n : inp p n z F => disjN pK 648 p n => keepH m0 m z F => bytes m p n = bytes m0 p n.
proof.
rewrite /inp /keepH => -[#] h1 h2 h3 h4 h5 h6 h7 h8; apply eq_in_mkseq => i hi /=.
by rewrite /bat /loadW8 h8 // /outs /= /#.
qed.

lemma keepH_frL m0 m1 m2 a l z F : keepH m0 m1 z F => frL m1 m2 [(bA_87, 163888); (a, l); (z - F, F)] =>
  frL m0 m2 [(bA_87, 163888); (a, l); (z - F, F); (pK, 648)].
proof.
rewrite /keepH => h1 h2 x hx; move: hx; rewrite /outs /= => hx.
by rewrite h2 1:/outs /= 1:/# h1 // /outs /= /#.
qed.

(* mldsa87_hash_sign_sha512: M' = 01 || |ctx| || ctx || OID || SHA512(M)      *)
phoare mldsa87_hash_sign_sha512_ph (_sig _m _c _sk _rn _sp : W64.t) (n nc : int) (k : MLDSA87.BytesSK.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_hash_sign_sha512 :
    v_sig = _sig /\ v_m = _m /\ v_mlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _sk) 4896 /\ disjN pK 648 (to_uint _rn) 32 /\ disjN pK 648 (to_uint _sig) 4627 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (ph_sha512 (bytes m0 (to_uint _m) n)))) r 9362 = Some s
    ==>
    res = W64.zero /\ sigoutH m0 Glob.mem (to_uint _sig) (to_uint _sp) 1536 s /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
case @[ambient]: (asgeo (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) 1536 /\
    inp (to_uint _m) n (to_uint _sp) 1536 /\ inp (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _sk) 4896 /\ disjN pK 648 (to_uint _rn) 32 /\ disjN pK 648 (to_uint _sig) 4627 /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    gres_87 k (mu87 k (dsa_msg 1 (bytes m0 (to_uint _c) nc) (ph_sha512 (bytes m0 (to_uint _m) n)))) r 9362 = Some s); last first.
+ by move=> h; exfalso => /#.
move=> [#] hg hm hc hn hh d1 d2 d3 d4 d5 hk hr.
pose H := ph_sha512 (bytes m0 (to_uint _m) n); pose C := bytes m0 (to_uint _c) nc; move=> hG.
have [g2 g3] := asgeo0 _ _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have hm0 := inp0 _ _ _ _ hm; have hc0 := inp0 _ _ _ _ hc.
have hr' : inp (to_uint _rn) 32 (to_uint _sp) 1536 by rewrite /inp; have := asgeoP _ _ _ _ _ hg; smt().
have hk' : inp (to_uint _sk) 4896 (to_uint _sp) 1536 by rewrite /inp; have := asgeoP _ _ _ _ _ hg; smt().
proc; rcondf 4; first by auto => &hr [#] _ _ _ _ -> *; rewrite len8 uK64 /#.
rcondf 4; first by auto => &hr [#] _ _ -> *; rewrite len32 uK64 /#.
seq 4 : (v_sig = _sig /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_sk = _sk /\ v_rnd = _rn /\ v_fp = u_sub _sp (W64.of_int 80) /\
    UStack.v_sp = u_sub _sp (W64.of_int 80) /\ UGhost.safe /\ bytes Glob.mem G_ph 75 = H /\ keepH m0 Glob.mem (to_uint _sp) 1536) => //.
+ call (oidph_ph _m (u_sub _sp (W64.of_int 80)) n m0 (to_uint _sp) 1536); auto => &hr [#] 9!-> hs /=.
  rewrite hs hm hh d1 g3 p1 /=; have := asgeoP _ _ _ _ _ hg; smt().
+ exists* Glob.mem; elim* => m1.
  wp.
  call (core_fr _sig _sk _rn (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k (mu87 k (dsa_msg 1 C H)) r s m1).
  call (mu_fr (u_lea8 Mldsa87Api_UAGL.a__sign_mu (W64.of_int 0)) (u_lea8 _sk (W64.of_int 64)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c
          (u_lea8 a__dsa_ph (W64.of_int 0)) 2 nc 75 (skD_87 k).`3 [W8.of_int 1; W8.of_int nc] C H m1 (to_uint _sp) 1536).
  auto => &hr [#] 8!-> hs hH hK mem.
  have k1 : bytes Glob.mem{hr} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k by rewrite -hk; apply (keepH_bytes _ _ _ _ _ _ hk').
  have k2 : bytes Glob.mem{hr} (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r by rewrite -hr; apply (keepH_bytes _ _ _ _ _ _ hr').
  have k3 : bytes Glob.mem{hr} (to_uint _c) nc = C by apply (keepH_bytes _ _ _ _ _ _ hc).
  have [h1 [h2 h3]] := mu_hdr Glob.mem{hr} Glob.mem{hr} (to_uint _sp) 1536 (u_trunc8 (W64.of_int 1)) (u_trunc8 (W64.of_int nc)) g3 (keepA_refl _ _ _).
  have [_ [h4 [h5 h6]]] := mu_sk Glob.mem{hr} mem _sk _ _ _ _ k hg h2 k1.
  have [h9 _] := inp_mu _ _ _ _ hc; have h10 := keepA_bytes Glob.mem{hr} mem _ _ _ _ hc h2.
  have ep : to_uint (u_lea8 a__dsa_ph (W64.of_int 0)) = G_ph by rewrite lea80 at_ph.
  have h11 : mu_in G_ph 75 by rewrite /mu_in /#.
  have h12 : bytes mem G_ph 75 = H.
  + rewrite -hH; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 /mem (at_hdr 0 g3) // (at_hdr 1 g3) //.
    by rewrite /storeW8 !get_setE ifF 1:/# ifF 1:/#.
  rewrite hs h1 h2 h3 h4 h5 h6 h9 h10 k3 ep h11 h12 g3 (t8c nc) 1:/# (t8c 1) //=.
  move=> mem1 safe [#] h13 h14 ->; rewrite hg p1 h14 k1 k2 h13 hG /=.
  split; first by rewrite /dsa_msg /C size_bytes 1:/#.
  move=> _ rr mem2 safe2 sp2 [#] -> h15 h16 h17 _ ->; rewrite ldrsw0 p2 /sigoutH h15 /=; split; first by apply h16.
  by apply (keepH_frL m0 Glob.mem{hr}).
hoare => /=; call (oidph_h _m (u_sub _sp (W64.of_int 80)) n m0 (to_uint _sp) 1536); auto => &hr [#] 9!-> hs /=.
rewrite hs hm hh d1 g3 p1 /=; have := asgeoP _ _ _ _ _ hg; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiSign87_UAGL_Proof.ec ◇
║  kapsam ─ 19179 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  cdf9a9f94559ac9b367844a7347574dc8c1bd464abbee233e3a7f149f097335821030d276144f826a75a0e2b58fed7c3ee948fad5a85973afb3278fee7fe0c0e
║
║  0f561c50e0d89ef770265038a4d1a7c655ab1cac766b10c80ad3309d55d2a78f6f85350ab4098c2a2cfd7cb126c57c01c553699c55abec26bc4c4c1586d2fbd7
║  e708e61246bb184e6f07ff7fcfb301c450f9b38d4e28619f675a423ea30f83ba70d3a72c08bab0dda89a1a5ca6adda00c613aaaaaa89f5e774535ab86c142816
║  7fa8d64d54c3eeb06f5fc3f4f34db89a6e4ed2893fc8f02919087336eb37bd87c12b7c4b716c3f02e207a66ba6ebf5d84406d5505c3f67e343fdd6ed849bdd94
║  d91aadcc4d6db45bb34039110932b6c071b1b6e086f662b172d19fc98339f94bb30ca2df3b46642fdb826c9f7b766c35746b631f42ac9d427baea933ea65b092
║  85a819f0e900ad375fa0f8a83004a17eee01cdcbdee53cf99e6678bb1f91f11f30bd1ba88894d7f520d24f2745a8e46bf779f4aa9c15f34308332cc789b0dbe6
║  30e9950c7868303d691262fa598c444e54c015e51d0e6a3a8899d300935d0d02a958cf09b6b69fb0002ba44d4bf3a3e2f4edc1ed5c99b7be105fd5988e99eacf
║  36ba793cc15791c0bf480affc0c22df16445ddd2fcfa159226453f370be42a4bb387f200b76f5c3e93d060ac4449ec1f1eb6ff3ec989df04bbc241fa46968e1d
║  c2cfb330c6852112acf2b063b128285c719fa51929c286d0fbf5f3f17cd8ab3a131d32443f29cac495a5c5fbb364928d1647632eb5cecbc2e96db51acd567484
║  376636602c0adce9f379b22cf0ff945da712b072a7abdfb02a72a56cc21f1c3f87ed54bb9855c60d9c17873e0d038d0aaf85b6b9a34f2f69015fea7c4f91417e
║  e309096777c82cd7da505fe50aaed28cc11564dccf52323f4244a93557a9b005f2603ef541f2a6b862acfcc9513a1b7fcda7be50db7d326bca1250d57d56aae6
║  2673731af8f1814c14279aa99404313a3492a643ed14491bc19cd8af57011682d7601713bc588bd1459de4b928e9ecb91e27d7a753aa861b3521aa395cf4519b
║  b2154dfba8d6607b28e512127ca4baa15a42315f066b09d7512cc0ad7822b8691e688fabf5f95ec770fcec1edf0f50f2ec7b656567615864ac24ae0060e889a5
║  0e37aba427e1f80a4949b0049e3a587cad794c1c1d61a7fcb6d034e1761c1fd5fce556fee1f3350c31ff1061c631650bd3471c94ab6ab1e5f689236f86b16a83
║  dc4e018202a3bbbada2cdf9f6f071fc6ab6badb3da026706c0991b4d85f6597eec457f8f0d648ff799d121d99a65d4adbf296ce2ed1e6ce77e9696ebac8f959c
║  0c87ac166e62942494f2addecf1345654cf90d35ea832a1a0a17b258aa7a490eb1992baa4fbd5765189c096e0b61e70af4f56a5da6f81b256ab7b32dc3b72b47
║  4b3713cbdd372ddd045d9c4a451fc31672cf8a01b7431a55a81ccc84d95dcf0d70820ebba3cd0bdcab1d1acb3d05dcec5abeed3b8e508a042b550cfe2b373204
║  fe8b00b2b046cb73ce50d315a413d9fcdfd23e9d02d1aa132ede6044888d76332029bd5a237b9e734c88e9e1dfe6ed9f9da7c7e0f4e5b2fd87315eed6c0b6351
║  0d3d1f04cc2ed2db2312be55bdf5036fad7e28c6c11ddb48dbc5b95dce407d545d8272c8233169f369dbbdb93c60f18950a77d775db22324fb99007e363cff9c
║  a313d1f0695f90c87391d27703f762d2126c73506b85fdf9439e54fe164e3bf0b485ad8ba018e42310b573551acae6be818f1e21124e6396b0229cd09b54ecde
║  883f6c9b9573f7429d7cf749cd97f3a8fbf1b16a2c037f3614d58618d122bb6c7e29fe0166c9daa793f192b8351324b7d49ba80be92bbb69d5e80157a157f007
║  43ec9b331718952ff804ab3e5eb11f1dcc8e243723a6480dec5917f5e5e68812f6bdd562599ff54b90628027553f45ba9624589a0b42429b7ba41a4f0abc13fe
║  8463f5eb6e07eea2c36f762694357f653590feb95a2aad1c7bf094caa8d94af21d60af735b94c0497441caf239caf4c7a8c8f0d42b3c42f18d3b4e65a9df5783
║  7ba45da8142624da63e754764e83809ec171d8d07d498121fd3169c32e6cc7825f42019a51613862670cf6091ff9b25653a7051fc1cdea5b3ebba039d24f053e
║  03c630eef6818bb68febf27242200e4d42c036e7508904e4270ac9d63198f8c77c2ad9ad0a69ea91d0b7b80269abb60f99ae3cce1f52f1527ceda608854469da
║  f279065dd1695254d8e8e26fc103dad440496bfd39607c4e2139ccd1846ccb070e3a2e9cb58a26ab01d7cf96728266e3d612870563e4beee2461cd6516bfdca8
║  484962680bb1a6c5d510c5fb47925b90f262a8dea48779698ef804a3f3ec7cef533ce19cbd8e44de5ea1e8d40725609e6c3646bbfb4c073f1ba4807dc64eb7bd
║  22e46b3aa8ba40f90532a1ee1fe9c0514e792c9473f936bbd9d8388ad4119cd02bebd53632f9b5f9696d628d661373ed11c5f87e5cf4b1049819711ba2c98683
║  a3e2f37db1a862b3598bf78f1c60352973e09eeac463c5590d1eaa56b6fb41ac1e73e01c965d814961ddbac64d43e4441178269dd4330cd58d3846445bc91a88
║  6b25fde904bcabd711cc0b6d0a0bff4dd9dbbd7c4527315aa3bcedcbe9c665ccc3646737ffec3793bc539d57fa1785d83c5695718a14a7796cd8a2e86a762f83
║  413862694cd5b646f562fefcebbcd883dc12ca327f174fde3eaa13c8e6db5a59fcac8bf3f4c6d5d10b5fc484a820ab8e5068bfc67c3351f924ab482012b32975
║  4ab78c5761d7a1b8df3972eaaa48fdac8d3808677bc03045b3d203d4fa7de9fdea502c412c37f790b4eaab5a14e5da65b2ab2bfff7b0059d51731ad7039bc568
║  284956c0a81956ff30852e4a5d1adfe9024843a6d1095adbb92e3ecf2463c442e7451aec8b9f0a40341d0dea39fb5e92d06e1c0f51faaa75dbe4acc04ae7479e
║  ccfb0db755e6535d82a4923d8c3cec047311668acd99bb68eb32b8994b0f63fca408b726a0334bbcf309472c6f3adc687b90e90c52000ef8c6faeb3bbcd3c2cc
║  d42b1b758f16380b68d244886d7d9fd6fff87a288bf8cea7bc57fa517ae06ace8b6365bfb7a4767a666fdc49564f568baa1665ed53a3f6190c1b4a639efe9c06
║  41882f56524e7e4938ba3cb920451b9093c18b8276690fbe2845dd8923602ef10f69e84959dfa39b968f4314809645746fafbe40cb6faf5725f7423145b20c80
║  faca0bde8e971a116dee671f78bc06e3e6f5875d31a789c52d46f50ff1fe81dcf594d501e8dee8b294375be31f1f617ac40582230a1c930989508853e4d8a3a1
║  87c6a83a2ccb670bbfde2091dfbf89105c95fc8d20ebf99eb0692d2f04b99dfabed0e27e9f639c651a91c56c4b1d485958f6499d8f4fc39a0fe502185060b512
║  0a900f926095155010b29ff0eaf41f7ba98668938bc106fa1a11cd90058b29b23b97faf655f5580e2d2a5473a84a71b2cc331d2ffba00f5f07903c1d022f4927
║  364d7e6d7787cc06b4e876d91591c69ce1eb71e825ef8bd42d07f5d675f0f0ea4547afdaf08f00aa304acb950b144abd0ee309b284f675b00f2f5399654841aa
║  86eedfaa33f7a69495c64ee5be2f79be5a46e1dcfa28a9b94e7a27f2891a2d26b19c91b41c38163c1a4de26d8cacc70033a7fccf1796c4dd5a5268ff540fae35
║  942aa8bd5d86f8b7be1be644a88c068957274c598975d5d6dd495e4f97b7697f6678b4a919836956e71e98370b6e51a763048d36dfb0aecfd4b59fda4114387d
║  24a35abb5fcedc3a28d0080f1441df6a20639b5883cb0a51ef2f8d130aac5854573254b388fe998a938f4c3413c42836ec609841101e56bde3e650a31bcc4f96
║  f3cd185e62ba8391f953a0a2387b8460d822ece5d4d6fbe3348661a4423243351434dfe7340bc8d03b4bb7c2cce43e85880f48db8ee31eb3dcbd61107746249a
║  7b2a6719ed3c5285ee39bb98636424abc9e61d3420124ae1749b5040de7174f3ea19905f07de6942c5ad4b694d2768b8ff44ac4d25279c1f5cad8b34bbf7b492
║  a1bff6a74efb22aae475929c7ea10b247c43b0dbd7d28fe4e485ebd02215ea0926182fa0a7e6f43163a0c0d200b51ebd43dec2f49ffd9d4bd4cb07f075d1539d
║  d8db8b67069c9c170300674b07ec63e795e291ccc5aebd7e840ae2d954f1ade30831a2fbb8a23f1f24358715d90d529b2404cecd25a3957fe26f7062c3409fad
║  5ec513c4e994cd05705bcb231caa75270dc5160d3a6e12791f2b3a2a4686b824bece6afcc450d625e7d4689d4a5c5542bb23e279f143d6bbe73c011b832a138c
║  1b78626ea892bd2832dcea543eda8f23c8131f66d75da8ce7c5a7e6016bd7e6223d6976f8d2fe5709dc234d3c8a00d33aff58d9fcdc1cb0bf7923284b0447349
║  57ffd7d7a4730889a8e10e81f241640709c5403b24e01541fa4365c0a77d5ad098348ccc16f3201532ffd7400b647c9e26d8da410724201b763dc8c89db25cd1
║  059a2dc0c9a9523c879801108d299b2f4e8f7d66445ab0caf72cbb863cf5a0b6cce8b96f85906c701c8e55f34840f050366d63d56225106e7d262e918f15b7b3
║  0ce0e27b66cdd0e41fa1bba83fa5346d7d7abbed4b9defd496514f0c1d2fe991caf4ebfc39bf4a463da860a5c7fafe73ad64336d58c76fbd98c29296cd5423d6
║  41fd02acd7fa8dd7e32f71c92c7935b3d1fca6e6a77ea4080593c779c285db0f19e13ae610235e3bb34c341efd3bc1143b51d3d0ae037c0d2b02ea378d97b191
║  86d10fa052f98a0414ace7294231ad58c0991328085830d5b804965d77efea2eabae7ca63a1aa9297eef52c31cb134484433f979445de316a6f4cb8bb7b6d330
║  23428bf955e41f05b8b2c01e5070cab0c451a018067092541371c95c55e06f624595881f634cb4ccc9cec5c04f475ad0f5e24248b7f0e14d24744434a9819659
║  680623fd5b682141f4e82f2ce5082d69e86926d13896617d5407d321df0b9ba717d939622d1876a049525f54e9eed9e23a044355ecdeb27bb55fd1e7178f4425
║  8f23e4cd2c5591d2c1ccd1d4b3e1f72ba46642c13931e6fb8f9f731e787574ce62a2cc2aaccccaf4835f3eff2ba18877a4f9c8814c3929ebbc1ed2fe6b8bce2f
║  0be39df3f92e70669e855ade65ce44cb3cea4a560f9091cb7d833bb12972972c60ff8e62c001a68f56d8e527cbccdd8df3827696bb8bb8696699020562c6db81
║  78bb44d0e0683641892f31b1de33b5aa5d978d353b436d18bd39163a22bab5d59440b8b6aa8f5d4ad22ed8fbc5dade2b48c28dfbbe4da5bb3db80e5675f599d8
║  a0732fa0162a23986a0f78af901cfcae31c948c0ce5cb3d85885276bbd46bb101a95ef7c76f34013e2f6c8876813a84163f123249fc8f3e12e4a06f3b8967eef
║  b864e5537243ecf6d75fa6a946b71dc415b07327f03ab6fc448c02c1fd2188d0d016b2f0c4c1ff115549ac2b88330a8caa087157ffba020fdb388146e6b92ce0
║  05106cae91d4bb75514d49a167fa06e9a9a4b20ecd6e0187958d7b01673c0a1ac5aade23413ac5b77faa533cd7442e28592e7e97c485fb02eb2b4647069ff435
║  d82f722ddd180df6a9fe83689dbe7cdc2e2342c985e02ab5ceb93a19d59f4f195aacc2375457a7bd5e397656d05471f95fdb0e8d7cb227d8e1e681de64e0d1e9
║  4d565c8b4245112506665b1c479eddae87bcf088cc3b7862eb9b46ff0f47e7aff0247fa9115f515ba73518cf10043edea6729776cad74fb83d56b0f1d996e51e
║  78a177d4345a273e55694b6837bc8e2c1c73de1f3d28407d4776f42af560fbf2b64283fd7d48f6c26ca6b0b792e888efdc1e84a58cf782d9d5572e77c2390244
║  187d615b2e009dbaec54b56920f241ffddb715f6c1523ded73fd690a61cebd11721b0f92ecdb76acde968e99d40a10f1a527c170708c9f13232bd9185b13442e
║  68b813b60b3fb3e5cfb9c4563f426df6bee888e5df30ba29dc1de8a2fa72209d1bb66d545f35112734e98e767115d9119646aafa4ff5aa23222c8c6b81c365df
║  bf16c640a7de78f4b7690a8ed3018aafbd0d975e40f984db999467778c97d7389cd23f337b82ab4392e1da5a5544dfa326f8107585b034dcb1b267e4869eaba1
║  b820868e766a535a487d46cada3e9fb29410170fff2e928ba8eefb2ef8b1d09813bfdbfb6a748a871463ba083e70fcc29303828e0eb04d11ee378321cec14232
║  f5f26f351678620eb2cb54caa0feca9e76748b249ca4dfbb00ccdbd9b1537d06efc84b4009b80c4619c576211ed4a5ed507fb6a3a84bd3769f1058710e374790
║  196e83f0e7052acee04420897625f887778343a7a015b6cd34f3538ad9c8575ce928e8574bf49f1809c3ec10c4061c078bf86c1842129b038ab068e676434d3e
║  37beb9d4ef20279a43a96a72a16381756ea20231aa3865f54addd2c134dd0758506f861f40bba0def1a95ae7f703389973a7d3d84a89eaf3db3458210c5c7cec
║  172c8c93ea080f3046768d92d2ef495078abadc5c9e2535b6263c74f0f1a1e8e9093abdb20434a95d5f6007c9a9cafd5ebec0000000000000000000000000000
║  0000000000000000000000050e161b1c242a32
╚═══ 1 ═══╝
*)
