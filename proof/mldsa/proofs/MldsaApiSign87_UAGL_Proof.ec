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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  af813cf33dba8bafd0915fc7d0235912624bd742b92084ff0e95511a5dbd0b38bada29cc57a7813c01bc39e61df10bd928da93bb8c2ae7b755c89649e7022c03
║
║  532f92cf47cfd725159743370a7a59a5e3a637abeee7390c5d1e16e1ff5c0bc74c6d694a48208e583c278ff6b61f64f41b980c04b0ace0a4ec49573a1c2ed37d
║  40a8e9198b41bcc4f44c210ff17e024d6be20ae8ac0f9048f7443e4495e2a977c0d48b9b86c0eb08d848984c09021b294abcc4677ba8a49ca948b730ba3450a4
║  143c604862834570ac746ba8b5e2b133e674dca94def3637f7c9fc6042dcbac3d525361c754274ad70844b42ad81302f5447fe629adb5f2be37ebac031bf3940
║  ef71cc36a076d0f3af1ad25a434182acaa1730fb7d82daef0fac991beca0ede537fb1d8086004264f19a786d9929959813e104be0b99356514438885971e7bd5
║  3c99d7b4456b5b1b1bda0b8e16c6d1b18e220eacd855f14579cab80e5541f464f97ad8c9261a1ea42c791775f8d530b0f5dbd4c4a27eb5dc195519619482b71e
║  07c5c268eb1e2e6e53612afe6bbaf18c933461927e339ce7a81c0747292d3df04ca4527e939b58bc3e718cb68349433ddf9e9984596900676c9f3daf64ddaff8
║  deac516340883469c78e3d6628340c01325d5504e84cef54b2c8199dfa56587bb8451e5ff8fe3f7b544454dd1616c5c63b6b1937de380560f1028f1bee19e71a
║  7b8a5a0ed3cc7d6a14ea2c2db39e7567bfd2a967812b7a3426e4bbc3644e0eb032b69ee96a024cd93ff555bf264fc12cfd891973712e93313860db037bc45829
║  2d07613e12b4882591b097dae7bcaadaf261fd3d4aabd7c5350483c84cdeface74802127f7db35033fc21113b45e905c0a86169ff1fc3259516b41e5bae0eff9
║  983733d7215411b45f57558639bfb02894701cbb391dc621eec20d30b867f7bc4b00bd62ae85a8aedc188fb9f98f591f9cb9348ccffafada22b125fdc927c5b8
║  86a3638da6860a19a2ca1e14063286afcf6da47e636bbbbfa3672b6ccd790ec6b55c7ad93196c8a81dc9649173ae57ede0f3152c0af048a39766962b4f08034f
║  d430a0568c93a1dcda32a7f7cc151d51e1559e1882fcda2b23f66c943eedef76f2806e1b8db316a14a09322eb7aad0929695d63fbea0a244f22dd73a9741e60d
║  0cf5746f40a790546f6ca6cdce80678c7cf6c4459780fc3c43513691b0bac20713d3defbd3c53c9b78cb625fc79e59c9380e4f2e7d24b5ca3060b58efcfddd67
║  f3fc236efecff2d195ab3a03c6c685fece10b0c691fb0bf1abd1e2fee39e9e3c3e410b00143412c725b48b0a32943f59bafc880739fd71dcea020272fca44ec3
║  d5d23e356f6bcdd45ef61b706abea9ccd4d9f6facec6f057d44432ebb856288a7a7b9a66ba71d12592edd11538bf57b222a381eba691f7baeac31ea14c2c597c
║  c8c8a16d3a765b67338f9ae183f68410803c7ed11eeeec4031919dc2f9bce87d29de49da1adde0337a4020125d3930270207a966345540099681338ddaada727
║  1b9106cae36b9493d1c302e852f70cd223a18118a5032a8e0d7b00a933a439b7c9f165062dda13f9777ae80ec99aeb279959ff68cceaba3e74bf6168ec3db9bc
║  c3a84f637ed9d514593e165daf5b4a82f7e8d758059849d0743483c10af4ec247cf395cf643968a75f706bad70deb570d051d19edfd730efe8ab73a055451083
║  d837f4780a6aff35064900f589915c5310d5522148d478a8fa2ef61c13f736b34f81a7cff20765a822dc85a8164895007c988f26e6b64e3ff3b576eee8b3bf9b
║  510644e71588b61fedfd652d083e04cb54254bc446f71efa99039681330884336c00d1af22c2883b574eef85197212d5b6a5e5136b8fd8aa353a54b8ebdbc068
║  bc51d2f8907424b0c8a826efe0de00f542257e454aaa299cf0c00b2fc628b38ccee559abac513634075dcd36a49614bcf579c76d5b983f96473318e8bb41ae54
║  59480fa730c956da991e4cbb7db1681ccd95d8642a739c6865afdb2bdd12d10ae7f16ab5c9320e7dea680c364167bb51b9dbe7540470eb7f8f2744c745bf2d92
║  d7de7a92da9e778e4ace7d7400f11b254b86fbc26d0b7e27c2d89a610a70ed9788055d40a07e942b7504f1b76edf3dc24ce2f9074e7167f771ddb55a2ed2aba4
║  6f09ee55a6ef46494df289a3e96fde23d3abaad9c819e214b661ff7d761d694b668dd361fc4d7d82d13fe5aee472feec50e5989f5e8660d429b1069467efd211
║  7a1d6317c3061ba779b4b65898ca5fd135afe2b48c14a1e5d8fa7bba65b7056779feb58a668493b0dd1eea3a8cac16da8737b896ec46bd3c09f8bcdb7262aa3c
║  b390cb1ad5a1ea88c17f81cee47c0cd06c9cee3c9e1052e3be8756132db0b63de3faf9b82ef9e5bf62db85c47668a37885922490b59e2ab511c25799b206df4a
║  ff02aeaa1887f73aa331ab2aca97e82231e4c3c166afd571ef0800abeb56c4fef653851c03613940d25f2d4be2abde8f1095b923e310579ddf557a6865a970a3
║  30f1563b41499c391a356412288dd49d2d8683a2f260fb9e735cc587a7d4644cfcce5c5548e983ff99f90fb88a9bd52597619dd85296ced5d2d0aa263bbc2961
║  cc4b20164be4cda850f3e0f85cf09473a31a160dd19cf3a9c6548f3dfeebe34cf8d84da8764ee67598d63c5d4e304832a136150980eac398e6c172155cb0e78f
║  5f15b9c32eb2314c8e57a8535621716fb3f9547b50e9cd298cec7338a3480ffef14669df80f09cea4c6e698376d655f86b1db26e0781871be4c776e406a1633c
║  8e3a69f1f8be2cdf292663c2ba8425864d545f1a075235bf7a6d4daede1471349a19f1db225401bf5debfb48c1cb00f54092981e8dde0b2be520f1f12ab94409
║  9d5520571ae9e87a92ae913e9e9722dd0ed4a4d9c08b7cd3238f32bad7d0876f8ec3bf39bf479b28d800fe4e016eae869fc6760f8080ce091f027daeefe27a3a
║  28d2330798e55d4b9c6ede13b567d831e2d46dbf81599444271875068ddd892b66eb8f5f258b997ce8c70386f7d9e52769957d4f62873a807164bb539103d529
║  bad68ace6128ba06d76ba3084c5fe26f80bef5173f30a917d11e8cd37cf282de46c43541610760acef4878fc4cbf3951c8bbe22433b63cb74fed086e458199cf
║  48ea7add209dc6ba4e05d77340fe2043a4fcaf2cf9971b2b78f391b6db507d96347a55f771acd2ba2d94d0141563db29f25d5023226d638da88da34677f2b1ff
║  247f44a399384d621341529a3e62c26d2816abc99e9b70f731b98120d3d88d6472c6d1da9a267af139081365f2fa46fadf48343cddeac8bb8acceac3cc2af419
║  bfbf51053ca65da4367cd14756052d2bd832a0deed7a9ff3d54c5b22712f82f3e1e54ff761bef30dd9732539de9c74bf17e6aa4c429addab27dcc1be76fe6cb3
║  0b287c4d26db41a798fd83a3fd95971b3c8d6051732af3a4c6e865c729fd832be7e14d94f0716cdbc1ab280bfe73a369efc8369ee7bdc14afc38a1e3aeb5c21d
║  5ca505448997e5aecab25fc10ba1dbb71829d30e4afab7078cdc3e6fb6bcf54ff45d699a3fac8908df5f0461d153319f0d9ef1d11e42669f5bacedcf8e7ee68b
║  389aeaa99423127af45ffc74a7a9172e3f59323693a71f872372793176c49b754b412a6c7ed63aee82a7c29fb33a2aa875559fa81af3f2cdbfa5468562ea67b1
║  f7f8c44e89be0ca5e67e6f7db161384f902077184dde6b7b41d4ce2777896f526119464efa0065b2fed2b37e5858cc233bec0013b1dc3effc622417287db41d1
║  69f1f88f689c1bf45db7559aa0c21fc7587d43a1c3e330592f1cb95143eebcfac0eebc704c2cd01ccfa1a776b2196287f1f8d82f59ed08c2cf30b37fc8ef2747
║  a9826bb95ac5f3077b0ff3626597dba7f11018241f5e59ad1449d4d762ffa3aa70f710e082ad41ee2992154a635cb39740fe4b2ecd54e5b5a91f32408f8f2674
║  002895ec3c509debcba096dcbe136c2612027a721f684da360e476036205ddd7a585e646a6c70aaacb4629e56e869a6d6e545f8ef254be699d9919b67092ea49
║  3e1e53c8872e56bc54aa90d5701be5a8ea6a41bf4291197c584becff0cb2cfaa561af164b568f939b703837a41a4ac4220e50aabda05a03271cd0909148e9f8e
║  fd810db23b5ec2ac274e06566ebb2990de230da8c3b64903ae9a5dc333043b0c5b53ae114d871985311f22f69dacab55c4471cccb9e4a16329cd474e32290388
║  a8172409ca8123a60cac138ba8486f82e7fd0f1428e1123e847fde3330f28feaf897acb881405badb3556d692cb09aa48dde6f525b28a10b7d4db64f268430d1
║  b99b686fe51ac05c5b234ec9d3e788a44aa349b99aa672bb54f61e4e2e11919dcec9d2a0abe6232815bdf711f420c1920c0e28dcfbfcd2047b3b17889d1d8575
║  84316d332a101011f6e0103e78a03d5f5671f8e90f409761de08ef9a5bc40483597b06a9a097ab00b2d73f0ca96815acd02740950bdecb70fd3a588069639865
║  9126c85df7af8a95202beb998341650002c678c1b06b0399e4542039665cb3b0887f7bcacb1a54978297299fe1f69d5cfb27ecffcba17135e515f0282cbf4fa9
║  9965b80476fe8587875ebfa1af7bb771ae0d28365580f2265e7d15d243cdb8f2dd46177d0c95eaf1cd7619b905d20c39aa486134d40928b700bbb1ee52510421
║  9eb3037a274fdada312cac7724fba196373eeae227ef77fae8b8050add56e5fbe53f7a7d63cf7f4224739b32e0deb65f7dd08c4669ba114ab01bb3b25dfbf9aa
║  9ef18195db4dcfbf1ce23ae9bfc72b0ef9db58e8234586c1496be85a3a2bbcfab923db0ad6bfee62cd02ca8021bec15e3f2de1b6b28b2b8d157f9a2417445c95
║  42c57c5b608782ec041d1bd9b646cc192cc6e3cbe0b62fad937db0fb179e7f99fc811918d94f37e6fd6ef3fbc1b3daa1d34a1492cb878a53d90b3cb973f5e839
║  aaba6188e047f75b7582f5ec09be0599f8a7985b8606f8b37e71478aefb31155d01c8069876bcdfb281724de73159176f9ee04761e269a2f2a4aca36113f67d1
║  cf00a71f09afe40a03d632d2825a8f66732f29899cb9e8a1f56101fd4a2840335215efd36869b0b7e5863a48cd1ccd7ecfe21aa5e338f98ab9786c50c8d8efa2
║  f9ce8df18c27e884e345cbd1138987784d78b6101c70f1e5921837674dfb8be624867ecf8064f64f126d8bbbf25489e339b85ef55b7b8be28c76682dec20f966
║  848178313ec45afc8e31b15c20c4b8f4af21adf43556dc8078b5b5ecbc429e20082e7b688f105da72d36cc3cc966d25edd0979820b7890f619c5515c68d2b2c2
║  2dbc8bdd3177cf4cab83cef154bda2a7048780c980bb0162bd98e637ed063ed3ad362f6fd73ed1b36c1fb4cf73970dc1e3a29424c69f928c9d07fa69622c2459
║  1dd091769cb7e60c5511f98bb7221d82fbdd13bb301f160c7079f2b8bb1097da6c7279191a4a05e50d5da5bcfabd32008fde8ab8fd662d4a8391468c59880752
║  01325985eb2d0e4934e0ff40581c259a90f6fafb84a0008619bf315a8b8d64ba8b6af5a4c986e835e664304a04f1295ead1f4aeb46ee88cec8749f197f03f95e
║  b3668764acb05f70d1305c9faca57a894f4b0709af64f750e254e346f93c65d94297345535c88b03b79e692888b475e88ba8f73f8bf3af9636bfd7efa787f6e1
║  ba5c707f9eb4bf74c8b5470ef64e3efac122829e427fbce6ebd6ee71589750ad478c515a07a1cf0ee875e52b40dfc4580fe64aa157059e361503249d5b6c3b74
║  010ae2e3f86a9f09a624ffa921187b74885c548ee050ba5da77e44f06f35a8f869e756aeba05a55da438179ef1a5c49d43ef51b00b319d8560ee439464b88036
║  08668dd34030904d12d7231071b72442fc83f35a0ddf26355cda0c5af84c9cd4d0cc85263c424eeadebb685f67d437946b705c32a4bc019458466c6aed4f6481
║  45e519b226506975d2bc0a1fc8fe9bbc95ff3975851bcb8d5c085910022fee5263b97f4c989fb4a1fa2ab6d892dbe39b4c022c071e75bf10549afacaaa3c0de7
║  274fefa9df67bf682572ecb7a9db1cfae342928304d7c5e0ddbdbddabd82e6698a1700a1e8df9b2b3c1ac00c854845705699a32c07ca94375db53fab5ece17e0
║  62dd53298e5928f0aec78e29af9b7c7fe827c33a6d9564a8fc3fdfdbc3e9586b81aa536d9553098fbbaef902598aca4b5f28711baaae7be545a1335a0b43c36b
║  f59805cf0b0d68760f0fba8997b49f3b57decaabbd156ef81557fb972d77659f8855079e1bffcfa9ecf07fecbcc61f5b9e41df78065809bdc12cef5dd372d508
║  4d2cb8cf530e9cec8fa36aa3e4ece0d46d620c2d0da5a484d1d046fe82c0e6b97eff0df4a45f7efbf4fcf35f5e414496256789d080e010deb50814aa17196a48
║  0fa3657fa8a19e690f38163fdc2e622d8df8e51e5c436ab5aad5d7235b3eb0185db63c482ba62027cbd657f109794eafcd643117e1f5ec485385c27b01fffb90
║  1f212d2f36404a6284c504326388a3d4091225425282cae4ee143e4e8bd7f6173da0a7cfeb2d3d4b5365687a819ca5c2cfed0f1e253c49686f9394479caac1d3
║  e8f0f200000000000000000a10191f25323b43
╚═══ 1 ═══╝
*)
