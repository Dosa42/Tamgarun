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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  bd01aea74e6a15e63fc05e197d70329f472576bec3e9f14966f6f4e54f4896238e8f952323d7a4f1a961e2ca4578f3e67b459d1c1a698e55fadeb98e9e8b9806
║
║  f60ce6e9ac7ddfa0edf04b335b775ec7eb8c74eb4346ad53b0f8132fa9f455e89c8444f1f9cec4d92e7a224974c180d7bdbd8bf4195ae0587c6ae0ef25eb71f2
║  fae5d2b5649c0a6f7ab8201edf797367e495cae2d90e2f208fbf23e3f3d87099e8c283449ece2ca6b4f0535c8349d7755b79a1af2add870b65dc36f22bf21db3
║  6039ab5c9b3b87cea55a5462f13821dd97b9c17de6c79b8b85e9b3dd5d862590a17b850e076f0e1dfceb66682641fb0721d365ff69dd6b005009fdb9efde92e3
║  5b8b12c3965f5301941f0cf89645c14e9eb377f9c3f8e08b3681f7d3ca03e8da83ba20e0cc599ae4f3e471e145f114c45f15915e57dfc56080be45a702168414
║  6d572a47828118817fcc53996ced7fbbb47aadc2c80ff1e82304951832492dc7d29c2ccb5441abcb4106955dead2e0dac63882c562d9c70f5de8910a1d8fa577
║  ef5a4c2607814cd485657632c9c066cabfd0e6460aeb3e30e0f86a62370f3beaa4785ab4a23b36b22582df8cc74e2d9e0c50060bb7b3b5c98221efa8740ee70b
║  a7277559f2d24e72853499f8190e62933ff0725c9f691139ac4444bc08d3c3e14153d215f4c48bd7376d0a98091c4ccd22017ebfc5377c95107422fafffd2526
║  7ab788743b235c6cfdfed92a3d9e9708a286c8827f7a409e7cb58946da017becbce0619f5f5479b25ed252dceceac5915ba1f3dfe596164860e454d98023d8df
║  e51d6f544f6e180ec29471c01e9f649a3100cc70d153b9f75555600864ae830040bbb346f780e56d60cbf354cd361aea40fd6fff3405180aa84f9701d9c1683d
║  f61bede75c4f726b94467bd8f8903d574c596d1c07fb4dedee93363fa7333697a02b0ac5b84146e1dec02b4282ff4e9437a826f50373572d03f6608faf321f30
║  7e7e451bd3e584033eaa383f5eb64493037fdb6d29a369c7430c13039271994276e260aa9e3a6fbd2db5ed8653f167184281fbc8e1cf7653ccfd049d3b0f78f6
║  84a8b2cf56c8a3f79d250ebcc5b7ef422f53eca861fde6ea5fc43599214bcb3fe77e1844e04aee1234b06dbfd5071063d16e565f10280acf002f8be7894cb6fc
║  2ea9f6ec7aa225b27d7b0a7d5666d28ee6095fd286a5dd00bcae1e0f718d755551de29335f131221955d1c22707ca1177ea15a4df6c0f8cd5527bdc04697f263
║  86ef230eccb427809cb208f056f25ae899a40f77a7cf13a0fbd81192993694fc76b1bc520b1d6aae44e445743340a543785aeff0e48705de69a5468951d3efa8
║  45a25c34e16155bf8a7e17e331bf5f6e7736891b2e38a661fc8490d435080f1c3ed548d3636f38ef3aaca4337945162f71868c15974f0721af58515c7b4b7f2e
║  d34b65702dd2ce075c8a1610e0743ea5260bfd99338489170e18a03d27420596494420737cbe2dc766e8566eb1bca2dc882e639e35c17be9f0d2e1d4ae135dc2
║  58766d8683a27adb32302fd351bd6c3ec80544cd16d6d04c78ba5b1a0f706d79c0e7c25538fca5221a53df73c8b95f555648e7fb49783f4100daad52859729f0
║  0259c802aeb77f15e8ce4a73a64f55b42895ddc96ad90a167e4b10715ba32c19019b0be77d917ed603ca74c2dff0bb23b35109e68fe1eea7a0cff7ffbe89fb92
║  3e301e1ff90a548bc343919522b951b7538ea7a38907c39a417099f3dc267e5389e6552d0663da880bfbe19d7f15178c7138a5817836daf199d1b5b3f1ff969a
║  f0c5f81d1ed67413c5f9d6058d07ae2ab14ac2752580a85896fcca5ae48a38fda4c7e7dd3f69bcd8bb651fb4d6158803f10f1935d18c261651ec121680c4812e
║  0757aa38f9fe26256de37355e5694043bb9556bc9cb5ab85258b3f33f8229ba5957946541b8582a6dbefc20dd01485ddab3805498ce4fcbd86fe10cd3e625cea
║  42d972528e5d2d9e2f68ac926cac75dca404d356ba92b8df95b62d013ef76c2fc54c6f1d02ae8bbfc809f02bcdc46ae05c4a44d63f9599aec873aedea0698220
║  5e8389c5a557f33274877c44f569e6cd92526e9b4fbb46d5468fe58d39b68a44827a5d3f1319689ec7966567a0c36b57d66b7d57456a18e2f1692903199cbcbb
║  1d28542e7ce6425c4d1d728bef0f11359a677e5599a3c8b50960643afe5a3c9468f77659f212c2060bd67f0ae4d57013d7b6d0381b661117a25acf2616833eba
║  194182aa6b5b827aba823d8767e20fd0e87d5c5322e033c854d57aafbdc73da020d58e23f7794cc44e814968594c0c073ca8d8154d5f3541dfef3c6a5a8f165e
║  b50f0dc0c4788da3a0e98b2d15c7e50f6276b8564889de743cb68d88cda95aa2328aef7b6c89a89cb4182a3ad01b8983233b6f1aeafa69a7236b84339ac83462
║  4a1f8eba18d3421c236f11d7f8f383566b24c30e26031115db39607f0849eebfff918662c232808cd91f2016a7cd37fe87a3620d09eb597b9601d7cc1d9dfef5
║  234aa4acaf9ae1354523d950e2cf9a6671a7372de80c7aa8c28d721e179c168188645fb04638ba100dbf0ef77ce8341749ad50c319a5634f095f0710e3a69e33
║  a3c490436655c881dc6978f3a71857cd33eb88ad3ae07a0335c2c47229760658b01c41f25744a128fdb783df1b252ed0ffc4015f3ffd0ad9f27e677828136673
║  3a738cf139703f81407f86e4dcbbc4f37715ed5fe53ad7bd89d33b532b0cfdd389130f6f88322181f0d7acab6afebc03e2c775d96c972c5819c70788aacbf6c7
║  66651a02b52a3b36dae388a7c340d00feedbc558a1f497364713304c06ac3cd9ced522dd7ef6c93d660e9cb3e2618e7e83204d8a04fa70d748a7df3435d66453
║  560ec9f9ed3f9ee699ef1a11f33eebfe00d46d00c597eb6acb1e52c090b92e7b0295c664934f90ccf67c9b42ee7977c3abac5649f3894a44905ff03aebf5be63
║  847bb07c4d193ef5d6b8e4026ce3a9e044e33f1f16e11fe7171c1fe546cae3f8c1a56d84b9b8028eff2290a4c789a3d59402e17fc66c1d920809c3ec65dcd417
║  373ca44ed9c47009ee96aa48518d1ed4ddae3c9dfe1083134cffed5b993d33336e39bc4c3adddd26ccc86ac9842698c2f8caaa9c16f3606b0d9b3486a718138b
║  2ecb0352a5f1da1c5a75fec80a76c5baff2f093044172abd93a1393c7e99a1a0c0bd03c154f90cf7ca91902c512901d67a5711403cca00cccd37440ecead5fc7
║  3b01e797af42ffa9fe04c778b5d616a9a88cd62ab982cbea7049fba94da14b95471fb0d4900278eac079a7ea3b029e311a10291e12a64768a283e79213e5136a
║  c12c271b24e2a80284e8940e78571800c9da929609d9018440b0a45941dc73303b3676c2f23c40beb2ddef8430c60c198c276483b22a8744188643a0cbc6f877
║  ac5d73af4f335228d4427b27f25acecec49bacdedfa6d8e39560970e86f849a10058d7259465173a5f73ad4ad2a87a10a29fa18eb75b1469f39d20bef7c5cdf8
║  11572752fefe8cf68d1163162331e7a11cdc43bafac74462258934aa04b74638217836772adbe9d9fec6c0b2f532273643dfb7dc283e447573cd305abe0615ea
║  00208adb1101fb673d6c32e3174f8e632041294d6d277523737736ae94503e95a1834d781d4737c89d642e71c2e2e19fa62fc232a0792d2da27bd39b22cc2199
║  b419c77cf9b5f4c5557361f6675c3781b7645068530b68ac1a75b111793c2308358b64337dbceeef59b71d58190a2a565def2d03a0f3b1bf6b0d97f7e3b60259
║  3213651298a9ccf254e8863d00b0dc56f72888cde4383216e610aa6ce14950af61d4e341786c379e43724e6bcfb3113c676675cbf38f2fad7f8125ca70bee267
║  4cb846ca4a216467aed1d23fcac4f5d76d8f81579dca39786b64b1302eeef1269287d3d98c79071621a629a87c490dfb99c80dccce198455c8deff41545c6bf6
║  b80681f53b488b03fdf2b38c31134bfd9c9178b52e222b48f1ec1e59686d0e2a7bd12bf452e62ad35cb83a19aeb7f5cfcd5f445974b7f5197c6f5f3e92942b71
║  f05c1cb907b172b9356c03f7128fd4ae3e0716497da7500191961d3eb5b8a4a2c439aa1d79f44ce1a65cbd759c47c1b57c4e3e386e8f485cbf49c4c253a464f8
║  556b195207e38c76ec985a4227347fcc766c06b44aa4e36d7b50d72c2bcd5fb98e989e939cfd9c7f9992429ee10f56d36e672e68dbbca7c8ad8adbde017dfa79
║  c2f88cbe7383aa643a57399a7af5b71b0b90a2217dac72f574d9974d2100a486c4e23ef1870cbb0506412b0e8715175885f6caf742e99645f33a2bcfc0d445cc
║  b3fc24160297319dd89fc382f88fdb29a3505668b86fd852af252a1c515f822c78328de5e7dead1b1bbfe426543f83e7c13f018385a7b46f31948717d9e8c58f
║  53bdb8d708d1b51d3bcba6b7178c4d1bd4e09e27977c7a4afffdd47ab21760d5f72f4207a3c661136cbb6ce454dafe5eb67ea692d89a5256622f2d3d9e3cad28
║  ee5e3bf5d724ee5fc1c323d61e8afae2c735099f0df166204d3db63b8e3c5dccd7883463412c4b0f64adda6c595bd96fbf8be0abfb7529fa0d68009f3082d0dd
║  17f18bfc99f7ee5f595fa48d24b6d82a92b50072eebb6b886f2f937f11c704afdf7e828d386ee655351252433d1a267987b236b0ec50470a18e5d64e1d98e5c0
║  f608d7788730deaf2628c2bc73eb72a8206def4bc80ac7000a251b7b8e74d8c6dfc5404d2713b193cc62309b22fb7dadfd398a002b784af81d04649a9786c99e
║  952b2e2b763a04c2f96f0f144867e3e74a11c38a50e4b5713ea8ffa046eb12152ba821fdb760c9da62f25166f65dd43979b71ee31dbb9aaf40f4bfce87548cd9
║  c5d938356e47809fc0e68760f574cb97a42f6511d4a08407d516339e83654025a3c0b11cd10038ba09af9543abe4b5b8eceba00abce550c6e0ad8e28a8965dad
║  2c39a2ad4ce9b2c5127a73fd5c9f30f18ec3c4a6e93eea3b4eaaa238b1086380926d1ac46d295678766e8f59b99d402d6d0e9014c4955d89e2b424272a20de72
║  e51f37e8f1fa4b1600fbb293904c48457afbf45459b5e7b01533ba7024812c7c1427f7bdc487efa8a49f232ddfd9f19c03167e9f26d9e0e0045d6c772dffcc92
║  ec3fe7e906dad540eef1953c6201d7c1b69f9dd0bd19593b61e07e4e3a79428fd4702669e79d28021290e4fc12bad2fb65b627ac9db0569e3119ab714db06290
║  64b34b716873debaea0c01fd6c841f3fe22ab8b5f251169eef33a913a844df28a7909ca3ff74c0e5ef6918f4eddbbf8ec540c4131fac042f85cce393ae3e1335
║  d6a401f692bd4a3fa6a922ab5ab64b4ebfacc0f92d8a207bb7c051d1fe9b4be382be94afaf960388264280fa376ec566e33e3ada97061289e9dc809e585f9647
║  e6a2280c692e4d5d0e1986c0c9f2913e7f563f19d2b5732e2096617e63cbcc3e18237fa20c0823bb99eb2490002a858f07e894e117325f6fa6becc143299c0f0
║  84c3b5bf70e438ede51a26422198b494d456aee849dacea5ed1c4c974f5dca8f9b9b3589ecb16cd3d36600dd09961a5e7784ef790ff57a962147c3a39d60bc83
║  8adad90acd05e3b05a64368dca5da2e849518ee6243913e4e531a5a02354cbbeef46c00fe2b8660e29a6983fb50d31f76ae6a0fffe34d01af9292869711145db
║  98f1816c666474fa29057b16e92549a9fa2c2acbb4b23ac9688885e56b001bfd7038d915c1d3122b1e6e1a6f075723e46057b3b86345fa84b03e20b54118fcbf
║  8880ce6438f0127914d12ddff318e3e2482f7791382d3a0b4e2b350f1767dfa61283b1dfd6e3729b5447318ecbe5cf29a4981b4d58d9d32880474fe08520542f
║  b67ec95346a9bf0da2479afcef2ca379724f2de23059dca2e3864ebb68b7c9c9a2a74b2a67da71f9c06c8db661d196869e0f9c9337a54e24942bf404f249468c
║  c88b1b02138a1eb98aa3cd4939f49f2bd176be86959416eda06afaf837a6cee41df7e333a09a2f79adcae548f788033c35554e57e8628e5f97057897b4392e71
║  60d5730378da1e40b4cd012682fd240f780fd52149de73e9ad3f8f0e9f230551e47bdfda07a7acb6f403f68b2723311348ff975846f4df61ae26d4d4bdf4301f
║  d1c4b0eeabef46d3e20162a7015bcde946984e32dd12356a0a58e8b029dbab5ee2ec6f7b8440b08999b9d85b0fb01fcd8b6138950e45afabaeae4ba57387c721
║  0f2f9023b2dca9b8f56c6c8bf1a16116adf6fe6997074ff67432cccc5aab72727915ee234fd6bc53dee7fd498bdcba8d6d0b55a97d4d5f8da60dd6b329eef4f9
║  7dba78be6117db37faa9eb9f23e13c975a290ed78e19ba3206898097d7039c61f1f48cf58f7192a1d610fb1625a0035aace9fc37ae4c269fc4ed5c452a98977a
║  cfa961055e98f62bdf401324d15f98fb5fcb50ba3bc21482f4549c3d797572412538521ff619471947c7dfa69f8d32124cf10d70c619d6d6f54feff32bf542f8
║  8697c1ea0814357277b2f11161798e8fd9df707b7d92bdbeee2441a6ff13191a22424664a0b7182f57677f9daed7ee23286e708bebfc00000000000000000000
║  0000000000000000000000040b12191d262f36
╚═══ 1 ═══╝
*)
