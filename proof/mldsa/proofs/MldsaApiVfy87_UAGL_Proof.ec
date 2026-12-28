(*
UAGL ─ MldsaApiVfy87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The exported verification functions of ML-DSA-87 *)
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
  MldsaApiMu87_UAGL_Proof MldsaApiMem87_UAGL_Proof MldsaApiOid87_UAGL_Proof MldsaApiSign87_UAGL_Proof MldsaApiVfyMem87_UAGL_Proof.

lemma avgeo0 sig pk z F : avgeo sig pk z F =>
  1456 <= F <= z /\ bA_87 + 163888 <= 18446744073709551616 /\ bV_87 + 108800 <= 18446744073709551616.
proof. by move=> h; have := avgeoP _ _ _ _ h. qed.

lemma av_objs sig pk z F : avgeo sig pk z F =>
  to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) = bV_87 + 106560 /\ to_uint (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) = bV_87 + 106496 /\
  mu_in (bV_87 + 106560) 64 /\ mu_in (bV_87 + 106496) 64.
proof. by move=> h; have := avgeoP _ _ _ _ h; rewrite /mu_in; smt(av_mu av_tr). qed.

lemma mu_hdrV m0 m sig pk z F (a b : W8.t) : avgeo sig pk z F => keepV m0 m z F =>
  mu_in (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 /\
  keepV m0 (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) z F /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b)
    (to_uint (u_lea8 a__dsa_hdr (W64.of_int 0))) 2 = [a; b] /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) (bV_87 + 106496) 64
    = bytes m (bV_87 + 106496) 64 /\
  bytes (storeW8 (storeW8 m (u_addr8 a__dsa_hdr (W64.of_int 0)) a) (u_addr8 a__dsa_hdr (W64.of_int 1)) b) G_ph 75 = bytes m G_ph 75.
proof.
move=> hg hk; have [#] *:= avgeoP _ _ _ _ hg; have h : bA_87 + 163888 <= 18446744073709551616 by done.
have [h1 [_ h2]] := mu_hdr m m z F a b h (keepA_refl _ _ _).
rewrite h1 h2 (at_hdr 0 h) // (at_hdr 1 h) //=; split.
+ move: hk; rewrite /keepV => hk x hx; have := hx; rewrite outsV => hy.
  by rewrite /storeW8 !get_setE ifF 1:/# ifF 1:/# hk.
by split; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 /storeW8 !get_setE ifF 1:/# ifF 1:/#.
qed.

(* mldsa87_verify_ctx: M' = 00 || |ctx| || ctx || M *)
phoare mldsa87_verify_ctx_ph (_sig _m _c _pk _sp : W64.t) (n nc : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_verify_ctx :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_m = _m /\ v_mlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_pk = _pk /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\ inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s
    ==>
    res = W64.of_int (vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n)))) /\ keepV m0 Glob.mem (to_uint _sp) 1536 /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4; first by auto => &hr [#] _ _ _ _ _ -> _ _ _ _ _ _ hc hn _ _; have := inp0 _ _ _ _ (inpV1 _ _ _ _ hc); rewrite len8 uK64 /#.
rcondf 4; first by auto => &hr [#] _ _ _ -> _ _ _ _ _ _ _ hm *; have := inp0 _ _ _ _ (inpV1 _ _ _ _ hm); rewrite len32 uK64 /#.
rcondf 4; first by auto.
wp; call (vcore_fr _sig _pk (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 0 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) m0).
call (muV_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c _m
        2 nc n (MLDSA87.H_tr k) [W8.of_int 0; W8.of_int nc] (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1536); wp.
call (vtr_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) _pk (u_sub _sp (W64.of_int 80)) (to_uint _sig) (to_uint _sp) 1536 k
        (bytes m0 G_ph 75) m0).
auto => &hr [#] 9!-> hs hg hm hc hn hk hsg v_fp0.
have [g2 [g3 g4]] := avgeo0 _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [o1 [o2 [o3 o4]]] := av_objs _ _ _ _ hg; rewrite hs hg p1 o2 hk (keepV_refl _ _ _) /=.
move=> mem safe sp' [#] h1 h2 _ -> ->.
have [h3 [h4 [h5 [h6 _]]]] := mu_hdrV m0 mem _ _ _ _ (u_trunc8 (W64.of_int 0)) (u_trunc8 (W64.of_int nc)) hg h2.
have e1 := keepV_bytes m0 _ _ _ _ _ hm h4; have e2 := keepV_bytes m0 _ _ _ _ _ hc h4.
have [m1 _] := inp_mu _ _ _ _ (inpV1 _ _ _ _ hm); have [m2 _] := inp_mu _ _ _ _ (inpV1 _ _ _ _ hc).
have hc0 := inp0 _ _ _ _ (inpV1 _ _ _ _ hc).
rewrite g3 o1 o3 o4 h3 h4 h5 h6 h1 e1 e2 m1 m2 (t8c nc) 1:/# (t8c 0) //=.
move=> mem2 safe2 [#] h7 h8 ->; rewrite h8 hsg h7 /=; split; first by rewrite /dsa_msg size_bytes 1:/#.
by move=> _ rr mem3 safe3 sp3 [#] -> h9 _ ->; rewrite ldrsw_vrc h9 p2.
qed.

(* mldsa87_prehash_verify: M' = 01 || |ctx| || ctx || oidph *)
phoare mldsa87_prehash_verify_ph (_sig _m _c _pk _sp : W64.t) (n nc : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_prehash_verify :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_oidph = _m /\ v_oidphlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_pk = _pk /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\ inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s
    ==>
    res = W64.of_int (vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n)))) /\ keepV m0 Glob.mem (to_uint _sp) 1536 /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4; first by auto => &hr [#] _ _ _ _ _ -> _ _ _ _ _ _ hc hn _ _; have := inp0 _ _ _ _ (inpV1 _ _ _ _ hc); rewrite len8 uK64 /#.
rcondf 4; first by auto => &hr [#] _ _ _ -> _ _ _ _ _ _ _ hm *; have := inp0 _ _ _ _ (inpV1 _ _ _ _ hm); rewrite len32 uK64 /#.
rcondf 4; first by auto.
wp; call (vcore_fr _sig _pk (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 1 (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n))) m0).
call (muV_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _c _m
        2 nc n (MLDSA87.H_tr k) [W8.of_int 1; W8.of_int nc] (bytes m0 (to_uint _c) nc) (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1536); wp.
call (vtr_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) _pk (u_sub _sp (W64.of_int 80)) (to_uint _sig) (to_uint _sp) 1536 k
        (bytes m0 G_ph 75) m0).
auto => &hr [#] 9!-> hs hg hm hc hn hk hsg v_fp0.
have [g2 [g3 g4]] := avgeo0 _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [o1 [o2 [o3 o4]]] := av_objs _ _ _ _ hg; rewrite hs hg p1 o2 hk (keepV_refl _ _ _) /=.
move=> mem safe sp' [#] h1 h2 _ -> ->.
have [h3 [h4 [h5 [h6 _]]]] := mu_hdrV m0 mem _ _ _ _ (u_trunc8 (W64.of_int 1)) (u_trunc8 (W64.of_int nc)) hg h2.
have e1 := keepV_bytes m0 _ _ _ _ _ hm h4; have e2 := keepV_bytes m0 _ _ _ _ _ hc h4.
have [m1 _] := inp_mu _ _ _ _ (inpV1 _ _ _ _ hm); have [m2 _] := inp_mu _ _ _ _ (inpV1 _ _ _ _ hc).
have hc0 := inp0 _ _ _ _ (inpV1 _ _ _ _ hc).
rewrite g3 o1 o3 o4 h3 h4 h5 h6 h1 e1 e2 m1 m2 (t8c nc) 1:/# (t8c 1) //=.
move=> mem2 safe2 [#] h7 h8 ->; rewrite h8 hsg h7 /=; split; first by rewrite /dsa_msg size_bytes 1:/#.
by move=> _ rr mem3 safe3 sp3 [#] -> h9 _ ->; rewrite ldrsw_vrc h9 p2.
qed.

(* mldsa87_verify_internal: M' is given *)
phoare mldsa87_verify_internal_ph (_sig _m _pk _sp : W64.t) (n : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_verify_internal :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_mp = _m /\ v_mplen = W64.of_int n /\ v_pk = _pk /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1520 /\ inpV (to_uint _m) n (to_uint _sp) 1520 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s
    ==>
    res = W64.of_int (vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (bytes m0 (to_uint _m) n))) /\ keepV m0 Glob.mem (to_uint _sp) 1520 /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 4; first by auto => &hr [#] _ _ _ -> _ _ _ _ _ hm *; have := inp0 _ _ _ _ (inpV1 _ _ _ _ hm); rewrite len32 uK64 /#.
rcondf 4; first by auto.
wp; call (vcore_fr _sig _pk (u_sub _sp (W64.of_int 64)) (to_uint _sp) 1520 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (bytes m0 (to_uint _m) n)) m0).
call (muV_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) _m _m _m
        0 0 n (MLDSA87.H_tr k) [] [] (bytes m0 (to_uint _m) n) m0 (to_uint _sp) 1520); wp.
call (vtr_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) _pk (u_sub _sp (W64.of_int 64)) (to_uint _sig) (to_uint _sp) 1520 k
        (bytes m0 G_ph 75) m0).
auto => &hr [#] 7!-> hs hg hm hk hsg v_fp0.
have [g2 [g3 g4]] := avgeo0 _ _ _ _ hg; have [p1 p2] := sp_sub _sp 64 _; first by smt().
have [o1 [o2 [o3 o4]]] := av_objs _ _ _ _ hg; rewrite hs hg p1 o2 hk (keepV_refl _ _ _) /=.
move=> mem safe sp' [#] h1 h2 _ -> ->.
have e1 := keepV_bytes m0 _ _ _ _ _ hm h2; have [m1 m2] := inp_mu _ _ _ _ (inpV1 _ _ _ _ hm).
have [n1 n2] := inp0 _ _ _ _ (inpV1 _ _ _ _ hm).
rewrite (uK64 n) // g3 o1 o3 o4 h1 h2 e1 m1 m2 !bytes0 /= n1 /=.
move=> mem2 safe2 [#] h7 h8 ->; rewrite h8 hsg h7 /=.
by move=> rr mem3 safe3 sp3 [#] -> h9 _ ->; rewrite ldrsw_vrc h9 p2.
qed.

(* crypto_verify: the empty context; the program uses the low 32 bits of siglen and mlen *)
phoare crypto_verify_ph (_sig _n _m _l _pk _sp : W64.t) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_crypto_verify :
    v_sig = _sig /\ v_siglen = _n /\ to_uint _n %% 4294967296 = 4627 /\ v_m = _m /\ v_mlen = _l /\ v_pk = _pk /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\ inpV (to_uint _m) (to_uint _l %% 4294967296) (to_uint _sp) 1536 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s
    ==>
    res = W64.of_int (vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296))))) /\ keepV m0 Glob.mem (to_uint _sp) 1536 /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; rcondf 8; first by auto => &hr [#] _ -> h _ _ _ *; rewrite and32 h /u_eq.
wp; call (vcore_fr _sig _pk (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 0 [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)))) m0).
call (muV_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) (u_lea8 a__dsa_hdr (W64.of_int 0)) _m _m
        2 0 (to_uint _l %% 4294967296) (MLDSA87.H_tr k) [W8.of_int 0; W8.of_int 0] [] (bytes m0 (to_uint _m) (to_uint _l %% 4294967296)) m0 (to_uint _sp) 1536); wp.
call (vtr_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) _pk (u_sub _sp (W64.of_int 80)) (to_uint _sig) (to_uint _sp) 1536 k
        (bytes m0 G_ph 75) m0).
auto => &hr [#] 2!-> hn 5!-> hs hg hm hk hsg v_fp0 v_ml0.
have es : u_and _n (W64.of_int 4294967295) = W64.of_int 4627 by rewrite and32 hn.
have [g2 [g3 g4]] := avgeo0 _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have [o1 [o2 [o3 o4]]] := av_objs _ _ _ _ hg; rewrite hs hg p1 o2 hk (keepV_refl _ _ _) /=.
move=> mem safe sp' [#] h1 h2 _ -> ->.
have [h3 [h4 [h5 [h6 _]]]] := mu_hdrV m0 mem _ _ _ _ (u_trunc8 (W64.of_int 0)) (u_trunc8 (W64.of_int 0)) hg h2.
have e1 := keepV_bytes m0 _ _ _ _ _ hm h4; have [m1 m2] := inp_mu _ _ _ _ (inpV1 _ _ _ _ hm).
have h0 := inp0 _ _ _ _ (inpV1 _ _ _ _ hm).
rewrite /v_ml0 and32 (uK64 (to_uint _l %% 4294967296)) // g3 o1 o3 o4 h3 h4 h5 h6 h1 e1 m1 m2 !(t8c 0) // bytes0 /=.
split; first by smt(W64.to_uint_cmp).
move=> _ mem2 safe2 [#] h7 h8 ->; rewrite es h8 hsg h7 /=; split; first by rewrite /dsa_msg.
by move=> _ rr mem3 safe3 sp3 [#] -> h9 _ ->; rewrite ldrsw_vrc h9 p2.
qed.

(* mldsa87_verify_mu: mu is given                                            *)
phoare mldsa87_verify_mu_ph (_sig _u _pk _sp : W64.t) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_verify_mu :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_mu = _u /\ v_pk = _pk /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1520 /\ inpV (to_uint _u) 64 (to_uint _sp) 1520 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes m0 (to_uint _u) 64 = MLDSA87.Bytes64.to_list u
    ==>
    res = W64.of_int (vrc_87 k s u) /\ keepV m0 Glob.mem (to_uint _sp) 1520 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (vcore_fr _sig _pk (u_sub _sp (W64.of_int 64)) (to_uint _sp) 1520 k s u m0).
auto => &hr [#] 6!-> hs hg hu hk hsg h1 v_fp0 mem.
have [g2 [g3 g4]] := avgeo0 _ _ _ _ hg; have [p1 p2] := sp_sub _sp 64 _; first by smt().
have [o1 _] := av_objs _ _ _ _ hg.
have hd : disjN (bV_87 + 106560) 64 (to_uint _u) 64 by move: hu; rewrite /inpV /inp; smt().
have hm : forall x, mem.[x] = if bV_87 + 106560 <= x < bV_87 + 106624 then m0.[to_uint _u + (x - (bV_87 + 106560))] else m0.[x].
+ by move=> x; rewrite /mem o1 // memcpy_get.
have h2 : bytes mem (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u.
+ by rewrite -h1; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hm ifT 1:/#; congr => /#.
have h3 : keepV m0 mem (to_uint _sp) 1520 by rewrite /keepV => x; rewrite outsV => hx; rewrite hm ifF /#.
rewrite hs hg p1 h2 h3 hk hsg /=.
by move=> rr mem2 safe2 sp2 [#] -> h9 _ ->; rewrite ldrsw_vrc h9 p2.
qed.

op [opaque] keepVH (m0 m : global_mem_t) (z F : int) = frL m0 m [(bA_87, 163888); (bV_87, 108800); (z - F, F); (pK, 648)].

lemma keepVH_step m0 m1 m2 z F : keepH m0 m1 z F => keepV m1 m2 z F => keepVH m0 m2 z F.
proof.
rewrite /keepH /keepV /keepVH => h1 h2 x hx; move: hx; rewrite /outs /= => hx.
by rewrite h2 1:/outs /= 1:/# h1 // /outs /= /#.
qed.

(* mldsa87_hash_verify_sha512: M' = 01 || |ctx| || ctx || OID || SHA512(M)    *)
phoare mldsa87_hash_verify_sha512_ph (_sig _m _c _pk _sp : W64.t) (n nc : int) (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Api.f_mldsa87_hash_verify_sha512 :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_m = _m /\ v_mlen = W64.of_int n /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_pk = _pk /\
    UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\
    inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _pk) 2592 /\ disjN pK 648 (to_uint _sig) 4627 /\ disjN pK 648 bV_87 108800 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s
    ==>
    res = W64.of_int (vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 1 (bytes m0 (to_uint _c) nc) (ph_sha512 (bytes m0 (to_uint _m) n))))) /\
    keepVH m0 Glob.mem (to_uint _sp) 1536 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
case @[ambient]: (avgeo (to_uint _sig) (to_uint _pk) (to_uint _sp) 1536 /\
    inpV (to_uint _m) n (to_uint _sp) 1536 /\ inpV (to_uint _c) nc (to_uint _sp) 1536 /\ nc <= 255 /\
    hgeo (to_uint _sp) 1536 /\ disjN pK 648 (to_uint _m) n /\ disjN pK 648 (to_uint _c) nc /\
    disjN pK 648 (to_uint _pk) 2592 /\ disjN pK 648 (to_uint _sig) 4627 /\ disjN pK 648 bV_87 108800 /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k /\ bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s); last first.
+ by move=> h; exfalso => /#.
move=> [#] hg hm hc hn hh d1 d2 d3 d4 d5 hk hsg.
pose H := ph_sha512 (bytes m0 (to_uint _m) n); pose C := bytes m0 (to_uint _c) nc.
have [g2 [g3 g4]] := avgeo0 _ _ _ _ hg; have [p1 p2] := sp_sub _sp 80 _; first by smt().
have hm1 := inpV1 _ _ _ _ hm; have hc1 := inpV1 _ _ _ _ hc.
have hm0 := inp0 _ _ _ _ hm1; have hc0 := inp0 _ _ _ _ hc1; have [i1 i2] := inpV_pk _ _ _ _ hg.
have [o1 [o2 [o3 o4]]] := av_objs _ _ _ _ hg.
proc; rcondf 4; first by auto => &hr [#] _ _ _ _ _ -> *; rewrite len8 uK64 /#.
rcondf 4; first by auto => &hr [#] _ _ _ -> *; rewrite len32 uK64 /#.
rcondf 4; first by auto.
seq 4 : (v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_ctx = _c /\ v_ctxlen = W64.of_int nc /\ v_pk = _pk /\ v_fp = u_sub _sp (W64.of_int 80) /\
    UStack.v_sp = u_sub _sp (W64.of_int 80) /\ UGhost.safe /\ bytes Glob.mem G_ph 75 = H /\ keepH m0 Glob.mem (to_uint _sp) 1536) => //.
+ call (oidph_ph _m (u_sub _sp (W64.of_int 80)) n m0 (to_uint _sp) 1536); auto => &hr [#] 9!-> hs /=.
  rewrite hs hm1 hh d1 g3 p1 /=; have := avgeoP _ _ _ _ hg; smt().
+ exists* Glob.mem; elim* => m1.
  wp; call (vcore_fr _sig _pk (u_sub _sp (W64.of_int 80)) (to_uint _sp) 1536 k s (MLDSA87.H_mu (MLDSA87.H_tr k) (dsa_msg 1 C H)) m1).
  call (muV_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_mu (W64.of_int 0)) (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0))
          (u_lea8 a__dsa_hdr (W64.of_int 0)) _c (u_lea8 a__dsa_ph (W64.of_int 0))
          2 nc 75 (MLDSA87.H_tr k) [W8.of_int 1; W8.of_int nc] C H m1 (to_uint _sp) 1536); wp.
  call (vtr_fr (u_lea8 Mldsa87Api_UAGL.a__vfy_tr (W64.of_int 0)) _pk (u_sub _sp (W64.of_int 80)) (to_uint _sig) (to_uint _sp) 1536 k H m1).
  auto => &hr [#] 8!-> hs hH hK.
  have k1 : bytes Glob.mem{hr} (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list k.
  + by rewrite -hk; apply (keepH_bytes _ _ _ _ _ _ (inpV1 _ _ _ _ i1)).
  have k2 : bytes Glob.mem{hr} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s.
  + by rewrite -hsg; apply (keepH_bytes _ _ _ _ _ _ (inpV1 _ _ _ _ i2)).
  have k3 : bytes Glob.mem{hr} (to_uint _c) nc = C by apply (keepH_bytes _ _ _ _ _ _ hc1).
  rewrite hs hg p1 o2 k1 hH (keepV_refl _ _ _) /=.
  move=> mem safe sp' [#] h1 h2 hq -> ->.
  have [h3 [h4 [h5 [h6 h7]]]] := mu_hdrV Glob.mem{hr} mem _ _ _ _ (u_trunc8 (W64.of_int 1)) (u_trunc8 (W64.of_int nc)) hg h2.
  have e2 := keepV_bytes Glob.mem{hr} _ _ _ _ _ hc h4; have [m2 _] := inp_mu _ _ _ _ hc1.
  have ep : to_uint (u_lea8 a__dsa_ph (W64.of_int 0)) = G_ph by rewrite lea80 at_ph.
  have m3 : mu_in G_ph 75 by rewrite /mu_in /#.
  rewrite g3 o1 o3 o4 h3 h4 h5 h6 ep h7 hq m3 h1 e2 k3 m2 (t8c nc) 1:/# (t8c 1) //=.
  move=> mem2 safe2 [#] h8 h9 ->; rewrite h9 k2 h8 /=; split; first by rewrite /dsa_msg /C size_bytes 1:/#.
  move=> _ rr mem3 safe3 sp3 [#] -> h10 _ ->; rewrite ldrsw_vrc p2 /=.
  by apply (keepVH_step m0 Glob.mem{hr}).
hoare => /=; call (oidph_h _m (u_sub _sp (W64.of_int 80)) n m0 (to_uint _sp) 1536); auto => &hr [#] 9!-> hs /=.
rewrite hs hm1 hh d1 g3 p1 /=; have := avgeoP _ _ _ _ hg; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaApiVfy87_UAGL_Proof.ec ◇
║  kapsam ─ 19952 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  65b08f854b8416c1cfbe43787c382487c6453df17523b8bbec3a70ae28c9e8b0677e3b9b8e74c6625fcb178569bdf468bb2c98b17f35ae478d7ae9b0e4ccb008
║
║  9b653a64a33cc50f0c4e9734b175d002660c53e62d41f1856de5c4699285daae8dff94b48fb00cbb4923f57df6620d6fb442cd30f1758ef45d0951b879b6de9a
║  c0c4cdcb4cfd1ad4a236b7318dc5a7d480086b9f517435f30ff5179f904eaec1bcfe04f68bf6bc404224bb568bba1ee656578fd54867478c95f9aa83b036d809
║  8f83a58a7ea3ee9c7880c421d94ef9772e4f7b11a47301a80c11466c8cfc2e44a0d2729edcf1cd2170111e50b20f42f8b7d30249876ccbfd8ea18d783e7c75ed
║  e822c04d61f068f205ee1c52f1f03c63f853a5ddeb762159fae8e6f6d43acd10c7f67a5e00b1289081c475a6bfcfe0edef01274c729b329d355b5991af0effae
║  8436590c43ce077ef01f97665abbab8031575444fe0321808b5a1dca9e5e8ff5d16976e216988f22aca400173aac538cb27d87ef79ee44b61df595fac66c11af
║  dcf437c3ba6d0514c678fe7dbeec9ec28b764ddd4c2ddab230493f38480d59f1cbb8535b5c08968f081b76a17968bd5b62baa34ed94766638de74641e12da97c
║  77c91c4167780dfc6b64d2c9abbda998319037a82bd304c37220ce989a78efb5723ef0af50327740320e2fbc8b5c9465277a774cdc1e0eee42bf97fc77d52760
║  ccc8e434df679cdcce7a2e2d34f80228443dbf2c993a123046a794a07e7430b647347b59961731958887879ecb0ec9ec65ebdaf2d2375b5776ea2c5020a3f69e
║  279ccb843282efbeb694ed1120e3a96243107be3411d3c7d5b343d0f6e64413ac8b7602994ccbabe51a3257003fcbb4cf7406c2455ff11f876afa4ef2a13ffce
║  869ccbdd3cfbed2ab2fb23d26b7288dc6fd4b2aecb9c81946684d900eb1b62e07c719b9b6b362514693ecbb86e545c4116ac363a079ed9cb058d9ca8e25d9f7c
║  ca66347528237cc6a697e1bcec452b322a0e853e246906ba4491d5609a9b3aae4d94b7b54c24e12f2197abc92234cd1a215d9b22b82ad483ec70086f66ebe77b
║  47c31caad8822e7bb42359a9088db31f2995348db80a4ad6bddc3c017a67e7d15508b6fbadb0bd9435c522a564324eac73e3eaddea925116ff9507d473043441
║  a9ec5e71386f37b445e5aa362c6add933cc52937af627749bb81b05d01b33f9e4e7aa663fc6cee2eb27e31ba8257ab0d366e34976b59e2b9545486c4e7ec5257
║  6b949ac82a760812005db611dc74c335b7f421eb20fb78d8f4a2fe70358614d5f5f196ecd7ceb0d58d58d811e73c4e4f3fd67bb01f04e630527240c2246109eb
║  9bab0e13e756919e9cb1fe5c4f7736e7e60e85caaa4e613c2529ffa3ff2fc4428da047b74a6ba8abd8dba2151e2e53aaf8f4a5c6a1f8e50ac2d74b4410bfdb3b
║  1905f3c5442eac100b87958dd301ee4b9949d258fd903e35d74298516112305d9600434e14a14ffbb57dbcc9f34cc788f1996e0d521d5b83f78a05502652aed1
║  ef56bb0a91deb80d4e8304b06ce888c69770f12a52246330a38e84da5ac568c46a44b5f3efcabe84208df95c912b33eb615ff64d43179096293f3d9c72f2e932
║  80d398f55745736c28e45b1b72e0b54764812b1be85709dac1ac8a53157546f2b1af2b56a2c5b3c7d9a7175aa50ac55c9daf16fd0752dbfdf23ff843f96fd763
║  4cd12f24c9dc7ff5bb9364e833766b29aa9e87ce54dc8e3fd57b892476d0837640422eff55e4116c87031f7658cbf7a7e7101e48c5d60550e7a6bd6d1ff2e474
║  8aa242f85f6bfd83e409c9bd3fafdcff7f1c776cc2d9791473423efd0c58a83a07a20dfee8dd427a0684a5bc911e16b290072643fb14277f86a125918ce779f8
║  a9328266d20ff088e8cffb3c03010433b57fb6e8d3e304a5b6537b72238c50204b7525f854b65b69c7f2c1668221791ca51c602266daed128dc3697fb57c1612
║  5734daaf231101c3a975695b0f6ff5f5e8834072aff3aa8c91266640ca3114aaded02d9c8b8120d0aba51dbc2402aa83bbd4d2679386662695e3280f6b5b6d82
║  92fe312624ddacde74f687f2da1e00b077ce433870b78a266d179cb901da7ea4ab8f5d3df2555d8db19146831e6862d5a27b00bd426274510251b2807e949786
║  c639e74a2f49b6bc4f1ea018fc60c65a2823d0851099c92c09e52dfb10f618fa5c4729c1ec8ad7eaeca652dd23365a16132eeac33b21a04d11ba5278302aeb97
║  6740dee26b39d97d675f213b54ecc1eaa9714f66023d3eef6d1c5f7501409a7a730b7d86df244fafde9582f95e8142f0d97778341a53206fcde8ef11ecbb2a46
║  852f158e5cef359f3c592bc5e6c9268e354d8c4018394cd1092cece9868576963e5a91f5adaf5cb285adaeeac0c234c2d4b02980f864a6f01205ea693f323d89
║  fbde8897ec8d0c9a28bf9b61887fa2c75357f1f4faf9f560e00f970215708fde538ecd9a92fdf4d0949e08393b58cdfb5fdbf85bf8a4c135feb02efacc37e943
║  d50f8635e943cf5d1dd4072333d7511dd1d2ac292f3a0172dc5bff52f0567959d92fc45b1afa790aea341e0f64376d5ad1290e0075da5f3097abdd88d8638199
║  37327f677778228edb052d09e439b19fa4efbb262022602cb11a1de6a1a0eeaa1c4845af1eb6aa73bd21b3960e437181501d182dd53da49bb6a654d0eb4e789d
║  c920e43e4c19a08d455d522af67372de5aba6a466b0ff521f90939bd8ef360170a386cfa6c145a050f1c0ce3c7412ef53857a0593da6c292b30f298112d89493
║  0f0bc5a48c03220f6648a95e19d8e9a3b31f23a32aa8bc8a47536082596923b097a13d3b626ba14dab954ef6ad32b91cff5640e08d0e8fb7f5c65acf0275d25d
║  512da8c19eb912db99e261cc2096d81987203f4a59199e431fd56b0c2192e70458736d6b6dbbbda38baa7e26f3409c3f1a1f6efb982f75ab12b3e4b944816c50
║  6d947fdc347a65e31e0cd9dc81f07e6521fe33976efa12880eb921278a16aa2015b4b4f4fa899444b46e567ec2fa1233c6366334eeae57c56d7af7c852b1d737
║  59a54b7d77c9e4bba63377d8ea704c28bb2f2507382a93b994ac19a28100b2749496bcf41ffe0fe5c91f564c1a36bc2c4f9666afa0d9239057f0ef4733a483fa
║  687a061432e78e785b5d949995bbdf38b6da8d43f90cceb5653e761b451fd78573188026c552bac3ccf54d9093abea3295b9368fa180323e8c6e618fc255600c
║  7255a30483c9c7389541fe39ae42b7ccb22e6dfa8b8847aa1444fe539c5a5d280ab01905296244f20a0a148caabf3312f4ea9d213acf35e56372a666560af863
║  2f295f83a2f0d925d7c057876eca2e0b6d63c47f887206647207b17e76523b5c5e1e26ace58b42eff1c04b58255fd923f06818a8aa29e867474993b8c05e3e56
║  c6257a40d563fb39099f4990fa4b2a62658cfd40a2de2ffb5652ba8ad910ed47d8ec403fc4ab760bbea699aa26b17e814c602a460b186557e4ac1fe6f560c30a
║  5532deb2bb3d248412479a262e53219bb0a5319517fe9b7991dfbbd592f45f8e2c0d20c1455bf4e63910e0c7b26cff0b6bff4606e4916f9d23ae66a7a44dc1b1
║  75786e66f45c48b6952c3ba9405f778e3222a5d66d18c93a2b357e00fc707eba9082b07adc83f24281d06dcfdb4fade4894993d9ef60f9697370bbb386fe4e38
║  8e2de694f7ac47db9d9cd9a5167233fcdc2985bdf93411292863ddf55c7e1e1d8c962afa6bee59fd25e49034cd540fafefce157fde8294329b8f1dd2936aba81
║  5aed52deeac1dce856638804a8e286f8f539adeaf6fec1745d0374c3ea72ef6cc5bc8c09a5abbd454c27d075a6f6e2e77037389e8058aaa2070110ebacfbdfe4
║  95dee22779148caef36c218251a0b6f0c6c8cf514b0e2e0ce73debff719d6aac28005b63f6353858e76e56fb3c15079de9faf42c63a6efe3cd620f8db84c4455
║  20891d5f8fb3d49a774658b5edf8aefd44ebab3b03d123c81af760a0eb446536fdac771db070e6584a708312a3a2a99f9cb3f975c14351fe560e4ab9ecd0ce12
║  ba6cbc4274306fc66293aaacab636a94a5f44d66a43354ebdf8f139656877b3ad4ff506c5c52bd909c7ad8ad88e8c9059436240e43f031693d7458d2485a4f72
║  57ed3e377cf819078e28bfdcd4711eb1f49fe59cbd9a156681744477ea9d5ab4cf3ca69685e01b30111a037733deb6fea2e580740ec8a5331735094de41a2d54
║  2d9445f4b98372ab5cba8f4d61257d72747f0ee8cf57d38078078c02e9de281d854a4f8c3b65605247474883cc80e7391ab15fab739bd6f87c163d7f9ca40b53
║  0196f0f66186237ca3c302bf5ce9d3853b2001caf2ee404e3c2b2c110ee654981a245522f8459f078dfdf847d284291a470ec0d9a40f7c99a73003d9fc5f179e
║  2f27be8ab6be483d1affeae8c3b49f45e8ea9a6f87adfb1a7058a39249c7208f87522b4f3e9178a4db7248e7a68fa89feaa0c6f9d62dd46bb01811db3de444d6
║  430247831d40f936435c95aae9e590cc2955e1324bd8f2b3ff944f68621f052853aca79b29bc5d4c590d0a187eeee0710fc2dff42ebe1f4a4a1694ba54742be8
║  5553974bf8bd8e299376a0fa1fdb38f5990fa4e063db96bdb1d757a94431399bc0708230cc70b3f2c3025fe7ab66bfbe71ded721468e7f199d856adce4f709e0
║  0ac4b3d3449c615230690928168513352db8d2b9668259428a4759b5505ac01982854d9274081f6bd7e1137a309bd2dde33e78d8c8737486d7c923464e0b954d
║  0bd5030aa907b6dd5dd1de07267bc11b2898f80b56f779ea21c1b83b9609dca9f54a66225d78a8182b5f4b51336e4ba850368f96da80321e476ead0607c003d3
║  65803960602098952580eea98345aa6b18a7777b058d02ca38349646f2a4ef2c035a5d85cd5cf914f0f785c546aeafa3d85ce2e5d560191bacef3aaa1118a995
║  9b67f0dd4b3007499c1adc783896cc51463291c6cd85b7da8359adb9c4e23d6f4251afe15095fc905a002b7bce2ccaa8de0391b347988ed6972d9b2110a20d17
║  d59c416ef499c54122b99b4aa303d89297a4f015e726eff737538726a25459f7c54b4d6c8e1614479256f444d6c03f797f62a1ec685a1bdac138163649953391
║  cd0958691e5fc100476d3e66b2c6282314ee1a88ad286070dbbb3f58e279677528bcd29a0e9eb943ca04a3a3adfc7d4a892ab7379c9b8d0c53ffd2fb649fb652
║  be91931091f7d9c8599849774b296ce00a4aaf0de9f1d85e335be6759fabbee8d58bfa2a3857b27fa9864e485f7b5754aef89c69c67ae7b3d2c8fef15db43693
║  6a49c2cf033457cf1d6f4512d704d5b95625048d0e99c591392716d85209726ff2e905e333256f37a75494d1cd259b71df26d8e74845a97b08b43c8f22dc02f3
║  7a09eb69462944262fce44e3a82a197f3ce36a208e6a7a2b40ec8183dd511faebf57588fc67202386f72abce1ea9ee8e065b3db40e99508b94b5b0846c03c5f1
║  28634e74816df7cb31237df69f1efb5e1f301c9ef5194e9be95b57bb9d35a22cde4c5d20e69d5f17e05abd1c977d039336c48f38c362be4dbe8650b41c4810fd
║  d8bba4611299a157cef50a23de6eb50324961a1f826fe5cdfaa35c1da9b8a70838481a8abe79ed58739b82ad885a68508565ca229412632882e0abd500ee4e9b
║  2788da55b4413e03a924752907b2d528d385b695baf469a3fa6a519bb898c96222f9bb19494456b8849cee29ce30133628dde58bbb2037fb77bf876e9370cd19
║  e6e349dc43d71cf9dca7e1c577923be60225084d4bfa50b317748b1d3b3b4ea30c2bf229656c5fdd9d5e487c4e31b2528ed89d7ddae795ecf2f03a287e3bdb9f
║  4583bc507c02e7ff8b36fc2b19c24d2de6428677acb0fa25dde68ee2fd7ef3eaa407e2a6c0f3a766d376900cd41edad369ee3f9eb2697466c1fd7b14ec70b920
║  210375e8e099dd8c433ac8cafeecc1070fcb4f41fb976d331c745088468e593034684304ea990c0f5638a775e5e2bce19192e4519e65bc10eb26d1499701c600
║  8f15e16bd4145931aeb50e58172c42a9a341b446016a610f089fd87619b6fe42cfd314da30d547aa12ae0df91e8e867b46098792bf242b9d52f180516c30070b
║  519230e872ffb111b802cf1acb2c6ba43cbb573a5c20eb79736702adeec1db15c8586d08ce30e83b398c6a4ea99ccf6e0403bd84a054195786d88b0ad50fb1ca
║  bbe4795377d920356e0d19c1beaecdfbbdff05b43e5d8284fce1b0f5158a70ef4df96cd44f3d642e3f4e0b83ca576a8e164dc8ec88f6c4899818c32d06887596
║  259eea98ac83bc50b079492db9ce9b4f43a6b84fda4987164cbb1dd17ad527b2b585668da7c5cc7c8ffe3abef855c33684555c45c94ffcbe69a979fbe132de77
║  1c5ddf632895f33c4b45aba89bbbb29f9bdb799e0fa71c48d8c7bac2a64625fa97776d169dbfedcd142358b4c2475143c3f6e76db7e6d118d7df18cd8cfa7963
║  2638495d67a7b4c1e501103d484d79a8c6d0ec3056b4cdff276efe072244b2c7f40815222a434e517a8e9c5399ac111b708ca1ea000000000000000000000000
║  00000000000000000000000913181b212b2e34
╚═══ 1 ═══╝
*)
