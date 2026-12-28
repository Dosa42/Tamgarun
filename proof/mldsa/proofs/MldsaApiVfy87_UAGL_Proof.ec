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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9c9a3eb0abc4b3b4dde580b0dd89cdd858138e9ab3aef8ad4817e12768c20a2dbf12e8af2e1ca073952a21338617861ea87869ac2a17b97446ffdc5ed2decf08
║
║  5a22835ebaf4561cf0688e6cc0e4a7355b9a8d565b47f59aaa274d5af2cc22c979e576bc675e2859d6d287c306e034960a3a9956a80af75ec3aa562cbf41cb82
║  e6b4c122e68a86fea803938ef60c20e14dfd37f011407a56ae5041457072d9a87d9285a41b8995de3d5cf8e0937aeacb4e0ef2a093b774e81e78d7ef4482071e
║  1e5a3b80fcc8bd9a6c0aa3c2fedf17fd17e55fbd303a7e6fd4b28d3649359802c1d9a39fc5627ed0c45370be38d715bcdef89ae4c26406517d9e3e712ac94e46
║  c56960c4a1863c557507276c0ea1b7c88093b7f97a328c7160be1fc236973cd946bb0b131b3f7c8196b221bf5ffa99973ab3e9a4e8e6fc3c68f6d4fa12655875
║  52bc341269028014562811972e8f050fd7dadcf9928653d1fd55b62cc4d98902eafa2308bb6f51aa7666bd1ca5ee22802fdac3c28183b855392d23b364b96d93
║  6cff699625e5f91ebf4d9f8f1a5a8299daed8b24d208b976bc35c7aa5334e1bbd26e0dcb1e33a93707dba4185d128a7e22846f60bce7eaf9307a8485e5e380f7
║  4abe0bfb76477aed39d9c37df721718795c5ca75d56cd245140516f1ea88fcedddfc939c290cbfcec93d5ef1f426df46038a99fd3f79f133ce692a0a2270d497
║  878e163d25647fe238fbb0e6f36d117b4ce83b21cb0951889e315759509b27222057d7a8be19a6970f6cf830183e7dc257fa76d363adec5bf16af9a5d12404ce
║  f29f45d4686b193bc62c729f389e6241d7fd6e5790154b32a2dbf3bdf2f9a1596da41f64da7c09b3a2cd4da9249e03a835264edaf425a0b8bc455371fc31beb0
║  bbeefe199cdfd3f7450f01772db444d883c5ee8af7d61b40cd60ad9732945f3ff615d13d7782e6eafbb4309e1dc7ee983f41bdbed02e8905e44ec8947106e545
║  e731569e512942053d6626654108b3932a1a9f7c42a3d70f4da8b6e7590f72cf6b960bb10fbc0e684b1e58ff74034fa108ff473c77a91293c24898d31ca1b0a3
║  8e0adb5db772abb609ea715295ff572b1aa6b788c594811521df0df1e79b4be398b029b37c71d11fdd806053ea8eadcebb37f7be682b51532f82758074b7dcf6
║  73d1dc52335a7fd60c4e52aad1ded2d9b742962f60e5524334921394cc48e4daad055ea150556ad52daefb4887977c2adc40c2f1f87d2809a028a0c9d316b15e
║  2fde2e1ef2f09ec23e1f40c4dd03b8de39f17d104494217c97135a1fe5f845a467d68f1b39e1f2b189e09a789083aeca0595b14fc812bd92924cbf479d4d31cb
║  7a18db75db711e89497443d4bfe0095d25a65be364c14f5f87b57cac3dc166bf02f7f602405a76c4bb3f5a115dcf005b705df3a8e69630f614dbaab7b1d5f3d6
║  4f3650dc96aa89ff04b13a6b04994887e9651cc1d172af6e152555572f46c0f402748b76bf404466a175f557ecba356b065f11ff7514a341646377db4689e369
║  df44dfbc7afa1e0c1935fd8e19244c4ff7fa1c179b6abad66f0121be82e3906c60b3a580f436a9598493137b94e945a1277cecb7e475f641ef9e550c68a102bf
║  eddab8f5a60d92fddbd97089fbd151eb55b15d948986ec7d179d0feb1ef9fb2beaebf5ff0f8e6bbd5745f667d6762f6472a2e270d4135d48eaa7f17702fb005b
║  5e5f3e587100c44269a0ebaf6b5227c220916a6891a9dbf27652bce4f35dbf8f3112bba1e141cad6eb213ffa95a33df97e51fe5eb3d1ae7c27d264e8452e8bdb
║  4da09806c12222ba1e527b5838b5cf1e07aff332798c4c0344674d3dac0b90aeed693012f203f623ef82bd0544fa3490ab5cf6b391e2caf1a4bdf29356c973c0
║  b5014a2c764434099133438ebe7cde98766abbd6f154d67f4b93c16598bf2ef366b3c56caf25f8214583264b64cfb8e83e79ca464b065602cdddf21597f2ea68
║  a0a75398fb96bb7182ed63c19d29bfe7314dd0bacc2c62f8f5d4c2c3f4652732545fb98f38aec3eb4a59bc61abb574801a202ec88993d260b710fc5b71401b58
║  76bbb466f43f86cc2fbef243fd98ed46b078ae0db1f96ac3c45c19e1b9785306995f3bc6396b415c378c5662cd3e8f89300bfc41c3cee79ac33fb47f592a32e9
║  b37742ba747e104ba85bedab652ac2d4d78e0188dd300586ff694fbab475d8d06ed1cffb11dd4d2e56c91b75308b31af798c928ffd97efbea107f2de5ed3bf71
║  4184d276b68eb3d82525472a7f12e0767879b1f8e1558795de15a7cf63f730c12e1139c59562910b89e53c6221b2cc3b1a7757242e7a982b25ae2cc3ea0f392b
║  3af9fb52ff3c8b9f612e1503cc7bdaf65d2dfa1dcfa598dea3037c1c94944e1430e82b37e4fe0db6e681555de0efaabd11498960e015277691955f8cd9ea6e71
║  62b5fff85cd7bbf3e9d4889e1b87662d6cd236ee02a901303963ed0098df3a882ad6040c0463ebcbf32dcdece2cebb8ec6fd8f33d5cbe99e9e67fb3af573be09
║  5ac62ccbef3b1635761364daf4413a3a0946561f30885890f7005674b382dacb2fa6bf9922d7e5e3585faa6627d201a2f5fcd9117a94eae6792befa5e5924377
║  ead23f63fc0544fdd905c90e3c7db3ffcc2c557869219fd1c7dbd168eefc9bbcdf61809b3abfb2ab44411e77c470db33556e60358eb171d74af94d5f6e1f0089
║  01ccbfba122cd481c6c7a2d0701d84a78483adc8d60e74648c19ffe0586500cf03c93b6e97d6d6fa1092ff769c820173492bfe4b08842d754898956d0150c278
║  f7274cc2a0910f31c63a672c2c40f64149348cf393cf372ac500dceb928f4ce7087790d8d50a0112dd10bbb35053b0dcc461fc3799ba4568cbc3b6d4eacd1bfc
║  01bab49956ce6998fc77c836784b9a2c24294328a069667a42eb0b4ac9b839c785ee6a412c089b7e424f4dfcfeb954b2fda50d376fad7eefa1de07dd2ed6dc8c
║  7bf3f94116613566b177dc0f2a48e4e1ec8759d3356b0e46049a630bf0bc61fd494cb62b729200e786bfbdf439d522c641e3b740733f748aab2e9d2bc537e9e6
║  f8851537b15e583aa1a109f0c9eeca8b362633af83c08cf26ebf14c8759b46d0a95a05f6667e15f8b5ec45efed7e0696ae8999dddabe5b2fb8fdd7af5456f919
║  6479cc9e364abce32b96ef924dbc20ea0a124194b7b02c20014caf353a326e96527366e138439ec08cd9a341ee41b7273cd65caffebc98b59c6d00ee0fa7c853
║  983fed2b8c7f63de584d2f5cb66b649f0b6a505b86c379b794b54931f1b8ffe5fce83feae4c75e3f8ebfbba59eb83bbd0f609cc97d10c44fc6a8407d297d8992
║  ef1e5f60b2a58b631cce6c7b790667a036187eb5413afa2002693deb28306aab793a2fc9e017280d6389f7f6d8bc86372e70b9be223c971a1a7dc5c2a75068d9
║  3e972404d3fde0c4ac5320aa0a8bcb2bf18d7e0d105a826f21b7d0299bf3c19ef88df13e4095a2098a4710816e0b8aafbd54ca0749aa34439bcf1f7579986bb4
║  9e1b55a32f9c4fbb38de46017d7d3f224e58bdbb7bf88cb2bf4e03c965fa3bb74aa872a9d8bd2e1b6e3649376cb754b6d40fddd8133995975560caa724a4387f
║  3cc43f4b952dec0d365216e543160c7034027acccca1b85a0e3a7a8232f926f2fd0c1be31885e02a1ccf99f7f8423d76b14e474d28e423af7bf382fceef4a097
║  a47665992de14180424c7a73b8aadd719680ed1227392d3a5b0a98928b6931886ee37b7768c63fd6d3cd543e065cbd90f5624293138298e2ab26189bd812c518
║  d494e01472a0ef9a330d90056b4171e33d4050a81e5d1df77d46f638653b9bc51f9f2d0c04be794767be817091d5a864c7651b1ac0c6d5ddb629889d6f5ac696
║  e40ce430aafe67f5d494266bca2d3fa5c8b23600743a788ea14257c801cf39a3876837388059b51a8e0999a373792caec0c721f8c645b3dfb4e7b0d9c200a5e2
║  b25c798384a319936011e58277a81126919ddca9c77237f49c2c3a4cfc944b103e8806c32cc00c7215e332dd397763608317c2dbbe229e97aebeb898fa46c8d9
║  da390c9a690b948c01831a1295061341197177713d317991b853e07ab37162a07149f09ed13e485b356e29e55639812dce694a257377096113743f2666610a80
║  b6d6c285c186fbc46a620e23dbea475486bcdb98722ef84568c5e93a2d7af7ae8d5a48c16494430decdba6f06e273508b52fd2bc01fce58a90bbf607297f505e
║  3a93c5d63f0cfb5c9199f874b31ffa2eaa54465377edd7d6c2bb5fe9625a5d86ddfe983efad2de1086e03481667e7184076d46ba4606e3a86b92ccb554ff09b2
║  fc9a4e34768167267db04d15c5e5cab1459491a754b0425e0534f31b6b2488697fccac38285cff8be8154834546a9e1dff7ce2ca51557c33117c7973202d6366
║  758db7a3df8c8b09579b33f34f2cd0fe7ea97ef65662c233b603aa9a21f4c6a3bbdd3c5c94d15e6bcb310f9d53dba27c09901ee07e04287a42c9dd13b9bc9d80
║  4c0516eccec647d149f80c0f2860f18ab8383613194aae5200f9d055d8d07b4c8e6a85cf271481ce28c52a76ae30f8ce985528cc1019dfe45f69ce0999356c92
║  f410f2c5cb9ec62b2728337e5a01b1ebe348f1cc669ece792dd803e53857ed917ac5dfb7dc662f4c2c853718008cf328e8c81926dd60042bc574a37a58a18a3c
║  bead9d545961204156b8976c2542965969fd7d0dd50b160acc828ba4a389960afec7dc1bc9c81fa5540ad6283530550c0f13828beec2ebe4f7bc82b16a52be67
║  ffbb97e8fda2a83478046d0114dce5e7951e16e6f53c9cc3cb35ff3fdaead9ff0d97ada99f64457afc428c8f402d436532f8ab2737b8e1dcb2d7dc8eb8661769
║  4c046b1bb1d09e97a8e840d40006b663f22a5b69b0c140d7fce6d3d0d3ee0fef989fe9a0b60b9164849640a2f62240cb2cf91eea8b4907049b30ba9fbd67c835
║  5ca734ea8a6ea13efe0e758084431cb0d4b5b3481395aefe141763ef5e49f87784018d095ad210cdcf0d457e32a29bc8f681977d5031871e2fc7a11bc6a40f96
║  25bf2945ec5fba202d664f8df6d32d8616c3cb353cc6edcbda18fdbf1b9e9117b21410df026f74bd6ddc881e7c457e3398fd999ce11cb3792d9f461dd9d23544
║  fa270f61dab893f8c1894588226c1710d3f268ec3a6af7c3332acb423c34a78fdbc165c01b6c252e2d9fe4900810fd7d2fabf262718ebd7eac7eca4e6e0f1a2f
║  d6ee65c2ef14d7b37eb432df3f8cc3874bfffc8dce39877927945440b4194a47645dba7f8c9a2c96849ac3f5d110cc28ef934d4112b3d4b1d1c46d610c0b728e
║  b981c84132f8709a33e9e2cc805dcd7b67f0ac049df5090e0c6dba2262f288a7dffc542fa28bc5dee07c0f3b1c97f884d59925bb1af0a4f055906df1df1d94c5
║  39fc0a9c5d83e41e06664cdfb151fb1a7889dd323eb71f1f532b58a81c3dd52753b2affdb81b9b8ac948e27912492a15043266e4facfc9c60478acf6e11ca601
║  608ecbfa11eeaedf61fc4386d97516af50841528fcdc3435c27ab7886357928d2273f3d09a2a3c12d3cc838a106ec2237bf8859a779c12e9bfa7c5507cffa121
║  e7649fa668eaf22640d4a62ecf3cb45e010f16fff56584bf1437e0744831b3fd7d764807c0a43b7e374a812f569145bda95e66eb9be6879229e0f48038afda90
║  fdee25d6e7cf0cee1673713047af7975de1120eedc8b79e631571b69f679ac568cace2795cf5b466ae766b18b44551a11906ed0b7affe6e84c9e97ca14847a02
║  6a3369978908d278b03170f75a46af9163ac815be4fb5d13a26ebd6d9a43df904ac40c7e40ba3ff342e1383e02714dcb7e376df8bbffadc1c2e467c43f0bfb0f
║  f718a2aad9f359a3933552db88d1461ae0edd8ba76fb9f652f1c2e4f4790d9ee9fb9edbddf140ae1f20ef6016d69a6f98692514450c0a81030ac97b382634204
║  acf6fa1d9d438d7fe4db0d68499ba4cb3834acf392cb2aec07b6f3319c968d506b70751f9f7f5fd126863a18d6cd0068b331c1735221a27f5f87599f706b8b9d
║  9b4c7d6643665817b22fc66202870b6cb5cfd8bf853e30eef0bb0d84d3dfccaaf9802603e9a728160cb2cb2f18743d698ce35c99c1bad040ac1d3415b4a3cba9
║  b9c56a791d2be65b9f459adaa1a0690247b0acfbf76e5113cda12e87e89b312c48babaf40eb08fc50f09895ad628b790b700bb7b8be2b644e9d0c56fb275d9eb
║  b1fc3619951e1c12b5926d698d9e7b1c0a2dd298cfcd9807780be522f2548983ec6a48bd430d97943b022edb64e597e020df8a32af99d2f9699165f9eb1170a3
║  84a32179a8fc5c091be2cd962774be50d63c2338811b650ed7194cf199b5323d88cb0fbe6983722fb5d4c65cffdfff34801ece6c53b847aa36b640390c044081
║  51665e21ff5bca5da196e16b6498d6a973d77a00a2eebe4c1dde1589e7cae8e82de25643ecfe6c0dcb04ef8b200393fff8500f794c131b18937dd52a41f8140f
║  042b4658c4d7030d194f57585a77a0abe825333cfafb29757a91929496c2c8ccddea0939a5e2f21434427aabb7dadbfafc515b5f9da1bdf87d7ea1c5d3f20000
║  0000000000000000000000061116222731383e
╚═══ 1 ═══╝
*)
