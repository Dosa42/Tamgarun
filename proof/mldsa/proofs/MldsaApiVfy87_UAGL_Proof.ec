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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  39ab21e012fe7104686674298328c785cf3d92aac70b6c7cb35e5b2efbb403ea2ff1402f0cfef585c96c141946b87ea5cb838013d77780859d200f283514a20c
║
║  ccfc4d77a3f5fdecaa3c613749f09b91f4551838b19f30c8449c4f3cc585ecfab6de9c3d732dd95c46fe9df97d99f188e6c94b1db6944585653bacd5731535e2
║  5d4a10ba8b2ab45d39e33611b933eb1def08fe2439dfb9d4eb3a662976d17affa37c348369521a57914e8384232a2f5a5356dc0a5d36907ff9958a232ad70000
║  d3cd7e188f5f2d2cf9c122bb75e9846f2cf21a6b934a08a2f2d8f68e657aa203549e38c9a771838e70ae6566ed52d4508194046add39acacf72afc04a296f839
║  1e9368011ef0abcadcb32dac20dc75275f57849c295b88a74cb7288785a52b5a62a53c63da4d976351a984a6a043bff7391e4c99e608feb3b6c2e0394a51c204
║  2c51d69224b74a0c0c21bf47f89ff949fe7df0ff9b15216b56b3c14c005306ae30678464e8c260993d257fbbf3b35c903f38599bfabbb5e4281aecdcfdb7fdf9
║  a66c825e2dc066ee234dd8c85dfa39124f45eacead8f1f8104d9fd08b551efb81aaa79f584a9d9bf5b94502c1742d330c9aee28bf32c3861b430ce238a54ee7b
║  3c78f961a355b11c9cf9688828da6fdd47e0dc3cfc0e4f30682abf50243de8d3319af74e2514f42c3efeb0e956d71c782ad0f95fb07238e2b468b179d0bc271b
║  6c42db6c999d7cf2e1fe2b1fc7a13ca06ca1c5874991006d5d697caba40578166d4ccd955f70ebd78fad6c096c4ecd8c7c28ab3b839424db630c81e8cb0278a4
║  ff2c3aebb7a69b4fa28c75a230dcec5fe7562d89d82007b4c24cbc45a67d37ea2b9fb20c1927a445207ddf1d928b9de614c5df71b34c0dc38bd5b7f0d33e5350
║  dd7f7522778118c550f1e95a76696845032b62ffb088cef19defdaf687f68f651ae011876867ce84c2198742bc74a8b227874574b36c65c3d87625412a07123b
║  c6812b2eedfed8b385949e85a2a1f6659b32d788f95329fd762a85143f57c1fad09a87bf59a82295deeb4ac9ebbb8d6e3a99d5f92619e480d2dd2d2d6446eb79
║  7360e553b1327c96496fe33815db2a3a3431d07190234502567287079331bf676c1202f9e96306d8a4464655ee9a14b10b7c870871c13489483b6322255daae4
║  3c5959c18a0a547f4323fc876cd6fc4d88e9eeca81090733801b4cb891585105feabde527ed45acd3165f502624011925aa5508668b6708914ecf278d89f37bf
║  3921a7a3cab17c75c0aaf8eeb202e8a7bb11194ce14f6acdde0dd516bfe4d08def024d8521ca2666d8b611991098028d1643d77e69de7b3f39943319ff658562
║  470d2af808c5b888298d3de7d8762858750d3b8a22df347c84bafad7ecc98426e6f96a9345abeecb92d23c54c622c5e9549ff7fe37e161e101203167f7665b61
║  0440a384e77727b1595a6851de59c80fc63b9b053c7316ff9df351908860e294bd3284decf07690465dd712d658738fad8ce33100cdc8e0d29277180415566b6
║  d9132176b6f720511bb789b1632d025095e3b4b8e204a27898702389739da976da62fa45e56428ceb17c46e37b7e57632d6dc02d7938944ce17164fa19c60de5
║  a99e6b4aa463c6df2ec4a5c11c786c9ca3862337f1494598b090896b8bf92cf404cf3047fb39897e1c0fb8d7d9cf4391f665f7c5035597a2430f370f67702d69
║  2bd169462510afac7a0ef75fab897846d4db6f45177df02d5121b60981ff67bc55979577e81bacb26d1d25280d0fff36bbc92d4cd8a249d7ae6c4a7d5beb47f4
║  88113bdaa0c417df8a3594af183454f109c5f1a2e77002f9954dbee3982c12c3e1243436b8582408962e9b579a7e8e2d74c803b73dd93221745a2dea231ba741
║  901ea8e9185b6ae1c40d338e9dc845b3ddb4b7f368822459e7f8530bd8091ecc11dfcb8ea79084099429df4aebbe1cddafe58121320f3983fab25dad5a219d73
║  4032154624ebd05d30e01b01433d0fc32148f66cdc338f367a7bad3b7afa3800eb22fd9589f02ca42512de79129f334988e236452b7f2c05ae71b5b7b9093e2c
║  9108219e33c1481a304d80134f0c9a309148e9914020b0ed774ac4c8f058aef29d004b785b3d4ffc1d724eb594cd0e353641da94c12d63321c85735d0d7abe70
║  86350c2ee3ab66d61d9281586ea51982212a7252f4247be166acc5abf38063296df03e7b68ecc5a6af9a5160c4f9c6b2f53740cd3089d6b0dc85d49a67920d5f
║  6405d3055e81ab6118401c376d483635d8fa53ab13fa1ac118bbcdf5cfb935bb5d600172fc0fee46bc3bd7bd7d3d1de81bfff35eb3824d0e39b6dc74c712b387
║  b074e1ad3a13b465fdd898d55840f52d54fb4eedfd7594b3babde0dea2f01d358af4a6b38c7a2129191a5c0a86d4557d019a9146f2be4f25476f18a3bb9891df
║  4905e60ffd0714830f239825ae5773d16dcff423a9863fc7b59a20c7e105d4935859b4ce5c40f8d4f006132206d1cb51ea36dc1766d0cabe1b9c51d0f42d2f12
║  5f1250d73229cdd43cfc88ca326ec77bd147d005e1785814371332efffde91be94a41ef376a11682524324955d3234951085c22693f5cdc33d3d91f7337da6e6
║  ae41b4ca165cc63c56f8dfe37ec1124c3cf8101814f9793d7f1e247a5f7ff23058e44c6d0766b4e358c0cc24bb77f44e8fa4fdf98e4a22874856939389b58182
║  f82226d43cbd5d2b570720f9bfc0cd26b0749d211effe074af90f47221ac8473826a531cf54b7090a3fcefe5eae6b4f7efff09403d248e4ba3914306f9ce5db6
║  9f81d49c6984dc164d6e50ec072f530b15f608bde5f6a1b3446b85493135e3ba00366bc8c98794ab20b9385e327cf8e677ab94d04ecd1fb960c1b0cc810e7765
║  7a27019f7992545438b4c6679a6966e1bd06bde64fb40febc87ba41df16fd891de970c1df76a6b132ddf65a853bc9b3dbc718fb06e0f66ca1586a628aa96ff0e
║  8dadf9c1c9b4b69faffc7cefdf287e6513a21e23f03699d0605ee67283855430a544d71f97385418b3fa5dc632374ee9598309f230c50cac7e7094c90572f9c1
║  b4b69659420bd78cbc251c43e9a4f2e11403e5215acf41463609caadc257d2f1a31777071617acf214626bc75006c46aaf85646c6654767c359e85a5766fd9e0
║  2ddd5d20b470175bda226373046fbb826e75a32e1f44efa75d80b3fee4fa67eecbc74a7d1229ce7f569bee5f0170d66de8593f97e634ff57d826cbaa67924036
║  27fcdc6b375ad07df75566d3f040060a96b094dea27740d460d3a4baa93fa1798ecec0b31a23dc06392ff946ba0bc8b2cae3c2622193f7a46950bd3da78626a7
║  62c0d680b44df1a6b1ab423d4bc037ee52ac38d5eb431e0441eb3131c78879c230bdadbb596fa3727fd397a7cb03a303b0b9608dc51e0b364b0862490f432396
║  0cd8ce55aafa2a324bd0e3555c8904bd5788abc9de082b69ebcba8e95b7b493f8c8f138b8b3bf14e6cdac656598366310ee355dae5d1cd302d44214c561d7b76
║  2473e03667e81010e84e8ab85c2b64d71d8f662058c7db0828d7d8fa5b930a82fdad7d6dbac405107b9015c8fafcde9a0886ff7c8d551b7d558fcd4dfaf9b191
║  e51abf7fc3afd0bf781f52d02cdf39dcbab22fb760521afd0166b9eadcbc1b1156ddec97cbd78074251b5bb09bff61dff56649360ab32f091356644d98768e7c
║  ed247e416b53361547067e87a7cb126cafd1b0b2694876097f99956d551a57089ebca59e03181ab4d5c05a4fe77a653e275d6047f3c3ff22283ad73466250c13
║  635079bd27dd61eff9ca287ffc10e2cf4ad4742745a0a67d120f1ff365e6485c01f55fe6abb4a4663904d84b0f3350561df230c28f145981d374c7b07d983a70
║  e4d2dac54ac43ae89b8e909dc7ef833e5223ba6eb8c6768f1a748d8ed7df6e5113fc8daa4121c35340b098ea0e543d4e4bcfb7f2960954b827da7c5b2578ab4e
║  da26370ed659f0b1fcadd939f8f1af11369a2232041b57360746de6e209fe1589e047431a8e520309fb73c58ed2ba731541d858c2acc01c607c44346d018cddd
║  4931d4985c515f545f8d4c3a4e95128a7d6d054cd7e43d17a7fde16d110e534232bcf20287234f31b1bf056734aca174c5f427225deb0e55ff2b44dda1f0be95
║  b99b50d382c16b957cc449125f11c552b1c90d144aeac67a98e5e938994e402a4baef0dc4ec7f53d5f2b2fdad8e50c6b6b0c728addab4f42c0a0e56c4134191b
║  4552b635044d422a27c53dace26150a29141d3500ce8ad9b821161d96ee50e4c54790806ed3053cd8e71154d8764b1ee29f1802591a6a6f0e43674b8b512ac85
║  ef932d74cc53eb3239950deeed0910c11569fc0d8c8a9e3db5b7cca4fbd9a3d75414109c1ba37d80548dd859a2a45f3daa7aa889370623c307489e6c1caff572
║  a46451cdd0afe7bce1e764830d5c8f6f63109cc30ee0d8fff7065b3a3f9ea1b423b3d3886c00bfccce2bb3dc332182e4e767f8d6535a63157d4e1bcca285a469
║  54438d9c73f7caafc458720f3efb642fabe012a7a79060600ab02088a13f12471c9d510016f626c9dec2c3b07f283ad254a87cc67ee8a7b24d057f3f7a7a56ae
║  53df7911ec343d2c0b51eb2abd82afa6c076118b5273f46b6c591e79fdd8d0549390a8724684d8699a2457985df8ff367b4981cec9e2a182d3bc9f7d0321c2db
║  b22f4e8581d4e5fedc763a20f04c1e46f669ee8bcc06d859836a6798f23c53a72ee60485b521b68d082047a3521734592f0b3462c3b8f3022c10baf54620b556
║  1d2d5e8d0e5c4c4ce6bce18b2c8b90a42b078242b19e5c226e3aab6ec9e77f0c95ba2383d65501ce175a1b5859411cb2256be2f7322014de5d05b58e628ab32a
║  bfa2e882e3dafc55a46ef6bd066de338d0bedc0b3731cabf41dc2a593f93b64936435f80660df76b1fec08c7ca6828e5f22df19194db093159241289d4862db3
║  92b8cdafb4bd6e9ff12a9901b1cb6e121a5fdda6583c7601cef3adac4120ccb614110a62e77eb81497be7517e165b56b0648fcdd96ae5f5d6b55cc37b87e413a
║  21722ef1de75410e281b197ed010136d0047e5baa00d93f7d4bfd531b057218786a8b6fa8d9b21a792b72aacccdc2dac09f5051fa205b64b927f074c1caf3fb2
║  993d0a7fc75d9399d7cdb8e64b91eab01171a9c2529dde5122b827657e664347efa9970363f66a9600d37a2a76bf1bea8758481c07a24a3322774aaf062cd765
║  a0e6774743363354bfb7ba1a9dbc71ef16172b7732f4cc8a0485e641d4272c8ac631cb60b42cfcf4820d0b2b456aff950fe6b9648ae9b33a861270ce723727df
║  0ef4a84b058efa820aead5ebf3bc2e1be76ad57d908861c270be519ff906441b4755a5775750300be491c66c45fb25495e7b5f3fde204f552a2043a5164301e9
║  712a902ff9dc8784273476b45a40e61b4a8a5a9f9e812837b037b24cbd07b709c819d92eb0be921459fe8fd54c451647e519b00c007e7355caa4a3fe4a087f26
║  a70b6af294d203abb94646bfd2018934fbadb6dd1ab9151527058547d9fbf20ec484aad718ff59ba5a72803668fd8db23a6e3cc0f942d7ea81f09134504da5e4
║  6fa89c6962cc3e74b9ca3493aef03ac28e479a832e42c6ce5b69c7298840356c1e0b6dacc1b6ed70f518201b669ece2f974a165207b4f188b97f0d8795a75f19
║  5d2f0fbf0ded6e110fb7aa6e1c00224cb462f79c193454f6ac231d7d19765d2b678faee769af35bb9c65c9b0cf3861aab81a7d22acd260502dd9a4ef77e195b0
║  cce5930990d8da3f16ada1e80140a3a90c23816beb36a315426d40caadd1aec17cecd62d9d95b81fee64c1d788462bba269cee71e4fcb756e50f4d706a7c0360
║  122e5141704e57e4f93f9fdb658efbe0bb69d45190ba696298046d62d8513e10397955e9bbe12b4cfe4a0d09ff06f650fddd40b924f873eaee4ac1f75d73bc10
║  52afd36e35a716e9c3962422af4a9fabb172fc97e7f29fb3d82a8311fea39774a1cfe5613f4a8337f6969475fc032acccac585d383fff06f1d3d92bba0983bf1
║  77d7cbb0d8be357424cdf472668c805be27e8a97ce2475b8b18cae557cfd8de5077392230d7069c065b082765769bda1b5a5e29eed911f34d2a3ef657888f8dd
║  4273d4944cf4b1fddc052e1ccb95a9f0ad02f60dd433e45af69d7aef2d727ee2749995256c5d5f1c5754d1ba4b924ced4f7269e92dd2486163b38f40e288a4fc
║  bc8016f8d12d824ce7722ab05380efc9fff45bc37667958d7baf56ae89b033cf7906bf12e86987546ad3a8319d8a99c08b18e7d1c9d00d2989d273664b4e64eb
║  911070b11c47d2003e9ac67715cddf6166ea5eef469e162bffb8755a039a72061812ff650b16d1bb55506ce76e1a7aac6d4e8a9fcdb339e3df2cd0521dd7120c
║  6db8565b6140ac0f51cfd624bacbeb0bffcc93858a335c441df6c77b4cc29256b2502d6aa2147606a99a334d1d0c4812b654f0ada0ceaa4650fae0c2a1a42c52
║  034c6a8692cb0571828690ff123c484e58595aa4b7c5eced082a767fbec0c4dc002a647d90959c1b7d303255677398a5b0c4ddfd377e949dc4caf10000000000
║  0000000000000000000000060c18202729343b
╚═══ 1 ═══╝
*)
