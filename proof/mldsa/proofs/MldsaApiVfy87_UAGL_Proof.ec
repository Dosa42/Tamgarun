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
