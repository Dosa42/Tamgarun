(* _dbg_keygen_step4 of ML-DSA-87 and ML-DSA-65: polynomial 0 of the global
   _dbg_t_global is the product in the NTT domain of RejNTTPoly (rho || 0) and
   RejBoundedPoly (rho' || 0), divided by 2^32.                                *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof MldsaKeyEnc_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof.
require import MldsaKeygenSpec_UAGL_Proof MldsaUniform_UAGL_Proof MldsaExpand_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL.
require import Mldsa87Kg_UAGL Mldsa65Kg_UAGL.

phoare pw_87 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_pointwise_montgomery :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c)
          = Array256.map2 pw_coef (coefs_at _m (to_uint _a)) (coefs_at _m (to_uint _b)) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_pointwise_ll (poly_pointwise_h _c _a _b _m). qed.

phoare pw_65 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_pointwise_montgomery :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ okp _c /\ okp _a /\ okp _b /\
    sepN (to_uint _c) (to_uint _a) 1024 /\ sepN (to_uint _c) (to_uint _b) 1024 /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c)
          = Array256.map2 pw_coef (coefs_at _m (to_uint _a)) (coefs_at _m (to_uint _b)) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_pointwise_65 (pw_87 _c _a _b _m) => /#. qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87: frame of 64576 bytes, callees below it                           *)

equiv dbg_87 (_rho _rhp _sp : W64.t) (_m : global_mem_t) :
  UMldsa87Kg.f__dbg_keygen_step4 ~ Skip.f :
    v_rho{1} = _rho /\ v_rho_prime{1} = _rhp /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _rhp + 64 <= 18446744073709551616 /\
    okp a__dbg_t_global /\ 65936 <= to_uint _sp /\ disjN (to_uint _sp - 65936) 65936 (to_uint _rho) 32 /\
    disjN (to_uint _sp - 65936) 65936 (to_uint _rhp) 64 /\ disjN (to_uint _sp - 65936) 65936 (to_uint a__dbg_t_global) 1024
    ==>
    liftm_wpoly (coefs_at Glob.mem{1} (to_uint a__dbg_t_global)) =
      basemul (MLDSA87.rejNTTPoly (rho34_87 _m (to_uint _rho) 0)) (MLDSA87.rejBoundedPoly (rho66_87 _m (to_uint _rhp) 0)) /\
    cbnd (coefs_at Glob.mem{1} (to_uint a__dbg_t_global)) (q - 1) /\
    fr2 _m Glob.mem{1} (to_uint a__dbg_t_global) 1024 (to_uint _sp - 65936) 65936 /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _rhp + 64 <= 18446744073709551616 /\
    okp a__dbg_t_global /\ 65936 <= to_uint _sp /\ disjN (to_uint _sp - 65936) 65936 (to_uint _rho) 32 /\
    disjN (to_uint _sp - 65936) 65936 (to_uint _rhp) 64 /\ disjN (to_uint _sp - 65936) 65936 (to_uint a__dbg_t_global) 1024)
  => [[hr1 [hr2 [ga [hs0 [d1 [d2 d3]]]]]] | hn]; last by exfalso => &1 &2 /#.
have [f ef] : exists f, f = to_uint _sp - 64576 by exists (to_uint _sp - 64576).
have [fp efp] : exists fp, fp = u_sub _sp (W64.of_int 64576) by exists (u_sub _sp (W64.of_int 64576)).
have hsp := W64.to_uint_cmp _sp.
have hfp : to_uint fp = f by rewrite efp ef sub_at /#.
have hu : forall o, 0 <= o < 64576 => to_uint (u_frame fp o) = f + o by move=> o ho; rewrite efp ef frame_o /#.
have hu0 : forall o, 0 <= o < 64576 => to_uint (u_leas (u_frame fp o) W64.zero 10) = f + o.
+ by move=> o ho; rewrite leas0 hu.
have hF : 1360 <= f /\ f + 64576 < 18446744073709551616 by smt(modulusE).
rewrite (_ : to_uint _sp - 65936 = f - 1360) 1:/#.
move: d1 d2 d3; rewrite (_ : to_uint _sp - 65936 = f - 1360) 1:/# => d1 d2 d3.
proc.
seq 8 0 : (v_rho{1} = _rho /\ v_rho_prime{1} = _rhp /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frameN _m Glob.mem{1} (f - 1360) 65936).
+ auto => &1 &2 [#] -> -> -> -> hs /=; rewrite -efp hs !hu //=.
  by do 2! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
seq 1 0 : (v_rho_prime{1} = _rhp /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frameN _m Glob.mem{1} (f - 1360) 65936 /\
    reps (coefs_at Glob.mem{1} (f + 7208)) (MLDSA87.rejNTTPoly (rho34_87 _m (to_uint _rho) 0)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (poly_uniform_87 (u_leas (u_frame fp 7208) W64.zero 10) _rho fp 0 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL /=; rewrite hs !hu0 //= hfp hr1 /=; split; first by move: d1; rewrite /disjN /#.
  move=> _ mem safe sp' [#] h1 hf -> -> /=; split; first by move=> y hy; rewrite hf 1,2:/# hL.
  have e : rho34_87 m1 (to_uint _rho) 0 = rho34_87 _m (to_uint _rho) 0.
  + rewrite /rho34_87; congr; congr; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hL //.
    by move: d1; rewrite /disjN /#.
  by rewrite -e; apply h1.
seq 2 0 : (v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frameN _m Glob.mem{1} (f - 1360) 65936 /\
    reps (coefs_at Glob.mem{1} (f + 7208)) (MLDSA87.rejNTTPoly (rho34_87 _m (to_uint _rho) 0)) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (f + 40)) (MLDSA87.rejBoundedPoly (rho66_87 _m (to_uint _rhp) 0)) (-2) 2).
+ exists* Glob.mem{1}; elim* => m1; call{1} (poly_uniform_eta_87 (u_leas (u_frame fp 40) W64.zero 10) _rhp fp 0 m1).
  auto => &1 &2 [#] <- -> -> -> hs hL hA /=; rewrite hs !hu0 //= hfp hr2 /=; split; first by move: d2; rewrite /disjN /#.
  move=> _ mem safe sp' [#] h1 hf -> -> /=; split; first by move=> y hy; rewrite hf 1,2:/# hL.
  split.
  + have := vec_out m1 mem (f + 7208) 1 (f + 40) 1024 (f - 624) 624 0 hf _ _ _; 1..3: smt().
    by rewrite /vec_at /= => ->.
  have e : rho66_87 m1 (to_uint _rhp) 0 = rho66_87 _m (to_uint _rhp) 0.
  + rewrite /rho66_87; congr; congr; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hL //.
    by move: d2; rewrite /disjN /#.
  by rewrite -e; apply h1.
wp; exists* Glob.mem{1}; elim* => m1.
call{1} (pw_87 (u_leas a__dbg_t_global W64.zero 10) (u_leas (u_frame fp 7208) W64.zero 10) (u_leas (u_frame fp 40) W64.zero 10) m1).
auto => &1 &2 [#] <- -> _ hs hL hA hE /=; rewrite hs /okp !hu0 //= leas0 /=; split.
+ by move: ga d3; rewrite /okp /sepN /disjN /#.
move=> _ mem safe [#] h hf -> /=; rewrite efp add_sub h /=.
have [eA bA] : lifts_wpoly (coefs_at m1 (f + 7208)) = MLDSA87.rejNTTPoly (rho34_87 _m (to_uint _rho) 0) /\
    cbnd (coefs_at m1 (f + 7208)) 8380416.
+ by move: hA => [-> hb]; split => // i hi; have := hb i hi; smt().
have /reps_cbnd [eE bE] := hE.
have [-> h2] := pw_lift _ _ 8380416 2 bA bE _ _ _ => //.
by rewrite eA eE /=; split; [apply h2 | move=> y h3 h4; rewrite hf // hL].
qed.

phoare dbg_keygen_step4_87 (_rho _rhp _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Kg.f__dbg_keygen_step4 :
    v_rho = _rho /\ v_rho_prime = _rhp /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _rhp + 64 <= 18446744073709551616 /\
    okp a__dbg_t_global /\ 65936 <= to_uint _sp /\ disjN (to_uint _sp - 65936) 65936 (to_uint _rho) 32 /\
    disjN (to_uint _sp - 65936) 65936 (to_uint _rhp) 64 /\ disjN (to_uint _sp - 65936) 65936 (to_uint a__dbg_t_global) 1024
    ==>
    liftm_wpoly (coefs_at Glob.mem (to_uint a__dbg_t_global)) =
      basemul (MLDSA87.rejNTTPoly (rho34_87 _m (to_uint _rho) 0)) (MLDSA87.rejBoundedPoly (rho66_87 _m (to_uint _rhp) 0)) /\
    cbnd (coefs_at Glob.mem (to_uint a__dbg_t_global)) (q - 1) /\
    fr2 _m Glob.mem (to_uint a__dbg_t_global) 1024 (to_uint _sp - 65936) 65936 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
bypr => &m h; have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
by byequiv (dbg_87 _rho _rhp _sp _m).
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65: frame of 35904 bytes, callees below it                           *)

equiv dbg_65 (_rho _rhp _sp : W64.t) (_m : global_mem_t) :
  UMldsa65Kg.f_mldsa65__dbg_keygen_step4 ~ Skip.f :
    v_rho{1} = _rho /\ v_rho_prime{1} = _rhp /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\
    to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _rhp + 64 <= 18446744073709551616 /\
    okp a_mldsa65__dbg_t_global /\ 37264 <= to_uint _sp /\ disjN (to_uint _sp - 37264) 37264 (to_uint _rho) 32 /\
    disjN (to_uint _sp - 37264) 37264 (to_uint _rhp) 64 /\
        disjN (to_uint _sp - 37264) 37264 (to_uint a_mldsa65__dbg_t_global) 1024
    ==>
    liftm_wpoly (coefs_at Glob.mem{1} (to_uint a_mldsa65__dbg_t_global)) =
      basemul (MLDSA65.rejNTTPoly (rho34_65 _m (to_uint _rho) 0)) (MLDSA65.rejBoundedPoly (rho66_65 _m (to_uint _rhp) 0)) /\
    cbnd (coefs_at Glob.mem{1} (to_uint a_mldsa65__dbg_t_global)) (q - 1) /\
    fr2 _m Glob.mem{1} (to_uint a_mldsa65__dbg_t_global) 1024 (to_uint _sp - 37264) 37264 /\
        UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _rhp + 64 <= 18446744073709551616 /\
    okp a_mldsa65__dbg_t_global /\ 37264 <= to_uint _sp /\ disjN (to_uint _sp - 37264) 37264 (to_uint _rho) 32 /\
    disjN (to_uint _sp - 37264) 37264 (to_uint _rhp) 64 /\
        disjN (to_uint _sp - 37264) 37264 (to_uint a_mldsa65__dbg_t_global) 1024)
  => [[hr1 [hr2 [ga [hs0 [d1 [d2 d3]]]]]] | hn]; last by exfalso => &1 &2 /#.
have [f ef] : exists f, f = to_uint _sp - 35904 by exists (to_uint _sp - 35904).
have [fp efp] : exists fp, fp = u_sub _sp (W64.of_int 35904) by exists (u_sub _sp (W64.of_int 35904)).
have hsp := W64.to_uint_cmp _sp.
have hfp : to_uint fp = f by rewrite efp ef sub_at /#.
have hu : forall o, 0 <= o < 35904 => to_uint (u_frame fp o) = f + o by move=> o ho; rewrite efp ef frame_o /#.
have hu0 : forall o, 0 <= o < 35904 => to_uint (u_leas (u_frame fp o) W64.zero 10) = f + o.
+ by move=> o ho; rewrite leas0 hu.
have hF : 1360 <= f /\ f + 35904 < 18446744073709551616 by smt(modulusE).
rewrite (_ : to_uint _sp - 37264 = f - 1360) 1:/#.
move: d1 d2 d3; rewrite (_ : to_uint _sp - 37264 = f - 1360) 1:/# => d1 d2 d3.
proc.
seq 8 0 : (v_rho{1} = _rho /\ v_rho_prime{1} = _rhp /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frameN _m Glob.mem{1} (f - 1360) 37264).
+ auto => &1 &2 [#] -> -> -> -> hs /=; rewrite -efp hs !hu //=.
  by do 2! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
seq 1 0 : (v_rho_prime{1} = _rhp /\ v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frameN _m Glob.mem{1} (f - 1360) 37264 /\
    reps (coefs_at Glob.mem{1} (f + 5160)) (MLDSA65.rejNTTPoly (rho34_65 _m (to_uint _rho) 0)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (poly_uniform_65 (u_leas (u_frame fp 5160) W64.zero 10) _rho fp 0 m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL /=; rewrite hs !hu0 //= hfp hr1 /=; split; first by move: d1; rewrite /disjN /#.
  move=> _ mem safe sp' [#] h1 hf -> -> /=; split; first by move=> y hy; rewrite hf 1,2:/# hL.
  have e : rho34_65 m1 (to_uint _rho) 0 = rho34_65 _m (to_uint _rho) 0.
  + rewrite /rho34_65; congr; congr; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hL //.
    by move: d1; rewrite /disjN /#.
  by rewrite -e; apply h1.
seq 2 0 : (v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frameN _m Glob.mem{1} (f - 1360) 37264 /\
    reps (coefs_at Glob.mem{1} (f + 5160)) (MLDSA65.rejNTTPoly (rho34_65 _m (to_uint _rho) 0)) 0 8380416 /\
    reps (coefs_at Glob.mem{1} (f + 40)) (MLDSA65.rejBoundedPoly (rho66_65 _m (to_uint _rhp) 0)) (-4) 4).
+ exists* Glob.mem{1}; elim* => m1; call{1} (poly_uniform_eta_65 (u_leas (u_frame fp 40) W64.zero 10) _rhp fp 0 m1).
  auto => &1 &2 [#] <- -> -> -> hs hL hA /=; rewrite hs !hu0 //= hfp hr2 /=; split; first by move: d2; rewrite /disjN /#.
  move=> _ mem safe sp' [#] h1 hf -> -> /=; split; first by move=> y hy; rewrite hf 1,2:/# hL.
  split.
  + have := vec_out m1 mem (f + 5160) 1 (f + 40) 1024 (f - 624) 624 0 hf _ _ _; 1..3: smt().
    by rewrite /vec_at /= => ->.
  have e : rho66_65 m1 (to_uint _rhp) 0 = rho66_65 _m (to_uint _rhp) 0.
  + rewrite /rho66_65; congr; congr; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hL //.
    by move: d2; rewrite /disjN /#.
  by rewrite -e; apply h1.
wp; exists* Glob.mem{1}; elim* => m1.
call{1} (pw_65 (u_leas a_mldsa65__dbg_t_global W64.zero 10) (u_leas (u_frame fp 5160) W64.zero 10) (u_leas (u_frame fp 40) W64.zero 10) m1).
auto => &1 &2 [#] <- -> _ hs hL hA hE /=; rewrite hs /okp !hu0 //= leas0 /=; split.
+ by move: ga d3; rewrite /okp /sepN /disjN /#.
move=> _ mem safe [#] h hf -> /=; rewrite efp add_sub h /=.
have [eA bA] : lifts_wpoly (coefs_at m1 (f + 5160)) = MLDSA65.rejNTTPoly (rho34_65 _m (to_uint _rho) 0) /\
    cbnd (coefs_at m1 (f + 5160)) 8380416.
+ by move: hA => [-> hb]; split => // i hi; have := hb i hi; smt().
have /reps_cbnd [eE bE] := hE.
have [-> h2] := pw_lift _ _ 8380416 4 bA bE _ _ _ => //.
by rewrite eA eE /=; split; [apply h2 | move=> y h3 h4; rewrite hf // hL].
qed.

phoare dbg_keygen_step4_65 (_rho _rhp _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Kg.f_mldsa65__dbg_keygen_step4 :
    v_rho = _rho /\ v_rho_prime = _rhp /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _rho + 32 <= 18446744073709551616 /\ to_uint _rhp + 64 <= 18446744073709551616 /\
    okp a_mldsa65__dbg_t_global /\ 37264 <= to_uint _sp /\ disjN (to_uint _sp - 37264) 37264 (to_uint _rho) 32 /\
    disjN (to_uint _sp - 37264) 37264 (to_uint _rhp) 64 /\
        disjN (to_uint _sp - 37264) 37264 (to_uint a_mldsa65__dbg_t_global) 1024
    ==>
    liftm_wpoly (coefs_at Glob.mem (to_uint a_mldsa65__dbg_t_global)) =
      basemul (MLDSA65.rejNTTPoly (rho34_65 _m (to_uint _rho) 0)) (MLDSA65.rejBoundedPoly (rho66_65 _m (to_uint _rhp) 0)) /\
    cbnd (coefs_at Glob.mem (to_uint a_mldsa65__dbg_t_global)) (q - 1) /\
    fr2 _m Glob.mem (to_uint a_mldsa65__dbg_t_global) 1024 (to_uint _sp - 37264) 37264 /\ UStack.v_sp = _sp /\
        UGhost.safe ] = 1%r.
proof.
bypr => &m h; have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
by byequiv (dbg_65 _rho _rhp _sp _m).
qed.
