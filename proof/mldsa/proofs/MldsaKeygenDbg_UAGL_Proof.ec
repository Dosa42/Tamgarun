(*
UAGL ─ MldsaKeygenDbg_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeygenDbg_UAGL_Proof.ec ◇
║  kapsam ─ 15044 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  6b2de1914d9bb73c830c50a2765b1de93b9581d04fa4a7150906fc101cf2ca34ea9ac700911f39a9e5dc474ee75227cb18df3c82e6e704251377b7f33a9f0c05
║
║  096c3578d0bff773ac9fdbece0bdd98ece42b94de985e644d6ff8a285f2e6401a3e7fb34b19781920511554565ed5381a0e7d00baed6e144dc0576f1973f6710
║  4b13dc03405ea575654663d499ef8f7afa590ec00157062b034c2eb18c7fee8790af5095685fce7221d3fe3451e228ad3376b25fbbbbd1806e337a673cc2671a
║  d863bcde1d4f994409de06b6cbf039de00e8ae40a9611ca4a57ac3d34e47a533ff51c80a0800aaff24c16385da9caa5f7e2db98962a9f7d3b33b205dc1f599be
║  ed99464c0e54a94cc62f06e0b8e5b68b382dc512fe904279e684be7b6b62f55226d45da8c2859fbf86685f974e616566e8272ac9a14acef4808d89d232d396dd
║  73d96bc3f65da8c63cf1ddb6abb0ec0acad601081531d9b7aee6e63d257401c6d66d45cbd8ef2b56ef376b88e269afd2ed2c128de91f84179d29e0cde40b2397
║  305725e609ca4afcf094bf37748fbad98e81537bbe70fdcee46833143bddde666a8f07d9539d0376df74e414252f6dbf2f42cfe0712ec54fdd84223083c21082
║  2a492cb6f5375f4595ca67615a1cc1a8f36bc0c40e5ce1c3fb514bc619aa62d38b0543e78e218f2de882b04fa4c5e099f7d0deb2ebecedab7b6d42f2137ad1bf
║  9bc6f393acb7c5d57e9f5ce10e45c68ead5108a9783d7c5cc70ed4e8c9c0a4f8234c9b5d5491c126015f35e2d7f9b015419fa8c074fa220b604cca8a0e3e807c
║  dc5c6a7925565478ce9573ca2b956a36a56eb9c324f55a283c605d76ce7e0c7ceef35a70890c93d51a2c08bb9bd14369f6c61ebdb30635435baf8b525d0d9be2
║  3eb4773aa15deb2b8155bffaef68c2812fae124958704113b8c2b03b030204c6e3330879de7401234fe2a5889a16147e8a48fb26333ac760206262fb9e62c652
║  7e7a41229d0d757be41ff9c58898503bfcf10fd0ba921105608847936eed7ec6a60a7b18f64ddc126a0178b84d1774650a532e1f3a9b7894da136f67e671aeac
║  de6f4cdde626cddd1853a756bdac271a0cf2d0d5ff2f737deaa10d5991bfae3c72ed676b78729ab8e3f3f6f41c0e4cfe4c7cc69dd13a6fe139d96018710efad7
║  bd0d114f8c4eeb3f7a970291e1e273479a2bcc13bf3dc3b65a790f4f91a2f34616cfa1e9281ea0281b4f1472dc78e1f3c47a6d8c1e504eaea616b8977c837165
║  df15c0cc93bf4c12181e7e95d94fa3755660ad9225a4e1d98fd4b576a10e655d2b5f9e70cb21deee7f09b871f82479fce99d0ee700f4e82e28995a40143dd5bc
║  cc3727d8266641946188932a7e206e53b8e6775e089097ddbf7c701174b838b3aa8af471a0877e19ab96fc22146c0c1bb88b546e169a3c60c341cdb3cade2e47
║  bebfba210209f7ff07dff030857c6426d32671e39b24f56f0f3156a4cc73056ae800491067f214e7006bf5e414acbece19e52397394144e11eeebd30922c60cf
║  7cf7e18bc5010b79cbbf7127673342917ff5e6e8caed29928f83316e15673a4b560bf517d1875df32bcd6de6f4ae9e776d75813e0697a4f982b07f7085c4d96d
║  19bd8ac5f3d4875dfa7472ff61fec60d8176601e471c23f17cbc63208f354d9294d24d1c439c95d1dd2d4c53966db71605e9e0c460b139797156d1655f1ee6a5
║  7245b94a28090d009a76fdacd9f85c86225ccf8368ccb876e33cc3185bc05db2a09ad1504349bd3428897b47d85f30e0013949ce9d0c4d919c4fed2329fefb53
║  fb6bd4e0414267ecd68ce1d387399638e6ad85d31383fd44ec22678e10363979063491f2b8a3e335465dd68744b4679a6da0d1a58f2d13eecc8cf15211d01821
║  c4546dece85476838dcd3191cd1c43eb6dd5b136892cadd0215d54cd8872df4994e70a23eebcbfcbf18f221dce6ee7e14067056a455b3584a9df7259bb58734b
║  309a2db7cb97d4b7d2ed941e67dd81b1b3f080e569908c3fa18577fd213c6716f7266c7530e5e60e8be324b9e1d1db2dfdf87eab2e5be007ede096606f8fd1a0
║  b90e999a330b8d1928e05aa9b24c715fc2b73a2c98ccaed174c6088864ce06d72edf429171d0bfce9b85c19c478633d79d4af0c1741e19f1a1e522f8adb4bef1
║  6664299a1b2578b4d4ab9289272bedc615a7fcb1139939409efc208f3d4f4086ff017b42780311bfe78a1df38d88eb19c4f6c03e5a3e0100f61e743499e4cfa8
║  5ef42e2506a2f34826062acc76ab7e65812ded6504814e514ff34e9c2525ef790825497ce74eb4b389f7ee79a012e4b0858db8da9d72a50757bf64d7f8241276
║  a268e3c49a04160ecb6c329e44ca3c2fa88f476f09ab20a6a0375a36bea38c4d5852e840bc05d3000b8f648998837996f7a492fd513a1e8057a89d5c7e333316
║  04782b55eca0ec6c863db2cbedb0da4a7f5fc7ad268e03f196cf3d08623f82fe9b82af66a61541481d573e842195776bfae30da736ab2179545dd68ab0525cde
║  83c1d4f15b70c0012c2e2019b192b172910036511f3db902577bc45fc2b2682d1df9c00537d4d1974be476295f05355384291af76d8b2980c89de818784a3bef
║  d9ec51d2f88c3ce6f70429bbd989784bf5f72a331e4282f72c8f407526b3137c0c556dfa9dba5122c7daf8a9be35632ce729518c6af3113a480ef6215251dd87
║  30222efbea0673a680c047550a994562eaf35037ad778fe575006db062c5139aee087aad85b40cb2a207d4304664246306302c8bca3d97c118f8f0724a9b1ed0
║  fb19e30baf0e4eaf25d57534637e52cd769b046e0b70d12cdaa7e385bd4892884bba24df9bd53375a539c49bac2a973c4c0d458295eb519a07e5c81a28d355a4
║  47fbd2f77cb871222ac0fa6be191eeddd2186b2900d18e0d12ce686a0c21bc974ee6385f503579f470e46f56a03f08a041a17601c3b92758fcea2c66ddfa0ceb
║  d66436cd4958fa49f72457df13b3379bfddac95e14c26d408eed77cb9a238907196c39373b0f86d99641c28f791e04edbd12fddcdbcfd5be102fbbc9251adca3
║  6bf9a7880fa1772bc59385adfdf6128868b5d988c9bb3db60c7e08b5e9ab26b6a71b0465e5d11b73e02fe0ab0f6db11e5ac0833ac7acd6ec9631f6cd4152a7be
║  6e8b7081951473bd7f6edd863fd382cbec7fc2e41031e761a680cc5c60d3e8b03bb0767264afe25d69ede03e14a91b8c65a5028448a250577f61efc0facfee0c
║  cd898a1becc7e6d42cb29c06d93dada4eb28d78e38d8f5463bc719b2beaee914f5f80ccbc128e1f1343366785cacade9d7d6f0e5c6a5653a2ead12b276abace7
║  8216eb0c649f80af5f4709d1e0369097b094ff76751cf270aa3785b7a1f1f6eef10ce8fbf21d758d8540c6a9f251c5f745ee925a0cf6c3201a0373b790038180
║  5ef7f258cba5fb32174fc9a7880765b3457f7dcd5e8cdc6830f37beef9a6f9239b859bc2baf0d1f81aef9607cef13ce21813001faf41bec50ff640c74f8dafd6
║  edb9b9a91b4f9b6c336787632fba44acb8925f29dd1dfeca7831301b438fe4c82d82761874dfba24db7b97419940dcc09cb62de5a87128bb46353d7936b8eeef
║  1304205220668c218bbeea3321e5efa2d737185a0e0b07f9176619db36a3cbaa80310de6611006a93ce8bcabe091675e53b5efbd61e8ac3e672370d535c40d0c
║  0e7d2212ed0505cb94173120286e42aac763cb1236398a3a6213f872f9c5770136eef90e2ba6bfb9f49a5ecb76a0e20a82014ae805a4ade515bbb99ed3064c80
║  2b8c4fc9fbe2f67f7bb010c8282dbf60c5816e12dc9e5460a9f9ae6e2d4f9870d2c64ad059078222e376f45b884a8a5ce3682d86824d2de00df07196e7105777
║  84747739aff715d752b3c7e8a5915fe1425cb15fd7912ee55f30b31b8c88a140f87b88646c934105f40c2f29263e229831c05d04ccac2ceb7d2675a6857bbc1f
║  74c93f7726cbc8e2a991c5543cbcfacba75136f1bca884ad8b63f2b05e5868020ea2816c4ba6e0896ae311a147f3181560619d8cab0494dcde36c0fe713c0c35
║  9b1b056389e25931ed6a9286ee7af2cb64a80ecbd4128b4adb3e29a9616db87c5140a0b8f9072c0446583a69a35a6d9eb7965e4b261927994ae6f184dc031649
║  95c245e5dfa461c1d99ae77a521753e9f379a770d212143109daec421eb8c2e105efc953ea50f716af378766b2116e978390821b634c692aac5cb1cf7c9816bd
║  85ddfdc43cf42c138aff88ce75f2536d98e9a23105247f5e1437296752133a23573abedbb3b2e79e61ce982aaa7eeac6a50cdf205d4b33229b175546b23826d6
║  292db5290e4f2b90368fb4f12f32ca16787e602b8cb68945c4e56d2fb8a5bb965dafe8f07a09b27335f9215b43ff2e7412fcb96d51ef4c8b472d4f6787cc8c89
║  8f2d3d98312f330c609a071f0f15d1a98b21b5ba15c4c57c59c1cf1e9f5cf697ef89e034cbcfc4aec829d8d1c39e146c8d22230800f162cb13a2a1fa6537c6d0
║  43f635a7bf1eb9cbf2ab4646f84bfb098fefcb88f4a207fc9af58fd6afe30adea9639e956ab1e8c79278d62826d667501170edcc54827660cf3a8a47ed88b2ba
║  8f8f7918a6b11cf9696b76d39f343cb44b459552b2ae8b55234b4548c1f1c9f98872b91180c8a4d8af729abfb164f6d2b0029f9fb0dd6354efb4f7b3c86e2645
║  6807cab14d11657e464ae49faa04ccc5dffa1ec1aaff4d245805b7ecdf261f55afe2d10b55eeeb025a2d995427bb93690856334cad562bfd6f0bb3b308cd871c
║  ca4d5b6960bf164839641ff81231d9c0b205e432dcd78216a37c95e0f38888d49c28b8ae4c5a4398aba931d1c5847df8113397a76b3c6da378fa5485a15b3950
║  1cccb0e32219ae5e286c72da7b9b9812a32b917f6f4331283d3046322fb0936d3f399d2c319f5be535fa6af99369c8e4d1d19f753c4c013110ce676cfe3bd249
║  e5eb59cf3286d98ea0a0e62015c696b1a994ce6f368365b4e7d61bfbd0b1ce814fd00428f6e39268d3bdb94a45602159baefcbe0e28623177d3394e6c3036b1d
║  851cddfd3a421689fbd30e2473a55b9da82dde4c16f4071f5151001888ac1c100b1c3d531ee71886579aed4c317dcd6dbca70470aaccdd29e1f54a06a203552e
║  580dc305b51eb70f991742e5084fcfff97e95497bbefdd24be15c26f0fec891cd330c256e35b17b73fb45feb823e1567f67bad10700c37c0de5358e1702b85bd
║  4d35317a1facdb4ea5da85bb495d5decd9e039b0aa3f44c38c928975f466f32d9297068f809b27e31407a58ab5cc155a6fc2d9c52423fb164d97913e93a65872
║  d060e5cc22587c5a4a49c39245469a70e8c3efd3a4eb8d515ec270465edecd3e9a25d32d0b01ec93452c1b84f693bef670aca8641dc7ed55d644eb25f3f6bdb8
║  88ef5d08999186880fd44af09356ba097934ab7e7b3fc48c1be7563d2557ce0b6bf4b26f1ad575acc05074807eff54f6ece968a0c23523661c7f32dfc8b9bb36
║  793de83060d132ed046c5ebb5e20a43539ec61a7e07ca73d41900825da2e9142b272500f56d057d8e6ae6f2f78cf69c190392837610cc0431277bdcecef2846d
║  f290c5b480afb7f7d7baa9f88f4258f3b81861a23d3a513974cb6ae93e20f436521cffb636eedef90b81496b1f978845b839997e37ca8e63de89ecc506e576df
║  cedc4fbe8957f74ae0029bef5c0081398616cfd011c1afb2f333913ed6eb81eecb2133e0131ad0294b7c79e2362296e3b21aeac83c26b9418251e837dade4933
║  4798710b0034777e81abbb332584fdad9e30267f7afb77f0e1764bcfd6a4641056fe27585bd799346af6669b9225c551b437f01f196d24da46e4160112f21431
║  e7c4da07407b2da02345e1dcfb1243db852b702d6724bf0ae009962697dc406bbea9fd3b4b2a458473b715f2cb62a8df29c1e988d5e9832b5c9a4261052aa821
║  06b2156f6360414d52f352298abc4e9801407a4e139d18e74738823ebb3d4f5b77f576f5aacb4bff7bc99bc3f04a85ae13e63d71d590200b437800ecd9d46fe7
║  9e50621baa56d92de2a98cc326de21b9f33bbeb32015fa09d7246522cb61415c05240f121d7ef9a9480a60c77ec0f915ec14c4e92012d92572e52ce90c80561b
║  5eeed8d1d5da39ebaddc5e422f0e535b897ac4b466e6c83072d29cc287eff8b88da8d49c3d809c7085a3c810d42f10d9b84e029c3b8b6c26adfe44ff9f2308e1
║  9302422f4b50c609395bf9f2756f68b7572abf5972e08f48f652b71ed7b5db29f9a3d3e25945cd6f8a11b9dd3661b48296c4186d638ab3f90d0b7bbae83a2ea9
║  f741715d17fc21709c6c14f62e4e43bc8c91f2d7697ce74945be60546ef8e5510d79b7ab8109cc10eaf6710df049196391d231e5582704aefa45831718e11894
║  9c4fae4d988ba3019b711b1eca7687d3fe27e7a73f4873d6ee71d1b7f84d222da962c7ae1c8ecdf46111d3c1b02181d2784765ec2e9d08110467e2e380c3382b
║  141b2b2f86a7b2dae40617425d6a7896be11385c5d7f9ca5ec0c4b50616ce8fc2b464e50aff3fafb395a9bb2b5196165c30b9ae7e8effa000000000000000000
║  000000000000000000000009111920282d3137
╚═══ 1 ═══╝
*)
