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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fa24f880daa2d348d2325a6ffdccd4615cca9e8816f74292ad58595c9c8d76129266ad0583e8faa7252305887201888332e430681104ab4e0b2978ee3f3b1c05
║
║  64256121f0737002845c893a18772e253920bc5c3750345cf6bfa2bbab225b33c8db957e65ed774f7209b1ca34ec427ded5d497c3188bfa533a46df0b700f0e5
║  4228a7dfb7f6fbb3f0a5be481f02728d39eda89817743c9e54c20b3dd0dcd1f75ba645adbf0dc80531b86de574f627b23ea041bea5619c67d1cfe32e9cc54e81
║  77caffc5a25c31ea1cc6c149ccac989c1374b97d13f8b971a21adf8b7e5ca1f89daba4b2a07d093ac96faba05b6fa094691513659f19a9b164407bfdd0e7aae3
║  9f239854f66fd39bd4848b330d29e4fd98025f06946061078c8878a300a2bee2850aaf880fbf2130e28f9627fae2e8a31413ab428ac27e583045219f857e5d01
║  15b43820b0dc7fa6cb7b1dc072f5fef7e47eb3312ebe6f4b373404d218d8f47280d89a349697ed4452c0c88ad6035530f852be18e34f19d14c8833cb5f56fedc
║  0b4f0304e76021bc6ea5cf08fa28d51851e6150993e5a4d3d46a3126ec5bd807f8171855f1efdb9f7f7dd7cdf58df200df843ec4fc946ffa06e23671c11cdaea
║  78d19e5411f3ff40aa0cef66ca21b7761c3cc57fa839531f3bad0eaebcbc1c675d132c6419fdb998daf32fbee6956d2102c03b0a07a6121a265858386001e969
║  717eaeae01fe6d06cd16f20db7a06140bf53297327f71ec8760b6c1c596244b881b29d2f6fb86340f2c23aab4a99141583d32ddcb47b3bda9ea3a22129c7e333
║  b12a4f1e01f366c6994e3b1f644ad8128dfd87716458d69dc21f30d58d4fae88bbb19c6b1e99e088b7b47fa546ba3a99dc9e9da7a661bc7d48cc8f27f0fc2592
║  f9ada93362734b5b887b88204b6f62ae23dc8ca81f8b5da126921dbe637f9249963399135d6a30d1ef67f5ba80d2f42479050ac37be7aec2863c284145ffb01d
║  5ae75c694a5467e7fe54aff8c73afb03e2b43fada603f89b3282f720780c165843fb1bcfed3dd380bb4627f80fc17e6929865fc0c1618d4c1aa685611c07006b
║  926db5df8b15d0ffd3673e192b282aa0417304881be0dc5ab6c507876564c61c2304a31f86db1adaee17165134d9f069a221352d7338326bfb8fc629a47ce256
║  fd7a3ea17843389b41b988ae461e19bad20b06cab6ee17c73210bf83cae97c4bb27d82a4f0bf33251e58f94d90b997ccf5643cac9857939588638c1da55af060
║  6563578ec1c401001704e72f5a12596d66e500d280a6c6fe515374f1f203e2a66b87aad684d834e7f2c6d217a8b4d85e84f54e8803362f09c02c774c06cb4c3b
║  4e7ec0548a604c230f3b9ee96f90a3b93baea3dd2c4d6c8de240eb8bcaf462195f270fedb3702264a6140b50a00f4cefb7755ab2abedc9740b6c31d8cf91083c
║  e0905eccd192777bdd4a6b058f6319daebcebba405417e58b733a5be840d0ce0923c593a6d7d39227c0773b9d9a832b2ba35fea80b8f7ee387fbf8f0d138fab2
║  dd5eae38ad49a6bae614c4e1b9e4bcff3c04811cb1d2591e82301d5bec394b87bd554b8b9f22fcfbb5860a454361679186009a2b2d547bfe55f6e1ea7a12368b
║  76a2b25e897c9f1325748587e15df15412897508ed8c0c55250aecc02e1c7ea38c542601317746321b6113bc2efb4cac45bf8482ae18793fa89998b719df308a
║  69cb92ba9a67b1361fbd936641e673f7012a820cbbf0d0ae6cf4342df851b50c64ac8ca2a89fed4f2f4aa7e5ad9cd17f1f40e0c7dbd1c3dbb8360c595df6a288
║  900078dc477e4ccc8a53e72404f3a088ccd54fd9d847e3147b3b6028626ecd21f974d48245fe0b5c57afd24c1af12d5d4d63fee559ed820dcb28d0606f0b3b39
║  c6e77b02c599d592fcd2e2b46eb06e7e56b72e7e70a43cc60d5ed06a701a98818860163e55c87710a6f0227560d78a9c9ae5eeb1b62953bbf436fb8955770645
║  fe4fae18808a14ae857995b3263d83b7518d006c69359d282546dea8260b7939a7a0cc03e2da87590ce2d91713f2cb71966c879ee80f1fb17d67c908761092f3
║  af2ce7520eacc6e74c00372f57afa750c45448e30d841601ba1467be7b5886ab9d5040519b0ca5b5bdac9932cfaa3740dd9268e922814ea2bf2f6f6a4451cac9
║  e3cf12de2e4dd29bf717e15e22f6bd2fa4919b0f3f241e26ad48e0d6347b8b47856fd7284fbbc6d72f350d744fc32b9e9de26e23ba9f9be60e3d5fe969342341
║  610aaac38d4f55b602f053e8ab97cabc029f6ed3acba8c78ed5ee9452ead78874e33c98d71db38cf2ba6cc3fb353f0d2b2ceda8a045d7a4e0d4dc1536d937e0d
║  09a06a7ec81e1b3687b66894bf7d97e1f92d36f95e6655638e6101a9f561675129e1721f6f555d73f2970ca0ebc838d8a6ba9b8fe488196dc396f1af3edc3f4f
║  f98d30978ebf373342186c9aa0b0b1a5bbb4b2edc9a1ce8018f8c9d56b72b01b09ea1d355eaff7579f8b4f398c6ca671522258ebac6729d8c43d9a0287c5eed3
║  1cd6c06049b5caa43ec394b9d08b3c9eefb5c399581c6535d8dcb6b3480a3911e6c59eddf0ec03c4183513876aec2799c9699c13ee7c22bf5f16b8927a9fe69d
║  ead3201f713d670a2d36f6ed0e7618ef680b27e4498f470d8bcaa82c6aa408eb5a3f06a4960ff1031516b5fb870106f258ce5061d040572e0046d409b61afc53
║  7544b5840f7c4d2c9511bd76cd4c921bc34da93b5b029ce518b715146d2d441025d0ca58278f23e264b385e2b60f5837c92c9066fad487b40334b503f960f1cc
║  bc659b4613028ed292993da9f940e04ded0caa4e289c8a17176e490dc3d0cdc795e3de33e40fe3979cdf0c83766b2385847d52e33764a5b859e1376eb2343f53
║  f39153daa1f153e909b6ab93ee77a3ce2e23964e16d721786bc2a338893a5b7692dd58b51959bc4ce335570e9880d5edaaa4168dd51a6943ea8ee3bd03f3064d
║  d511e4a4a044275df979e087d0838cf0815d4e0cb15664fa2e96b3e2e986c45170d673dc821050fba1309ffc06e485219f9e822920c0b03e5db960fca543aa38
║  134031cb3b4c02df7817a64bf814e95b2cd649d079609669543768ab719579e647ee1b9218b1403f2020d95e7a78baaefa16655edcd98eddd28ef898a38e40a6
║  2cca20fa34815cf7fd6a82d102a7c4aa52f9e0a7cecfe4759f8a76b3696a142c9ad4d90c15decc0c9bed33b60a95b7693258fc8f18d5108afe9a8d67cad7f628
║  16965c3fcd5556fcd0c1450ab00a8cace27055d5fb61120d80094eca21da9fd7686331f89fa34952dd0b9aa2441cef629bde6ed86364a0fe1b4b4c5abfb7f5bb
║  093a4195890c079ec57db867035f02154334ec2d75db322a2a941715d20de63bb1d384834b089411111f2947aad8e1a3064f84fdc15e0d1ca9c189966aea918f
║  917593f8543d87010f83c879c15f8bb74d28dcdd8288e17548b9e3b8fcc0f7a4f2910d090be47ef8cc661446bcb2b2ffd5b64e7b5c3ecff278aed6219e1bb0ca
║  a82f3aea25391a4310b444e5a42277cb459cec23e69b568f6fdab33ec47ad5b06748dcd11d5f08492ab35df0d5f09c143f71044c188998507b52add8a8ee66fd
║  20ad6770e56430065927bfa77ef5cfb3df32cbaab9643aafb602737e60fd4b3ee031a9d29aff4d35a30c6c922a179e6487e4ca8082ebf2bd700269851b4936bc
║  3faa4052424d124cf53cac8d1fed2f39e99906055c802a9a6e823ea1a98fa45baf9c4f5171e8aa4ddc913026240370b5d7bafcf867d77a27e52e78f5f15111d7
║  47ed6d6ef9f397f31d8003e34abf0fba2214ab6e06012e057d2ec3f4157975fcae88f8bee6407a4682eb5b1807fe31143e86c89334c555939a061bf58edaf0e9
║  06d3a3c714a28ca63e14d42ebe801cab4d95d1a642acf93e4274ec4302d5496732378f87bfde1295cce26998494dd49c70d0c44fe591b35a7ded263e67ef8f5a
║  9bf1f8304cd55e8ae717b34ca848b3967928b564e1f11c42a30cb946d34713de542b9d684491251f49686b441efa7e5c1f7d8e85e08f53c70f8fbc4c72e54c28
║  7da20bfa5395e01c6877e14a9368b06b6fef65f345dc816b4d71c369c01953eaab050a12650c7e130e7185f0c6894b49295730c29c470ceec24c9ac896350951
║  ea7167002832a32242e63bb71c4dd755a16943fd5e4309d914df5fc1fa33b36eacdffac34e38f984bca09ef6346db7c40a8697de51991b332969e0c75b6d3dde
║  e9d047796069c7bc4054b34371181ece2abd89ece03eafd9962bc18f593c0c11891744748e48b1f87366a98b87cada937db9e58b7d0d07eea7befba5b1a48fce
║  df1a9d5c3177b0abc29c4a24d9f7af9ab0a3c36d750ea4fe6860d87e77c65b3d72097a13035589c2ae22f98a0626124591fade826658c171b2074424066e3aee
║  b0803b7af36498f6400ebb9bc2485f5d0534bb08894f56bc99ebbfed0d48102b89b569ff96ffb36bfd819210ca8689f04e4ce1d7c232415881ab78bcd947f181
║  e15c6415fdf0b92cd37d01c7da419cd92c8836abe130786ca58c65cea4005a092ef697941e7462e79503db4d6e8173c557b8117a8cfe7617d621f1f419024720
║  21b1668dbd9433d4e5ccc80a9e110af6927f76d2ffea4d647f479d4a78d63a7e155d84163df76db187cf6a8e6a6744fec082082eae289bf5ff91fc4cfeacabbf
║  7899248fbf22651f3598dc1cf66dad41be0a16623181d88d63cf635c7beebfead389b7da5ba81d90762163a00adfea607a2ac73b4071cee141be2e5fab0b0faf
║  7bc73be09975b5afb887f2239712a920bd25f0102db892bb800910d73886d296d2b6f5a8e37e8b8a7956cb7a4b9d4773da6cf65fee996e8a4feb1a91b8c2bac4
║  0ca2a800432d2a7b36bcaf7c94d72ff04c7190cac4906a6dceadde8c776d03ff2212560b876545040e8f82e7c5c40bdf740c5f2be192ec6846acdbde66b333a4
║  fb14d6186599a094e36939ccf5b681484f5093d220f86efa0227534d014c41c9f17afd7874328c93214288eb62e453f083f087a99fc83ea15e9ee767b9bdfaa5
║  b6d25b2d3fcf45fb5a89d67745c7a4754e5949d51a55b43f8443baae4502c3d1cbbbbf52b33ac27f6a89bb65fe3aebba6b94abf65bea7aac05448e7123fe2d61
║  f60bbb4254b44645b925b0dd8c335307320c1d31ff54257386ce72148e04d971946402e8bd9fc92b16c675533c54b60ef2998ebf3727a5cd3bd2ed62c798748d
║  64509137acf1b59af7f0f1f0ed093a3f30f8a7a59deef9aca984becc5dcafd507176feacb6408d24dbf6fdfcb4fc3d9fe93f22290dcc1af0e4bc822749467762
║  3c75aac348f9c3a362c08ad4e72f36bbe0cb63e073b6747c005c9cfbe57bcae40b750272b8c2cef7e5f53f499fd312f5856fb381f6d2c178f4ae44ab873d4b31
║  cf317706a23ffa29f249c16b02f649ec1b67e1a5fc6070d9c68b6549d28d0c3a9b20226a0332d931069c0822d46345395b760a9f872daaf07e1de3d4534e6bd0
║  a310b3b0b8cda7cb8ef0fd926432e145ec647cd62e21ec7f934cd99bc8540881406fb0e173879dbc6c768fad59c2d9a413019dc3f3b04524a9de619f4292708c
║  5510acad930a9e4b840644eb01ae3104973bb05085b7dd9c56d112cf31a68cea328fffe3c230289e6278a8eb652567b2e5c38cb195b6741b3a7baabb968115ad
║  2bd2e9878fc8889d1c7446615cc254463471687f5b347542a4c4383caa77320fc5a15a3831221f9c433dae654c9746a2266832e8765bbce7b060b8ae6bff4bbd
║  51233e48f881f1c57648fb3e37d288273045245ca56af36da3631d8772c4a40cda41bd1c206730e673195047b33f52cf1750f55bb7034816d41cdffd951a8172
║  294265acf2245acecad2fd97aa98e0b822b1410abf8b7d4534931fc1e12e188e2c420064c78a8fed0d377f2a65d3286af91ea3b82d028dcbc7483b3d9fd8120e
║  b21307980394d2d9d0e28f68665741874f3208fc2400fb55e2c747ab25bbeec10e43460f0e2c0ca0569101eff5aa485b9d066001865818f988dfa0094065d9fe
║  efc7934f04caccf4bd84a23e9556e2549f15da835833721245cf58de3ac5d31b8efc6905c9111c55aff26af7e3e20bed9db64ece31d0645748fa6415e9b319a5
║  95940e4b3260715ebb40af11c4c7c4d6028fe55635a1348253d99c058652869e8306ba50d226691214edee0eb083614d4fd440c66442e4aae5eca1cfb7453797
║  0dfce1cdfda1d423e77d3535cf21c50f09534b195cee411302efa5e5e921e5949480fa6763901e122592222e892f6a74817bcd5fd58b56c4c688bf34ef14e99c
║  4b903dc13f7cadb7fc370c5fb78d49f54032972d6e7fa5903ee483ed18c2e82439489531f45eb3b5514f96478c9cabeeac1dde650e838fcc0ef1e4adfbdadaaf
║  97f5748f0350a4a97a025940a155e40a0c888157b5f928c5998c57ec2d811fbd1e1dc7a6cef316aebb9c287ba9f6a8b41069a94b7edbfdafdaf0763594e6753b
║  0c1112244c53758d92c4608e96cfd21c3360686e7c859baaba193562949efa07222a45c9cacddca5a6acc6e41315546d83e30d1f34a2dae30000000000000000
║  00000000000000000000000a0f191f272c3238
╚═══ 1 ═══╝
*)
