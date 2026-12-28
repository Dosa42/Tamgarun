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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b7f6ab297d5b8ae734d012524500fc2a835c9a428d8ae71ab96cb6822750b926255d5dfed7fd9eb927074f5f9bef8d4d114ff29d00984367e907aa32e56ea502
║
║  b476604b2593f91280f34a91ad0ccf242d7e8b80df2451641113254f1adfc7b80cb8d289342fb88ca81951a0348a292328735e0651ab07253b93024d80f55642
║  12c6d960558ac22b28af4d8b93e730e8745399d8da07b58112a473e28aa53efc60f996fb30db0493a19b087970c741bd1cebb8dfb6c90997461c6e2f8f579622
║  a79fef0811e8512000fd8d057c5a0a129b7ed1f2b1ab6710520cc65dbd3702714ac0acfc64e8b62bbd094053221a939cb56c0fadf6cd8edd68cda9637d39f706
║  aba82515da1406010f32acdbfcf06ac99f525176bf96f63881c8de51d37a26b1a8c22bd330fb37c90584ef4d8586fc71d9ed2e3d65f5b6ab8328a9ea6970f188
║  e009b8f75dfd20cbb1bc0de8116c229ed1912f85674d4eb0db4147139ecafde8a65aca4716fc99b25e87706416c899e65bcb1354dfaf245ba90d231ea386b400
║  e2a7bf2b895a01e6729ec4f18f81864d3598580517d662bfe7cd9bb384f4ab380b4aef528fb5e2e219acfc039ea08c189f323487bc47bb6cee318484cd65e35b
║  f0889985eb6d0485a2b62a6fe8fdeb31b34f215f51f2e1230a43166845188f4dc2e16d0a6c052b11446326c6d9c40cff3ee0d9b9bb359193e702d773c16668b5
║  f6f425ae72791e2d00a5c170f7970b1fed257446e3a3110fc77bd4b15d6fcf5fb2711fa0fb66fa7fc5b97f5d711420cad811bf623fc3ddd969ef37f2f3983ed3
║  d218e7fcc897cf776a41c478636fd112dc9d3dbf6574e9e83441b98f26dc7f2659dc80cd652b5dd1d55ec8f2a051bf68422b9af30edaa12d273e70aa401e056c
║  701804d977d40efb5c99bb085420932ed08aadb44384799f66067639d6dad16de936cef495dd9657066ed04c19dc2d5ee178b35f31a9ad6985071ff84202283f
║  57a2627d6fac834a4e81153834d54bb90f56485013a9b84850dc57766e9014f0a70d10f89929fcfe149be78a13a9fa0fb5ec702345635be1de8c41ef70696285
║  9f16a0f654e0ef3edb3d4492158e90c98a54575a1e3e5f8ee759b4b9be69da5745a909f12320b45af9744831112131d13dec5ec55ef13f693e9e4079aef75b86
║  2d34997d57f51257413275fc7f93d98393833ef196437f503c5d0e30ce6c567275b570c1a7c80df9d474588baf28447c13c1d2c11802df8533806f91d3610db0
║  83b27077297af55a9fab34e0c4dff008a82130f21105eff3ead6a1cd30371e5d7573ed4340444a43f63235f86fbca4157ca7cfef9b441480dfd917ed520c0493
║  7c1b6382c4d00d37ce41afacf35b3dc560d1936616e27c17250971fd677315c52b6b41b64953715d6868d4d63c02b195a332c980af29d2b95cb208ad8c590fb4
║  3d2ddf604d06a4c54ddee62f2c90739dcb636d2b6916753d4481caf8e71246fe675a5d870721552038473a9c845060dbe25d48b48623965722bd2771c46067c3
║  79b0f385d657e02598ec1d7e244aeac97075eea4295fe5272e6545e6bb92e0ecf8f8695c82e634e41f1967612724c9e9ea65d63501de6072252614e45a256fd5
║  02eeb0f96cf4993b692a3abddc0e1e4eaceb5aff59abf2eab3ed03071b525a9fb215614b300fb825711aa5fc7557421f62e75b15466bfcc84f762c9bc08b1808
║  fb8d5e032071325e808472f44e2033f7887af7c57c7be0345646bfeaa4b78fac714a6e20160aee758b0620e440af16efafcb0f29521eefa6b683c81bc12fd909
║  55071063fa56828d56620752b455215f69cbbe3c3f0f9bf94fcb0ad0c216dd22102c3c55a8c9a22865823b4af1de293bf05eb56940b253f9be315558f80f6677
║  3383c3af209f8f4295afbbe842c31a24becb74c8960e0792e470057d1776a1e11c4be83145c296f939cf3cd74f892e7e21adbee267b08149d60821acb3b3feb6
║  27c77c3d1fa715db20bde94dc50a6307b8b793df1a14bd6df48ad672f5e24dc4db30ad76219f2ce20a2cca1afb878b4d01f7ef2b2d7ce58cd63aff597bf7b66f
║  fb0250ea006070edad330452343972a4b618e529ecce73928f103eccfc590fc3ff32ca7743848771993c0dd281dfc7051dea9f6c539e0008c3c048c31b50305a
║  d1a5e6953faffd010bdfa1fabe999ff0ad50c6fdc0d76f636767f47e308eac87a47206a2148dad87acb307fbb6d7296df1fb6f5ad7ced733582b3f585924b7e9
║  70f8fd9cae9cfcee5b96b1a9ed8f00602fdb63c95dcf2788961ca94c40809f046f67b678a9a4a9d3204f09f65f3aa3520a41a629f16532aaf9a55d005cc95c26
║  79c050a6677d5b4e3be76306362dd93b0e359193cb299a16a1b2664ed87e99fffb9497765ab6843d03e34c0a0c3d47b4fc95c4380362458db1eac5dcb1cb93eb
║  f23f14cf69dbd3ebb4ec5098100c8947fbb364cc28a16871c7eaa7950b6f86353c9402974e7bdabb271374c315c3c05f81bbc3d32cc27e44f7de798ab63b6c64
║  18f756a3b3f8a97464db9254f7d9a3ecba6f11b67f8e3197bebe2e327bc2e3e7dc8b7da6723e9a9b7305fd699315bdbf17f73995fd43cdfcb3304ef23c7b8a91
║  4a1baea9285e19e26a078523f8ebb20337ce459d4380b82fe63e3be8d62af5a275316e5be3da78064c85b39eb43099bbec7aa1bcb35a02aab1b3d3d0c87c0778
║  72c4998f0fec88e270b952eaca030e9e9550ecc7f89926f924c31aa294f97068fc6e4fa82be68a5cc9fbd748d0b110eb3ac34e83fa42ab1e0882e520c4e2281e
║  251a9b8caf34cf8127382cd1e6f57a4af8fe522827d53e2922af6112511dc922b7188c2c7223f91185b11b324a113d6b6f4084fd1e6b987b4bf37e7503ad9798
║  64e1c1953d5d430815cc105aab847c1d6fede6429e097eba3d7e6dd27fc8066dc49bfcfb3041572409f02ac8afc9d1987a0c3ad0a9600c8490681fa181121ee5
║  b375b9efa191a0be6aaf63eed4b5a516add408057fb98351bb0c9ad915e5bbe5b39b89d902b9ea503c105a757ebbe524a087352b93bf87e275445c4510423980
║  0bcb5290f16028e49393166e27ce5f8e7c7f23465831f8c103dc2aebe0641ddc9b05c218b7af79d373e7ac14c49ff4ccc70c0f5a8deea4e0542b358216e7cf2e
║  48a7d834bc69f8fe6d8f600877ceb44c2659b92b0707cfb392c35f0eb5e8f26d6112707022e4e8a24054ad27d7dd5299cfd90f36694eb14af6d3093e5771a6c4
║  9d38fa2296b199808b6f9e3e5ac3765b515181754bffe72d91b7457dcdfb44c5cf19c8df638143b053f0de2a1287526e957d42240df5f49837973231f425136d
║  76e6d02a18e1ab46843cce3b188f02992e577795061bb5f4a86db17ccb75409852fa6d6b6da9052ba332d535379176797e978ed92bf774cd0bb6c21fa4514baf
║  0ecc191512edef4d1fa2a1730bbf97701949b6bbb654777f3e88de3f642509f85b3fbae9ecf067b23d7efa6c6ee1b71d3929b0e4c90f16e4b6dc4d0d6f0bb5c3
║  a7910aebef437099e4981f4fd0848914ab042509ab371379d7cb2ad888d11db9d51687ed67b98bcf8d82d12d6dc4f7f01092611bdf5ae710584e015f47e63398
║  3f7e1777e0460a7b1184546477b7ba1f1e08a55ba5bf2cca7536855ff0c444c7a4a224cc4d6fe8dc96cf8a300e38ca26a4785f3d7093cc11c74fc4aff413b8cd
║  1fcfa3d5dfeab082f0325bbd3b6e20baef6f6dead13512c1cd8442d81695a1e95e3744b1599f428a635838aadccb76604e532f73fb9afd74b1e348042e112422
║  620301cbf40bd6dd8579ef97138d8498b04353ccc1f9e86fcc8655c68096caad08e4ef9c100ab484660798a0f8d659aa3ad8951f29878d5eecc146a85384b363
║  7473c527a8afb9e2c0ef85bd297860f2c56910526ed1fe5fcd67d37a86468c531328cae69951e797bd35e95bfa58d2f782c90719ce2cf7e34ff97717b5ee1165
║  61a820c3b0945c992d99c0b302d5933ecd884183c88d05bc7f14e361319c5af43632ba527407fe67b79f471d4d6148df221ddbe887a8a8586d395c44fa180e73
║  6b6dd6d68a0d511f9342a321cda4f765bf4f9e33b8a7e6d4c2966775c8cb1e5233d076f1933ae8d3011078f8074e8cfb50368cbd97fa45a649115e65df77abfe
║  326eaf014d1b5c3cac26921840348c8be7bccf8cf4c7dbad8ce68f20fe8701fa343bc1d909c26df47cb5b463309708f8a6b4fdf19de6727821a31bfcf6aceff9
║  04c804c1fb3e74e93c72ed75a8f1390bf326d6666dfefa6bc0f37c6693eebe54cc83a3aa9d237c0d23f71479a1bd5983dc5bade21c4f97908b428faa50d93f72
║  d6ed764d1be0a4656e046961ebf1cec74418baccc6c9d1c91d14bdb6f2f5fe44370375313553caf3ac02c319fd8af8ac205eda435648d7c5dd0e5927e237be0c
║  3303ec5bb9f7437150237c4cfbe3e00ae8863fd3bce9e1ba8f789413985ed940a77cb1efeabfc64e637ecaea5a8d0223e3e62046d3807b8ae50714a45e2289d7
║  344dbbc321bb76dfd8be75ce6e83374c740a798d7cf1e46985ee9bcb756413d5ae2fbddf4dc6b440d94649f2efbc5faef50ab423816001e57ac1424e3f131c86
║  e6fa7aa44de3ddae74b1a4ca95a2707d5a496ca34502e317cbd0cea34b6374bb23241d0c0798e61c63513a418877bd54ca437013567203991efd0f38b7965977
║  9329002f64fb34361d3cfc723b823108063fe180d6b7203d9010acf96b6af09fbe61fbe0e008c909dd8f061164f5ed36bedd7976159cb074403da05d70bf0ffd
║  8484022ff40701da85ce1c0a8ddc6338e0ec6a5a475899f188a09a7d7fc629786654e2ef574a3f27dd47ed2ac87e498c0735e94841b723e07468ac7dbc681166
║  302c93c84c451a24c2c3b11eab95d8652a206037840d359605992e094e15c2c03f892b33c021710221f53d02e95b77dfae63b45d39efeb41850ac2c8b93a423a
║  f46081cba42a3edcdf50eebfef8c72664d46f2a5fc9f7c5f096ce867ce256359ef26841b01a66c649213d1b2cd4a52c6e12b46915d0fb6c72f6e3d3d6a7c5576
║  03cf1931e46c359ad52ab2e5ced738af029619d8dc9d7128fece3fbe065f7bc56d1b359c041c7f832c1d96af440b6c9675ae0906a99ed4264250137f7014b23b
║  d6196075a7fe83bf8de1afbd5de0af91ee54577549f1bdb6c4911583e352b7fad563539d43528eb6ac359407ebf7cb894b5b96624dad7adb0772c68559776649
║  2ebe8dc4d073918417f73769524ade614e738409b87f069f3131132c8ae92cfba68d7e094d5ead9fe62c04d5139ecebc19391d733a1ac5865976fad07d44ecc5
║  624cccc19b9a594f0fb4bb1f3257b70ac403fe1c40bf0aa9b5b683692ce7e55f05bbf89b20e1a7c2bedc79f426aedda13fa566b2d3d86332fa0e5357e1a53bbe
║  523dc3a3cc04e04cea2f034edd445dfa24eb1f77d6b9c2be76a211125211ab4a9410ea63ab221a1b71cc6cd4805d0cb294ec356f8377142757885b21b2617a78
║  a4a29c9da54583d603400769adccbdcc6c9884607a6ad3b8b70eb05bfd4a24febc985594f7458c6077c32e9177f8338cb9648472b09f4ad82d1a0ba98c650567
║  ff27925ddf9dc249e344889208d85eb27a15ffc026e79a9b78ec820b5ada620aaa94962e26ea6b933cdf05dbe722e9849b5d7604a20faa19aa979513df07b006
║  3d4442a1293029a534781de727ac57dbfe9eb5c39734025a55fcb96e4d9adaa8d84db6b989123aa2fa42b4ba695f88b090f5d893c0814fd3929d5df16b16c185
║  b460860d51e62e65d6d45dbb40b79665804fcf688db13e28b49d9bde9c31db92ba587be1111475e679f1113d8238583d59d6f6984249ef07e56ab522e14b437c
║  d8335f1fe15ba6c532b1f2b7c22248a17606e7006b03a711cac5d67571364194652a92902cd67e05a1579cbbee2eabf4097e7d15019a789ba82b16aff095a78c
║  7c821d9bbd7fe56c97c772c3fa65ba58c1b7afd6f46dffcd52e0fe98eba2f4afba2e895fc364bfb7f3e3a404a839882a833d225b5fcea516dfe37aed0f926b99
║  33155fda2ff1b66ef5499f35fa73aa3fad406c05923e66d75c4017b2f22614d0710d934ee4dbd2a269e686be56cad1dbc8ed6be334aaebb0f149059fbeb3e354
║  9f392467d61fa3a8301c90084c824efae76d83f4f84a0176b39abe58f0a4d70fd9b967067cbcb79526d6ada434cbfce24bbedbcc09e658c8f0318d34d7898d89
║  e6af3ecd327ece2505806ded7066289d43c5a7046f80182168943d67b3da6560d55c2faf38e5736381f988acb25be0cbf4362b49eed9fbe52e315ff1b0241025
║  a77827f586be5a45c565bf44ea7010bf1d293cf1515daa10d117d161b5b9c42d65a3a06f826fe7bc14695f2c56b2f490a36cd8e53e43f35a263e0e082fec4a42
║  0818816ab133a54b03a465b14f437519340a505caf981f4087fff14b55601cabb8de790bd98d42568ce8b3b937faf95c40296ac04f329cb9cb35bd9dc09d242f
║  0b2a3b6a9ea5b3b8c6c7030a56607186999aaae1ed048e90a3c3ea3a455a5e6ab3cbcdddfcfe04667e8bcf02396ed1d4d5fe2aafbae3ed2c81adc3d6ddf10000
║  00000000000000000000000a151b262b32373e
╚═══ 1 ═══╝
*)
