(*
UAGL ─ MldsaKeygenW_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The functions called by crypto_sign_keypair, stated on the values of
   MldsaKeygenSpec: the entries of the matrix, of s1 and s2, and the steps from
   s1 to t1 and t0. V, W: polynomial j of a vector; D: 2^32 times it.          *)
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

lemma red_m (A : wpoly) : liftm_wpoly (Array256.map red_coef A) = liftm_wpoly A
  /\ cbnd (Array256.map red_coef A) 6283009.
proof. by have [h1 h2] := red_lift A; rewrite /liftm_wpoly h1. qed.

lemma red_vm m m' p k D B : vm m p k D B =>
  (forall j, 0 <= j < k => vec_at m' p j = Array256.map red_coef (vec_at m p j)) => vm m' p k D 6283009.
proof.
rewrite /vm => h h1 j hj; have [h2 h3] := h j hj; rewrite h1 //.
by have [-> h4] := red_m (vec_at m p j).
qed.

lemma cadd_reps (A : wpoly) p B : reps A p (-B) B => B < q => reps (Array256.map cadd_coef A) p 0 8380416.
proof.
move=> /reps_cbnd [h1 h2] hB; rewrite cadd_lift.
+ by move=> i hi; have := h2 i hi; smt().
+ by move=> i hi; have := h2 i hi; smt().
rewrite h1 /reps lifts_unlift; split => // i hi.
rewrite /unlift_poly mapiE //= W32.to_sintK_small //=; smt(rg_asint).
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

op vA_87 (x : W8.t list) (j : int) : poly = MLDSA87.KLMatrix."_.[_]" (mA_87 x) j.
op vS1_87 (x : W8.t list) (j : int) : poly = MLDSA87.LArray."_.[_]" (mS1_87 x) j.
op vS2_87 (x : W8.t list) (j : int) : poly = MLDSA87.KArray."_.[_]" (mS2_87 x) j.
op vH_87 (x : W8.t list) (j : int) : poly = ntt (vS1_87 x j).
op vD_87 (x : W8.t list) (r : int) : poly = dotk 7 (fun i => basemul (vA_87 x (r * 7 + i)) (vH_87 x i)).
op vT_87 (x : W8.t list) (j : int) : poly = MLDSA87.KArray."_.[_]" (mT_87 x) j.
op vT1_87 (x : W8.t list) (j : int) : poly = MLDSA87.KArray."_.[_]" (mT1_87 x) j.
op vT0_87 (x : W8.t list) (j : int) : poly = MLDSA87.KArray."_.[_]" (mT0_87 x) j.

lemma vT_eq_87 x j : 0 <= j < 8 => invntt (vD_87 x j) &+ vS2_87 x j = vT_87 x j.
proof.
move=> hj; rewrite /vT_87 /mT_87 MLDSA87.PolyKVec.polykvec_add_iE // /MLDSA87.PolyKVec.invnttv MLDSA87.KArray.mapiE //.
rewrite /MLDSA87.ntt_mulmxv MLDSA87.KArray.initiE //= /vS2_87; congr; congr.
rewrite /vD_87 /dotk /MLDSA87.ntt_dotp; apply eq_in_foldr => // i /mem_iota hi.
apply fun_ext => a /=; congr.
have hi' : 0 <= i < 7 by move: hi => /=.
by rewrite /MLDSA87.PolyMat.row MLDSA87.LArray.initiE 1:hi' /= /MLDSA87.PolyLVec.nttv MLDSA87.LArray.mapiE 1:hi'.
qed.

lemma vT1_eq_87 x j : 0 <= j < 8 => (poly_Power2Round (vT_87 x j)).`1 = vT1_87 x j.
proof. by move=> hj; rewrite /vT1_87 /mT1_87 /MLDSA87.PolyKVec.Power2Round /= MLDSA87.KArray.mapiE. qed.

lemma vT0_eq_87 x j : 0 <= j < 8 => (poly_Power2Round (vT_87 x j)).`2 = vT0_87 x j.
proof. by move=> hj; rewrite /vT0_87 /mT0_87 /MLDSA87.PolyKVec.Power2Round /= MLDSA87.KArray.mapiE. qed.

(* the seeds in memory                                                        *)
lemma ent_87 m d x r c : bytes m d 32 = MLDSA87.Bytes32.to_list (mrho_87 x) => 0 <= r < 8 => 0 <= c < 7 =>
  MLDSA87.rejNTTPoly (rho34_87 m d (256 * r + c)) = vA_87 x (r * 7 + c).
proof.
move=> h hr hc; rewrite -expandA_87 // /vA_87 /mA_87; congr; congr.
by rewrite (_ : mbytes m d 32 = MLDSA87.Bytes32.to_list (mrho_87 x)) 1:-h // MLDSA87.Bytes32.to_listK.
qed.

lemma en1_87 m d x r : bytes m d 64 = MLDSA87.Bytes64.to_list (mrhop_87 x) => 0 <= r < 7 =>
  MLDSA87.rejBoundedPoly (rho66_87 m d r) = vS1_87 x r.
proof.
move=> h hr; rewrite -expandS1_87 // /vS1_87 /mS1_87; congr; congr; congr.
by rewrite (_ : mbytes m d 64 = MLDSA87.Bytes64.to_list (mrhop_87 x)) 1:-h // MLDSA87.Bytes64.to_listK.
qed.

lemma en2_87 m d x r : bytes m d 64 = MLDSA87.Bytes64.to_list (mrhop_87 x) => 0 <= r < 8 =>
  MLDSA87.rejBoundedPoly (rho66_87 m d (7 + r)) = vS2_87 x r.
proof.
move=> h hr; rewrite -expandS2_87 // /vS2_87 /mS2_87; congr; congr; congr.
by rewrite (_ : mbytes m d 64 = MLDSA87.Bytes64.to_list (mrhop_87 x)) 1:-h // MLDSA87.Bytes64.to_listK.
qed.

phoare uni_w_87 (a d r c : int) (x : W8.t list) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (256 * r + c) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 32 <= 18446744073709551616 /\
      1360 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1360) 1360 /\ disjN d 32 (to_uint _sp - 1360) 1360 /\
      0 <= r < 8 /\ 0 <= c < 7 /\ bytes _m d 32 = MLDSA87.Bytes32.to_list (mrho_87 x)
      ==>
      reps (coefs_at Glob.mem a) (vA_87 x (r * 7 + c)) 0 8380416 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_87 a0 d0 _sp (256 * r + c) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hr0 hr1 hc0 hc1 hb /=.
rewrite h1 h2 h3 h4 h5 -(ent_87 _m _ x r c hb) //=; smt().
qed.

phoare eta_w_87 (a d n : int) (P : poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform_eta :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int n /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 64 <= 18446744073709551616 /\
      624 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 624) 624 /\ disjN d 64 (to_uint _sp - 624) 624 /\
      0 <= n < 65536 /\ MLDSA87.rejBoundedPoly (rho66_87 _m d n) = P
      ==>
      reps (coefs_at Glob.mem a) P (-2) 2 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 624) 624 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_eta_87 a0 d0 _sp n _m).
by skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hn0 hn1 <- /=.
qed.

phoare copy_87 (_c _a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_copy :
    v_c = _c /\ v_a = _a /\ okp _c /\ okp _a /\ sepN (to_uint _c) (to_uint _a) 1024 /\
    Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c) = coefs_at _m (to_uint _a) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_copy_ll (poly_copy_h _c _a _m). qed.

phoare copy_w_87 (c a : int) (P : poly) (lo hi : int) (_m : global_mem_t) :
  [ UMldsa87.f_poly_copy :
      to_uint v_c = c /\ to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\
      c + 1024 <= 18446744073709551616 /\ a + 1024 <= 18446744073709551616 /\ disjN c 1024 a 1024 /\
      reps (coefs_at _m a) P lo hi
      ==> reps (coefs_at Glob.mem c) P lo hi /\ frameN _m Glob.mem c 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a; elim* => c0 a0; call (copy_87 c0 a0 _m).
skip => &hr [#] -> -> <- <- -> -> h1 h2 h3 h4 /=; rewrite /okp h1 h2 /sepN h3 /=.
by move=> mem safe [#] -> hf ->; split; [apply h4 | apply hf].
qed.

phoare ntt_w_87 (a : int) (V : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 7168 <= 18446744073709551616 /\
      0 <= B <= 1024 /\ vr _m a 7 V (-B) B
      ==> vr Glob.mem a 7 (fun j => ntt (V j)) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 7168 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_ntt_87 a0 _m B).
skip => &hr [#] -> <- -> -> h1 hB0 hB1 h /=; split.
+ rewrite /okv h1 /bndk /=; do ! (split; first by smt()).
  by move=> j hj; have /reps_cbnd [] := vrP _ _ _ _ _ _ _ h hj.
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have /reps_cbnd [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare acc_w_87 (c u v r : int) (x : W8.t list) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (r * 7) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (r * 7) + 7168 <= 18446744073709551616 /\ v + 7168 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (r * 7)) 7168 /\ disjN c 1024 v 7168 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (r * 7)) 7168 /\ disjN (to_uint _sp - 1072) 1072 v 7168 /\
      0 <= r < 8 /\ vr _m u 56 (vA_87 x) 0 8380416 /\ vr _m v 7 (vH_87 x) (-(2 + qB)) (2 + qB)
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = vD_87 x r /\ cbnd (coefs_at Glob.mem c) (7 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_u, v_v; elim* => c0 u0 v0; call (polyvecl_acc_87 c0 u0 v0 _sp _m 8380416 (2 + qB)).
skip => &hr [#] -> -> -> <- hu <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hr0 hr1 hA hH /=.
have hv: forall i, vec_at _m (u + 1024 * (r * 7)) i = vec_at _m u (r * 7 + i).
+ by move=> i; rewrite /vec_at; congr; ring.
rewrite /okp /okv h1 h3 h4 hu /= d1 d2 d3 d4 d5 h2 /=; split.
+ rewrite /bndk; do 2! (split; first by rewrite /qB).
  split => i hi; last by have /reps_cbnd [] := vrP _ _ _ _ _ _ i hH hi.
  move=> t ht; rewrite hv; have [_ h] := vrP _ _ _ _ _ _ (r * 7 + i) hA _; first by smt().
  by have := h t ht; smt().
move=> _ mem safe s [#] h5 h6 hf -> ->; rewrite h5 h6 /=; split; last by apply hf.
rewrite /vD_87 /dotk; apply eq_in_foldr => // i /mem_iota hi; apply fun_ext => a /=; congr.
have hi' : 0 <= i < 7 by move: hi => /=.
rewrite /pwk hv; have [-> _] := vrP _ _ _ _ _ _ (r * 7 + i) hA _; first by smt().
by have [-> _] := vrP _ _ _ _ _ _ i hH hi'.
qed.

hoare acc_h_87 (c u v r : int) (x : W8.t list) (_sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (r * 7) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (r * 7) + 7168 <= 18446744073709551616 /\ v + 7168 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (r * 7)) 7168 /\ disjN c 1024 v 7168 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (r * 7)) 7168 /\ disjN (to_uint _sp - 1072) 1072 v 7168 /\
      0 <= r < 8 /\ vr _m u 56 (vA_87 x) 0 8380416 /\ vr _m v 7 (vH_87 x) (-(2 + qB)) (2 + qB)
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = vD_87 x r /\ cbnd (coefs_at Glob.mem c) (7 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof. by conseq (acc_w_87 c u v r x _sp _m). qed.

lemma acc_ll_87 : islossless UMldsa87.f_polyvecl_pointwise_acc_montgomery.
proof.
conseq vacc_87 vacc_ll => // &1 _.
by exists Glob.mem{1} UGhost.safe{1} UStack.v_sp{1} (v_c{1}, v_u{1}, v_v{1}, W64.of_int 7).
qed.

phoare red_w_87 (a r B : int) (D : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_reduce :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\ r <= 8 /\ vm _m a r D B
      ==> vm Glob.mem a r D 6283009 /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_reduce_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 h2 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
by apply (red_vm _m mem (to_uint v_a{hr}) r D B h) => j hj; apply h3 => /#.
qed.

phoare inv_w_87 (a : int) (D : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_invntt_tomont :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\ vm _m a 8 D 6283009
      ==> vr Glob.mem a 8 (fun j => invntt (D j)) (-4211197) 4211197 /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_invntt_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; split.
+ rewrite /okv h1 /bndk /= => j hj i hi; have [_ h2] := vmP _ _ _ _ _ _ h hj; have := h2 i hi; smt().
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have [-> _] := vmP _ _ _ _ _ _ h hj.
qed.

phoare add_w_87 (a b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_add :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 8192 <= 18446744073709551616 /\ b + 8192 <= 18446744073709551616 /\ disjN a 8192 b 8192 /\ B + C < 2147483648 /\
      vr _m a 8 V (-B) B /\ vr _m b 8 W (-C) C
      ==> vr Glob.mem a 8 (fun j => V j &+ W j) (-(B + C)) (B + C) /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_add_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h5 // /wadd.
have /reps_cbnd [e1 b1] := vrP _ _ _ _ _ _ _ hV hj; have /reps_cbnd [e2 b2] := vrP _ _ _ _ _ _ _ hW hj.
by have [-> h6] := add_lift _ _ B C b1 b2 h4; rewrite e1 e2.
qed.

phoare cadd_w_87 (a B : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_caddq :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\ B < q /\
      vr _m a 8 V (-B) B
      ==> vr Glob.mem a 8 V 0 8380416 /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_caddq_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 h2 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
by apply vrI => j hj; rewrite h3 //; apply (cadd_reps _ _ B) => //; apply (vrP _ _ _ _ _ _ _ h hj).
qed.

phoare p2r_w_87 (a1 a0 a : int) (P : poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_power2round :
      to_uint v_a1 = a1 /\ to_uint v_a0 = a0 /\ to_uint v_a = a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      a1 + 1024 <= 18446744073709551616 /\ a0 + 1024 <= 18446744073709551616 /\ a + 1024 <= 18446744073709551616 /\
      64 <= to_uint _sp /\ disjN a1 1024 a0 1024 /\ disjN a1 1024 a 1024 /\ disjN a0 1024 a 1024 /\
      disjN (to_uint _sp - 64) 64 a1 1024 /\ disjN (to_uint _sp - 64) 64 a0 1024 /\ disjN (to_uint _sp - 64) 64 a 1024 /\
      reps (coefs_at _m a) P 0 8380416
      ==> reps (coefs_at Glob.mem a1) (poly_Power2Round P).`1 0 1023 /\
          reps (coefs_at Glob.mem a0) (poly_Power2Round P).`2 (-4095) 4096 /\
          frL _m Glob.mem [(a1, 1024); (a0, 1024); (to_uint _sp - 64, 64)] /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a1, v_a0, v_a; elim* => c1 c0 c; call (poly_power2round_87 c1 c0 c _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 [e hb] /=; split.
+ rewrite /pre2 /okp /out2 /inp2 h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 /= => i hi.
  by have := hb i hi; smt().
move=> _ mem safe s [#]; rewrite e => h5 h6 hf -> ->; split; first by apply h5.
split; first by apply h6.
by move=> y; rewrite /outs /= => hy; apply hf; rewrite /rg2 /outN /#.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

op vA_65 (x : W8.t list) (j : int) : poly = MLDSA65.KLMatrix."_.[_]" (mA_65 x) j.
op vS1_65 (x : W8.t list) (j : int) : poly = MLDSA65.LArray."_.[_]" (mS1_65 x) j.
op vS2_65 (x : W8.t list) (j : int) : poly = MLDSA65.KArray."_.[_]" (mS2_65 x) j.
op vH_65 (x : W8.t list) (j : int) : poly = ntt (vS1_65 x j).
op vD_65 (x : W8.t list) (r : int) : poly = dotk 5 (fun i => basemul (vA_65 x (r * 5 + i)) (vH_65 x i)).
op vT_65 (x : W8.t list) (j : int) : poly = MLDSA65.KArray."_.[_]" (mT_65 x) j.
op vT1_65 (x : W8.t list) (j : int) : poly = MLDSA65.KArray."_.[_]" (mT1_65 x) j.
op vT0_65 (x : W8.t list) (j : int) : poly = MLDSA65.KArray."_.[_]" (mT0_65 x) j.

lemma vT_eq_65 x j : 0 <= j < 6 => invntt (vD_65 x j) &+ vS2_65 x j = vT_65 x j.
proof.
move=> hj; rewrite /vT_65 /mT_65 MLDSA65.PolyKVec.polykvec_add_iE // /MLDSA65.PolyKVec.invnttv MLDSA65.KArray.mapiE //.
rewrite /MLDSA65.ntt_mulmxv MLDSA65.KArray.initiE //= /vS2_65; congr; congr.
rewrite /vD_65 /dotk /MLDSA65.ntt_dotp; apply eq_in_foldr => // i /mem_iota hi.
apply fun_ext => a /=; congr.
have hi' : 0 <= i < 5 by move: hi => /=.
by rewrite /MLDSA65.PolyMat.row MLDSA65.LArray.initiE 1:hi' /= /MLDSA65.PolyLVec.nttv MLDSA65.LArray.mapiE 1:hi'.
qed.

lemma vT1_eq_65 x j : 0 <= j < 6 => (poly_Power2Round (vT_65 x j)).`1 = vT1_65 x j.
proof. by move=> hj; rewrite /vT1_65 /mT1_65 /MLDSA65.PolyKVec.Power2Round /= MLDSA65.KArray.mapiE. qed.

lemma vT0_eq_65 x j : 0 <= j < 6 => (poly_Power2Round (vT_65 x j)).`2 = vT0_65 x j.
proof. by move=> hj; rewrite /vT0_65 /mT0_65 /MLDSA65.PolyKVec.Power2Round /= MLDSA65.KArray.mapiE. qed.

(* the seeds in memory                                                        *)
lemma ent_65 m d x r c : bytes m d 32 = MLDSA65.Bytes32.to_list (mrho_65 x) => 0 <= r < 6 => 0 <= c < 5 =>
  MLDSA65.rejNTTPoly (rho34_65 m d (256 * r + c)) = vA_65 x (r * 5 + c).
proof.
move=> h hr hc; rewrite -expandA_65 // /vA_65 /mA_65; congr; congr.
by rewrite (_ : mbytes m d 32 = MLDSA65.Bytes32.to_list (mrho_65 x)) 1:-h // MLDSA65.Bytes32.to_listK.
qed.

lemma en1_65 m d x r : bytes m d 64 = MLDSA65.Bytes64.to_list (mrhop_65 x) => 0 <= r < 5 =>
  MLDSA65.rejBoundedPoly (rho66_65 m d r) = vS1_65 x r.
proof.
move=> h hr; rewrite -expandS1_65 // /vS1_65 /mS1_65; congr; congr; congr.
by rewrite (_ : mbytes m d 64 = MLDSA65.Bytes64.to_list (mrhop_65 x)) 1:-h // MLDSA65.Bytes64.to_listK.
qed.

lemma en2_65 m d x r : bytes m d 64 = MLDSA65.Bytes64.to_list (mrhop_65 x) => 0 <= r < 6 =>
  MLDSA65.rejBoundedPoly (rho66_65 m d (5 + r)) = vS2_65 x r.
proof.
move=> h hr; rewrite -expandS2_65 // /vS2_65 /mS2_65; congr; congr; congr.
by rewrite (_ : mbytes m d 64 = MLDSA65.Bytes64.to_list (mrhop_65 x)) 1:-h // MLDSA65.Bytes64.to_listK.
qed.

phoare uni_w_65 (a d r c : int) (x : W8.t list) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (256 * r + c) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 32 <= 18446744073709551616 /\
      1360 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1360) 1360 /\ disjN d 32 (to_uint _sp - 1360) 1360 /\
      0 <= r < 6 /\ 0 <= c < 5 /\ bytes _m d 32 = MLDSA65.Bytes32.to_list (mrho_65 x)
      ==>
      reps (coefs_at Glob.mem a) (vA_65 x (r * 5 + c)) 0 8380416 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_65 a0 d0 _sp (256 * r + c) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hr0 hr1 hc0 hc1 hb /=.
rewrite h1 h2 h3 h4 h5 -(ent_65 _m _ x r c hb) //=; smt().
qed.

phoare eta_w_65 (a d n : int) (P : poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform_eta :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int n /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 64 <= 18446744073709551616 /\
      624 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 624) 624 /\ disjN d 64 (to_uint _sp - 624) 624 /\
      0 <= n < 65536 /\ MLDSA65.rejBoundedPoly (rho66_65 _m d n) = P
      ==>
      reps (coefs_at Glob.mem a) P (-4) 4 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 624) 624 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_eta_65 a0 d0 _sp n _m).
by skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hn0 hn1 <- /=.
qed.

phoare copy_65 (_c _a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_copy :
    v_c = _c /\ v_a = _a /\ okp _c /\ okp _a /\ sepN (to_uint _c) (to_uint _a) 1024 /\
    Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _c) = coefs_at _m (to_uint _a) /\
        frame32 _m Glob.mem (to_uint _c) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_copy_65 (copy_87 _c _a _m) => /#. qed.

phoare copy_w_65 (c a : int) (P : poly) (lo hi : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_copy :
      to_uint v_c = c /\ to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\
      c + 1024 <= 18446744073709551616 /\ a + 1024 <= 18446744073709551616 /\ disjN c 1024 a 1024 /\
      reps (coefs_at _m a) P lo hi
      ==> reps (coefs_at Glob.mem c) P lo hi /\ frameN _m Glob.mem c 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a; elim* => c0 a0; call (copy_65 c0 a0 _m).
skip => &hr [#] -> -> <- <- -> -> h1 h2 h3 h4 /=; rewrite /okp h1 h2 /sepN h3 /=.
by move=> mem safe [#] -> hf ->; split; [apply h4 | apply hf].
qed.

phoare ntt_w_65 (a : int) (V : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 5120 <= 18446744073709551616 /\
      0 <= B <= 1024 /\ vr _m a 5 V (-B) B
      ==> vr Glob.mem a 5 (fun j => ntt (V j)) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 5120 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_ntt_65 a0 _m B).
skip => &hr [#] -> <- -> -> h1 hB0 hB1 h /=; split.
+ rewrite /okv h1 /bndk /=; do ! (split; first by smt()).
  by move=> j hj; have /reps_cbnd [] := vrP _ _ _ _ _ _ _ h hj.
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have /reps_cbnd [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare acc_w_65 (c u v r : int) (x : W8.t list) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (r * 5) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (r * 5) + 5120 <= 18446744073709551616 /\ v + 5120 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (r * 5)) 5120 /\ disjN c 1024 v 5120 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (r * 5)) 5120 /\ disjN (to_uint _sp - 1072) 1072 v 5120 /\
      0 <= r < 6 /\ vr _m u 30 (vA_65 x) 0 8380416 /\ vr _m v 5 (vH_65 x) (-(4 + qB)) (4 + qB)
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = vD_65 x r /\ cbnd (coefs_at Glob.mem c) (5 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_u, v_v; elim* => c0 u0 v0; call (polyvecl_acc_65 c0 u0 v0 _sp _m 8380416 (4 + qB)).
skip => &hr [#] -> -> -> <- hu <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hr0 hr1 hA hH /=.
have hv: forall i, vec_at _m (u + 1024 * (r * 5)) i = vec_at _m u (r * 5 + i).
+ by move=> i; rewrite /vec_at; congr; ring.
rewrite /okp /okv h1 h3 h4 hu /= d1 d2 d3 d4 d5 h2 /=; split.
+ rewrite /bndk; do 2! (split; first by rewrite /qB).
  split => i hi; last by have /reps_cbnd [] := vrP _ _ _ _ _ _ i hH hi.
  move=> t ht; rewrite hv; have [_ h] := vrP _ _ _ _ _ _ (r * 5 + i) hA _; first by smt().
  by have := h t ht; smt().
move=> _ mem safe s [#] h5 h6 hf -> ->; rewrite h5 h6 /=; split; last by apply hf.
rewrite /vD_65 /dotk; apply eq_in_foldr => // i /mem_iota hi; apply fun_ext => a /=; congr.
have hi' : 0 <= i < 5 by move: hi => /=.
rewrite /pwk hv; have [-> _] := vrP _ _ _ _ _ _ (r * 5 + i) hA _; first by smt().
by have [-> _] := vrP _ _ _ _ _ _ i hH hi'.
qed.

hoare acc_h_65 (c u v r : int) (x : W8.t list) (_sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (r * 5) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (r * 5) + 5120 <= 18446744073709551616 /\ v + 5120 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (r * 5)) 5120 /\ disjN c 1024 v 5120 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (r * 5)) 5120 /\ disjN (to_uint _sp - 1072) 1072 v 5120 /\
      0 <= r < 6 /\ vr _m u 30 (vA_65 x) 0 8380416 /\ vr _m v 5 (vH_65 x) (-(4 + qB)) (4 + qB)
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = vD_65 x r /\ cbnd (coefs_at Glob.mem c) (5 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof. by conseq (acc_w_65 c u v r x _sp _m). qed.

lemma acc_ll_65 : islossless UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery.
proof.
conseq vacc_65 vacc_ll => // &1 _.
by exists Glob.mem{1} UGhost.safe{1} UStack.v_sp{1} (v_c{1}, v_u{1}, v_v{1}, W64.of_int 5).
qed.

phoare red_w_65 (a r B : int) (D : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_reduce :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\ r <= 6 /\ vm _m a r D B
      ==> vm Glob.mem a r D 6283009 /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_reduce_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 h2 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
by apply (red_vm _m mem (to_uint v_a{hr}) r D B h) => j hj; apply h3 => /#.
qed.

phoare inv_w_65 (a : int) (D : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_invntt_tomont :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\ vm _m a 6 D 6283009
      ==> vr Glob.mem a 6 (fun j => invntt (D j)) (-4211197) 4211197 /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_invntt_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; split.
+ rewrite /okv h1 /bndk /= => j hj i hi; have [_ h2] := vmP _ _ _ _ _ _ h hj; have := h2 i hi; smt().
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have [-> _] := vmP _ _ _ _ _ _ h hj.
qed.

phoare add_w_65 (a b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_add :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 6144 <= 18446744073709551616 /\ b + 6144 <= 18446744073709551616 /\ disjN a 6144 b 6144 /\ B + C < 2147483648 /\
      vr _m a 6 V (-B) B /\ vr _m b 6 W (-C) C
      ==> vr Glob.mem a 6 (fun j => V j &+ W j) (-(B + C)) (B + C) /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_add_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h5 // /wadd.
have /reps_cbnd [e1 b1] := vrP _ _ _ _ _ _ _ hV hj; have /reps_cbnd [e2 b2] := vrP _ _ _ _ _ _ _ hW hj.
by have [-> h6] := add_lift _ _ B C b1 b2 h4; rewrite e1 e2.
qed.

phoare cadd_w_65 (a B : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_caddq :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\ B < q /\
      vr _m a 6 V (-B) B
      ==> vr Glob.mem a 6 V 0 8380416 /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_caddq_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 h2 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
by apply vrI => j hj; rewrite h3 //; apply (cadd_reps _ _ B) => //; apply (vrP _ _ _ _ _ _ _ h hj).
qed.

phoare p2r_w_65 (a1 a0 a : int) (P : poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_power2round :
      to_uint v_a1 = a1 /\ to_uint v_a0 = a0 /\ to_uint v_a = a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      a1 + 1024 <= 18446744073709551616 /\ a0 + 1024 <= 18446744073709551616 /\ a + 1024 <= 18446744073709551616 /\
      64 <= to_uint _sp /\ disjN a1 1024 a0 1024 /\ disjN a1 1024 a 1024 /\ disjN a0 1024 a 1024 /\
      disjN (to_uint _sp - 64) 64 a1 1024 /\ disjN (to_uint _sp - 64) 64 a0 1024 /\ disjN (to_uint _sp - 64) 64 a 1024 /\
      reps (coefs_at _m a) P 0 8380416
      ==> reps (coefs_at Glob.mem a1) (poly_Power2Round P).`1 0 1023 /\
          reps (coefs_at Glob.mem a0) (poly_Power2Round P).`2 (-4095) 4096 /\
          frL _m Glob.mem [(a1, 1024); (a0, 1024); (to_uint _sp - 64, 64)] /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a1, v_a0, v_a; elim* => c1 c0 c; call (poly_power2round_65_ph c1 c0 c _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 [e hb] /=; split.
+ rewrite /pre2 /okp /out2 /inp2 h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 /= => i hi.
  by have := hb i hi; smt().
move=> _ mem safe s [#]; rewrite e => h5 h6 hf -> ->; split; first by apply h5.
split; first by apply h6.
by move=> y; rewrite /outs /= => hy; apply hf; rewrite /rg2 /outN /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeygenW_UAGL_Proof.ec ◇
║  kapsam ─ 30193 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4e984ec1b378050647de666c2cdfb2ad2cf652a8b256374fd567ad805ee2842bdd81ba72e347971c9f3e5500e2ae94148bcf263190bf5b1e24871237c269cb08
║
║  11ee3df3158fb876fc0eef84fc005638f489cd80f5d030f941dd23341f05326515abe93f2b6d802cf228f56b6b90531823fdfaccd96854588a9e05030502ea8a
║  26dd50bc41dab147e6eb298fa0abf7ea5fb1bba11e2aa149fb967563dd1582c579e93c28fdbaffc41c45c940dd923835f4fbbfbb67ec2ce6f506de1671f8837d
║  89fc7a3366ab96c5f51e1857be530fc2e9648f210e2f29646dd35ba3fa33170c19a48ad8682dbf84c2683d52c6d4ef832d30b5fa59adf5462642122e4c5d7e9e
║  1aa19bff72cce19e4a37e3d13fb147d4037aef592becd67278f54ed3caa8e5cee323f4eeccf1cc6f3de6194395ea5facc4641672c9e0f377d4aaacf42bd2aea9
║  77a1cb284d6a121506497e82af89c06fd095fe86852f9c0458af8126f1939d34560f50d9e9ed04bb825e0cb6e83aaf9c4d4f8c1b76d886743a21db3ed424bca1
║  b7b32fad556555583e065cb3f06f49a295c39a2421d2f61b7b92b0170755559a0a7dcbb6c67924a79225c4e51a05a11fb344c6a597bd2ae4d591f08844638e53
║  c2322364c8ee25c351b4599d5dee0b82a0516d89d504aca6d51ae4c624eee2eafc54f2f798a3c8c25c2b3f32b6b4235b55df4eb545c828ab02fb8f69f575e278
║  27aa7bc462deb8763c4b2e117a3347b48c241685feba8d62d93666d6cd578125672ff6a267c6188f9f452bc373926064c1e246dbd6b667ddfb06ef0acc09dc9d
║  f17dd5573e0475576233614a43f72bebbe365c3012fffaf6920ea9d8269350eb7dc425189c416f554c204ebdbc6df16a146d484b738bc41dcbb3c5522c891ed9
║  e0bcba81d0346a1cdb201d9fc4eb18e7acdea81e7281d1ad642870d860d14300707ba7bbbb61d578363f75da4e4f9e8750a7d7ae436f1e7ae5495662c20883eb
║  07a978afe4226bb0e2466704efecc4e02a122a99d80b6e972cc7004605ba727b14e9a3c6f627511b00b300f146a18c7307d8143fb01d6c34838eb341e9f19a6d
║  08d7f982cfcb9a112cc4ba0a952559eb6fe8ba572702c5452f606898ec3d83ba6f64648bd75be23ad66ee16d060929a5a695c6369ca953fdac909e41cd772bbd
║  78222242cce7d44e6dbda8f3dcc2bc75bd96d3ab036a5664d3d7fa6f788d26939566128fcad39fa049bcace420cd022c0de7c434b76a3397bbd1419a901af60f
║  1079a46bcdd01194396df53acddf3260bff4693adbf00b0cfdaeea2a3c940ca4c775804b1acf39a92f3f7d8725bef97246ec7021f2e400932d4e593ed4de52ed
║  54ae79aa21f7a1cd29a8a3a41934b8a9a4c2c1b054e7e7153bfca1695dd6f81688d1db32d5458fee2044489767362e555777c321c88a8b5796da444cbdd09d87
║  4a1841cdc98f9292be5ddfb51b94502571a66f5b307dc70d357ccbddfd7cfa36ea44742913c77f23c53a5feaed263ede4e28e994ce743b1cbd5cf32540c1e09c
║  70d596f82ec1a0d91f0cbe45d78d0b35b0e131db35737bc4a6b493b602389cccd113abc876ada35c10f204aa8719886883470fb130174aa918cdfab4083beb7c
║  d57fd3b4d7e1cd3593e37c0ec41db508ca1776d0b7b55c11baa275d8fae88ce297273d8a87fe40b3eb07c214fcaeef00be4ffb25c0adae7988bb67ab2c38b945
║  58500709c91075298885d39b8d003f8ed1b6bd9da716dae10eeecd433bcaef4472592bd9c8b6c5646f1a54a3b2ac456a595bde93d06e85f9a2e7f2b4c1565c30
║  7f6e85f7fc14b42376841c82c6a4b62b2d1cbed345a3a3f681b6228793088314b658b123e7b5f2642c4073432da1b3217bbe272d5ea86d71498feab1ef1d1e49
║  50d32dbf3d8a192f10ca7b43132da7f81b826fbc1f766dd2d954b6ccb9043c3fdc92356ffa51cda8c44c5be26cfa7ce1f7c8311fe6b1268e8fc6961232fcd797
║  b5bb019528d7b955d45d67a4b3bb3530293168b41287f09ff61ae993dd3603cbb79303874b8c714f7686dd916b9d9257af143da8a223c09f90aca4ed30e411c3
║  6d221faa2573c94f49418f3e5e29d1728b267c9c405b902ed43413f257f2664885896bdb2cbd56eb3170f14871f73aa933c45b464894218b9a2c44fee0f45af2
║  3a6ce33de7bcfeb92a10c535adf0944a3dc779c87d47a17599160d0b0acbe98772b6da4b4062e4f05ab5c81e0725876ba979c688c89d3ad2987619deed86502a
║  a6bbda31c600ddc2108ecb366cd67eee532e40ae5defaf6dbfca924a684045ac73ec144aa5155f5789e3025633f00123f5d4c5f622f2aace2008d43c9d3f489c
║  a97cf39f9035e76076fce228cbe932e816de868f898cfdbc186c87556198a6b4e0d5f99cd99d7a1c7528fbfa158e45b4e1fe1ffd7b990f3bb649e871b60b3dd0
║  32a87481ebe43f3ac67fb504ed63ab0a8d18e2f1a1b90595a3bcf553288913f87caa27bb9eaa1674126af62b66db39bd48717d4f89f742f7f2ce0a3714dff483
║  be59a39f570d735f9ae03802c7ec5efa508a239be7d926705f08483691357146ecbd25dc6160a1f9c447b6f348634673c738986ed0d3cb049747df3fccde31ec
║  7cbc504957c7a2e07d66b5470bd6d62f8e363e68fb482d7bf031ddebc9f3e290f9057df9caed49fc3974a84fceddfc27c7099dcf6cdb556c49a7f094d451d540
║  0d78e260ebd044c15c5bb62a3fcf56ebd1a979f642d76866ba07adf5af6a3626c31957fd5a6ff41f6979acb9bf5199b51426c60ab1673fb07fd38f0da89ced42
║  6941898cb350d03b3cd5d171dcd654e216772ee5be9b45263b2d6b110a50d56134e4f4ff3ceebf10e812779776840bf047f6a9ae2e5c088f89c6711337cac155
║  b574d133c5c2a798eaead27244e10824009503bbbcdedb8f026c86b9b32b7af1772b5faeb81d4f446db16714b83a0f72407484f0fc88a449ce982101ec6d9989
║  3700c334edb07a4d91a3d30f8ad6a932ecb6238a7d88e1a089e3a91ba431c60a1199587a882987ee2ea2b34f412bfc1e46d918cf4b421bf922f9b1ece3f0299b
║  c408825b91e5c8e18da5aa72dad78b35197992bb4247c588ee7ec6bc9d4340479df593c2ce290769a728ca733ea1218da12c01ff84da4189bc3f1e47a2a32748
║  6ae799a425566141f5ec56c1e3d9d6564b406f219f80d460591c95ea08c002c850e82b68481ab634803147b8e5e8e2ce6e6940bdea38912fc997e1024061d7a2
║  35b627213b3ab42e5e28df8b582952f8758a8f5ab3708ae7c9d002ae1fd626563e619e6823f8004b477500c49c3b54d1d203cd95323a57cd8c562d833163ccc6
║  e925d55c6a5c9b789c812280f17b0d40c8186485040b0fbc05e282285d432c576106d5623195a5321077cecac65b346beb421b8628b66df519f8ce55c1660151
║  f193e9dd55613bd75b590840e1762253013e95436d919a7dc2f97eff27ff2c8d10d392e6bf63a21529730b18f14435fa214b70aec296b697e1e108f6583412ec
║  c58f35a17baaf45b81cbdd209bfebdb03c85ce4ba9f170c2aed5c11472381137ea1fd96be1c66f60f296d32f971109ab3b5b9dc198b5af6da425b5bb0639bb7a
║  e96178b3b7c43be27cb0600498b4a24eca3660a0b12d29118daf484fa55fe38b66c532e69a12e45b6ba45ef2e3f94d7ac6ad00accb5c75b3b93a73cfe5a624e4
║  1a550bc9561996109c592b643d329a60b63a8b03ea737945c0509de147bb30afd85e6e4ab3d058e4a6955b34cc12276ebbfc4353aa089abe4531a75b0dd86f7a
║  a844bd53f641ca4b10702a9033a41c55782be8a457105afad438d4d15acbed2c9f7883f333479e9351cc92e93d6a1d877b2ae2590296f3326fc30542bf3237a2
║  5d52274cb204c450e7ec4c9adeca4c303fa0097c452292bee3fab371e6cec5beff66c262f87c0efe07823744094a3248ad39ab4a0e18757ef4dd08777d7c5a90
║  41a31408854449a3977e90cc1824cd48f90987c5a1552ce8608da8194e7279156070810c5b81bbf3d876b28e3fa19f92202b9162b9f5963b14d892714f08b997
║  f512d7dcf886481af1dd9ae2857c543de69f5c7f76f44e0a535eae06afd0283df11ea5c7d777dee44d1ffcacd7dc3b23732b1bafc8d07cc10f220703c4f83fbb
║  5028a62d5850cb3dd6b804e909d83c91ff4a330fe6c51fbd6e77f8f74a68b5071b0a9d72fbe631ef49cd1de8efe8845d1d226f2677d8266df03c1203c95d415c
║  bb040558a914b1359b9efd66dc22fe5b3540027599c4ddc8cd3ba5ceb2c9793238394137f1dd01119bb2d37c4cf40570cb8676caa7a7edcb4d0a0d3129d59246
║  e3572a0bb93f882bb264ae11c35510a04cead8247cacb3d53c444477e1b7b09d66d936f1fa893360863edaf588d8929d0b6a19f9006d0349c4f9e7c205c67b3c
║  5d9011725271f8bf12b78e2b1d7bf5bd160dcf617f246ca6eb83f79d0f40be19927e870fb92025d9975db2e0ec61f69a052be71404e3b3a27bd79ebe2f2054e0
║  5c64036e0914f9e2fe5ddd1fb94639b7085f732d5f385ebaec31b74bd7b4149dfdc8b9168eef525e7dfd9226cbcb9d3ec9f60b9f02c97d17839305540809a423
║  638ddb026e9130e79311ced0bff131896b2eed1f478a820a17eac321a3c8e369eca03f553fded19b796c2b2190936e804f21a10e919dbdb2fac464eb3e750eb3
║  f99cef5ca00d6c066fec907919c681e04182def1c90efbdbd608cbfeab606ff2b34df5107889cb1d346c9134cdbe184c2e465255dc94406114bddda165d60303
║  49a17ec47906c4ec6b446d7bb632f1ab82d63c452a4e5a737ca94eb86cc2c92bf15bee384eb079cbee4aa03c7aa5597404e7d7f77b3d5768b6e9b61f189bed7d
║  2411803a8171448e7329be9bd8acd0d0505610bc745d13f26903efe53ac49f823711aef1b96b8cac8b9209156261b0124b955b1e51bd3bd75b7d614d461490f5
║  dc4aa60dd9bae65b15063bfb2dbbf73d3d97f08eb198e5dacb5c0fa5e36c9a927fad6df5953a56bb2f24114852302d3e1e909a79973620634a346f1b09cc623b
║  5424499238f991ed1413125b9250e3ffc4e972c67009e0a08515999f621fb004265183c19ae3e62a7581fe0942dc87d166fa38b2f1beba6eceb40ba78598027b
║  e6f915c385f9c4e9f6af0d0cd1078035813cc94ffdfc5a4430f76d676999308129866b5dae68b67b6e27a776e821a3d03e238449e8b27c33d51d8bad7f2b8354
║  f10152a8068d2bf4d901280e6a4672e1f603150d2ba082056e43fa0e251aa0f3dc3c91b653aae2043388b8b4c82cb241407c97caa5312e10cee7eac3a72450a6
║  7379fb0e06cf8b397a73c0c3a31c69265448fc495ba7ed9287d06a1944efbf511887a073041f946d20a39ec57ee301c66c2fac2b88c09c92ad0010b9f02485c2
║  9b565d610f25b847587f8aeda1f647cb705f92d16cd9b6c5511fb4b65e6abd1530342c6ccf961f8d9b80153f898c5d68ea1aa3778a04a2460c0f17f64e3003dd
║  4f559e8d2e65acb6f6eac9a55f08af8bc8f3df48a2898ff49ca954c5035a3736d7f503a4ed4c92556c09ee237c743627ad6d91e1e2e7e7a24f8caf21e84a1ff8
║  45fd35d14b27ac1ec19641c72f37cb9063aaf6d42dc7e67a806fccb342bf9bb4f8308b8bdf52dd256a1a06a920b0e331772e50467fca8a6853ef3e76ddd81706
║  659762208bbb1bbd3137ff316887c85b4fc883076c4da74118f4f79568abb180c4f0e564a91d298e265f98e3a3788e81ec606e2b841ca245d890cf75e3ff8558
║  3d1b585c06ffa15f80ec5087b2f432cf0b6f73451d804ed659cf4952f9cbdfb33f674bdf39a18594b6e8cf7cbd45d37cecaa1eba20fadc587aceab0a780ad1d0
║  c5fddd0ffda5efba9e980e6aac006e2e274330b4fa634a903b299937cc0f20d7845459c9d9853af7368c2bab9b43ebd1aabe6ff40fc10e91edc082d899c6ece2
║  cf534d29c6b72914b49d06849bc6d553d9c67bbdfb2ab6da46ba2e393703c31299b1f03617123d074986d4ad6a4f4fe36991f192278b65f8790d2f6b8ab36877
║  3050b54686bc1eda98ebf77ed66929a87ae92a174dbbd9366f467ff6211642e854e31410ed75fbe8cea98cd408e64e57cdd587a32266d3cd3626ffd7d1d9b30b
║  e380d8aa0f351e2df5db803e5acf4314eb209f1d0f1dde2d79a0c9a55bc9726430f7296338b992845b22003614595c9550e2c297feab44a0b59e12a398a29255
║  7cc121468044075ddc654aa6fc23aab90284aa0f03e4877900ed4d237f121e2405b1d0014bf7d1a706e3885bd79d8425de174c7c6ef16e61ce94bf734dfe5413
║  2d60c4e719f581a3c4d7a334e0df376ae52b044b10b3b22144563e7b98cecff630a86935b997c5a066079fdeb728e1a23425c672151ebfdfcc8c0fbb5ded925b
║  3f2530f91595f07350f24a135981091621950577114f27367fbb4d8ce1b1892864172c9755fa7297230460bca8d24b1f9d34cf2859369a889879a2a4d5f8221e
║  22798498c2cbcf31454c5b6174849a9da3b3cdd5e7e9f02641438191a7bbc42a445b5c92a3bfe0ebecfb5f8081d4f029323f75aac9e10d4047637886cfe00209
║  262a84d40000000000000007171f2a2f363e44
╚═══ 1 ═══╝
*)
