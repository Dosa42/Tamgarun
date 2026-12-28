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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4258a93112a19a241cf3e031b168e5b90c063d0906773ac4036f4a431b02684dc0a7650a27f64883e3018b856763cf5dd07be3e51af8680fa9a3e2098997f30d
║
║  209dafee2af874436a1c208bbc6defb65dccccbbbbe27f920b4ef4aea6b7e62f036817add110dd9b96c7827637c19360f6c781729ad4619c3a9ba203f0038563
║  6991a7b807eec26624aa73c3092f229a33e428008f246c3c5c53858f4930a09af6bb85bacaa79a4135467a0d2bcd383a18e564c3ebc099f6d4e065c758560833
║  9097ce51c607009d16e088389ae2f2a57b682c625c48004f5554b4d4ad2e1959a04cd6252de16b59cdb3501c6873b116c3ab982993d34a6246cea12e28fbbb08
║  d96319ad58eb3154c64005ea5622726accdc37dc90d7a93a513ea11aa3e01f42954651de93462558505ffbd99636d0929d4e0557d2bce07b129bdac694f68bad
║  50c6448327db858de3e6ce6150ffd724ad968698350a5c799b383ebb19c71d6bb6b1551b1c45bfa7af8c83b4aa97a687a9865128d420bb0c6dcee7718ef37a61
║  ede875cfef8fc2c9bfe7c32c5b48cf00e66ac4f12b8bcfd4e25425be39d9f006afaa94535c14b0001dbf6b1ff8382ee3cbd2762cb4736171e22dfaba7bdd1e0d
║  9ca54e28ff84d63017cef6b7d1bc88324889ddb856e93382f1a25c42a6179f499a1248748122c624290a6c2a0d16f3773b409cc41b60e7eca2d8fb759be00f7f
║  05f1d4b9f99933ed5e5adf3c54fd0e36eee3c35160eaf45f8afeb855d14e303672b975d35aadc1a0c5a90ffaa34f295c1db6c9758eb0dfe730807767b979ddd6
║  3486ad8abe33f4d6d4775093dd0aa3b0e2d8310eb5099d549be31449ecc6d74916a0fa423cea977d71d99e7c6f899157dabc670704a723d6814f66de46408bec
║  dbd5913f8334ab8546a13d4c60124513f641d92b04c66b90cfbe3d531c90fb325bf9ca4d1b61822cc5b7c5c29b91a2ab525b64a35caf8418d6168ce432771d02
║  21d7dad185db6f2f68cc2648101ed4e512e8bacbab037fb6ad354df0071a5c3243f0f7d018a2f575f1f8e0089c62d02800c4758cb0ec1326f93cd24b0fc3c9c8
║  963f725fc672677c928408de7631752adb2434f8c04099acedfbb63e1f08b6177975d324d9f169c05cc5a67389d6e83b7b6facaf5e45d1f86e7c2f185342aa6a
║  0ecec770315b936c5a5a31fc551c345606ad083d28dab799d67bcf239e215a4ac1b106a246196d8b1152a59dbc9aac6edcb5fc8beb711048d7d49f199c41192e
║  8e256c1c3a1caee7a914224b9f63b0d4198465cb19156439b958a0192c0af1b903aff7c30374a350a00a3e7afe047c68060214a6594a0950ce1864dd19e60c30
║  4801a090a04f7c45af2ef82c7d1b714a229bcd83c0a3e9f3a6aa69f1b6a984202ec7f1ac39fcdb4ff748c6a3db24dbbf3f5f320df03fc31c9e45e7a39df2698d
║  c244d63c1d40cea5ec779805c0e5eccc94678eb35aa7b7497a5d311e1023fb86f730855bbb4fc344d4ae086a55bc4649c5bc452e201bb1d76dbb652c4d115ce5
║  bbad77e625562738b37e3c875a45d6d279e0f6601487c1d6ef928ba5155ada2f31be4d5fdfd19dbeff9d39ca83314276c23438c34313260bf742c612d6937b72
║  2761012c98021fc9903d52e92c26683b6129c963f9e98e7a86ffcdfead7a7e1982538312fd18d1187e16c8c9fd3b1a6d0f32338a194b6b5506e2358e4703d126
║  9d2db8d33a3f4548b2a418d835a015435092b8b1acae32aef05b2d6b6b9083998a34529b54640e1bb2086bd79711e0fd89f56778d0961491f0a5182c81b7539e
║  74d3b8e8623599be8f509208ec9ba1d12f9ac00c758f8eab793099d92b7d98106e5becebcff8f778643978086fdde0f7ee2db321225174a742499b9128fe0689
║  8cc33e03847ce10b75a9dd904ac4a6b90b8052701c37f147b2bed4df6be516e0a669c250b95b3e59747da7241344e05f1cdb524ef0620ea1f70763b19e51064a
║  c0abe6514fcb47a66b2fe6551cf521dfbda915a48548e94c3488500fb118cb1455497060cfb43ef2fb910a0aeda7dfc6133c27a3fd12ea90ff263be41183538f
║  59ac85cde95259f975d45d9f14f62719d31f2acf29066b6893e20dd6e2d3d4a2f30f18b593d62585963ab797ac0e17de8ae612668e22d676217fc9feda92dd84
║  36b6ab7699da821b4367880281d98fa6c7bf492295695c67f13cae80b9aae702dd7c6dbb0f54361b5540b5c06298c241057d1be281b1e4be1e8ddf6920eae5c0
║  7de475144cbfe69db4ec02c58a3f353b2d9fa80913361c1e7d6215f654d08c5ec91bb590a09b2b7cd7132d2654ab2df7c4c4ef882ca914d5248ca80b6e5b023d
║  faab2f8e969a0a5dd6ea99a6e36f2f3b18984ecfa9a474436ba02d06729aa9870dfdf14e9afde520c7d64f182fe8cd817d34e5e3df08ba788cadb743e0409a3b
║  29550a9576e95905e231d2a2524a72ddeb6f3600502f548bbc71e17a0c814a166628a30d4f37c94fb56da5f359981b56de368d46d9ec35102505f482302b88c7
║  71f28c6af0e7b0d96737a1897f841510b78fa8376f915ccac83854acafa0e82ea7ad5e79c2534ce49cc46c4d15a692a90f2af81e59475af5b646548ed33b9273
║  f10eb6a0efe70bfc0e43e948c48665eaef0f0cf5211936a6c1904c6a34e0f315eb9918000d2a653d0d8b7244f4bb72d9760ecd2da5ffb11c29a10c68ebd729da
║  ecd6c800c922f06d682602d2b456ff00f6e61de1f04e6fc2f441ca73e7d20852e650fc92d0b7dae8ce9a4dee0836f7c1dc08b2c84b665407306a8d1dd8212203
║  066e04bdd5626416ac0955047f1e124c5fa764a926788345d0aee88f2e47fe8915d2b72e38c4e08ff238819f92b51e3780b479664d88c0cbaf56ad7318bfad58
║  3ca7d1913c4a10ecfc03da95c30ab3df1799dd44c8cc27d7249b5c71803b2e8caa788f71c08d8110ca40d88617fd5c70a58c6d72b9c1a29970f24462d1b0de98
║  7da8eb42a2029c61b8ee1839474ee21b58c246eff868917e0d8ec5824580b612a1ca1597507a0cdee94efdfcc1c2dff61dd5d4535653a81a98f92c7cb8b90b5d
║  ae92a4dce9d0d7999dbb03aac6c264f48343fe888a5b7149713502885376b2c864d3a054fe51f28f48a367cfba738a2d4c09a856191ce478644efe5d6209d53a
║  33a4418828b2daf94c552d7c5a4963ce0d4225149cc9b2d510e41ba2e8af51acf53f937f63f4eaea10af65c393592ddd58682ed5e37910b046ece737b7a68af3
║  905e414871cb0068aefd459e131aeae6202d0fa8064a982dd0ef680bfb804b717edead2e1fb25787c393343b1a93d633766b5c2d666da37bfa4d9ce9a148b550
║  34072b8a06e5c0fa79d4df0312dd5c365f26e04892a06ca67ecefad0634c0ada96bfe9d4ad57002cc363fdca389980937a57ae8cb0e2c69bd910b154de2b2889
║  1d84687bfea7efa3b1e25b8df96e18169f5885dd663f66d539f9a8d1d36098fd76479ba2aa8c0222e97939d115194c4308ed733ed8659be73101371d59e695f6
║  26c84814f5eb8573d24c463f745fd70955fb2cdb7827567d534ab2dfea76f4aafd5cc2e189b8a310e09dda15fdedf4705eee12b58006d38cf3958b9dd5eb421b
║  bc407bfdb7c920368529de2e6d080e02a5148c8fcc143c75bcfc61d4ff36bfd4a2fbd6b2235aea976dda6432fad039ed6425891796805e169539700d6f55c36b
║  822b9ab79fffc189e1b303677736ebb9b37670fcbd08bb76c31b0792599409b5cea9338ac2aca663511a6fcd12b7ebf2ea21c5c502b65b003f38a4aa867db41c
║  fc939cc820556b55478f3a5ff0bf81d92ba66b2e56ab84721730f4fe8fbd01d5e786b3fb739f39ae291e2084cf142eacb2775fee8faaae3b4e9c286b313e7a82
║  987143d3fb9d17c251b7e352b62cd8224f5323d1c60e7ab5207e1cfc3c33617094f0fc70433eae7d35f71ef6e8002e8a27c8f28003e68908d487769add62621f
║  1972612ac6e194f9d4ffe467cc182487e698fb6b4d63c6b77206bb6e43325acd4d8c198114b5793ce9527dd79ab6e94a6b2b0d47fd3f48573d6754f4cde92ed7
║  89ec9f7a379cc1abc9625b9544c93764f40b4c0cb262c7f0e863e75003a1e724395f22427df54e3c1e1dcb822e84b6a8d9b55e2d717c0efd8f29ec43fc3a2dfd
║  cf2cc6224815ba7b651d9fb826c1b985dc85a2990464fdc3272a427608708b118d02095c5a8e3d6d50e0cd13b3146fa1ed957e336929745c7ee8d4cc312e00eb
║  1763a8843239a74d0eaf5aaca379fd28e16e3f0f9e1f3f7cc843304f883a33c06812ae5ff05e0846218c044187208600081010fc14badbe9f902e0af9ee7361a
║  8c6310c99057ea7487f87d546912e4c02074d0b15f8824d89b834a2a7b621bad5433f628b9071637ea5603e3cc82aeeaf9e7aeb761970a84cf1d464ec8175c85
║  8cee9a5665ef83fac2d3a6c55000991e8e26d042ef7cbffb99db9e4082401823c579f5dbb35cc39ed949f983ae071b49267337fbdd6afb2e6d28d1ff99b6bf06
║  8fba1f549385cdc6ce84604d6ccef8f91a1001c0cf12c80c082499176b0a1b25442e3b1e95ed71e60d7fff6b09364f9afb87c7bc0b0110002ae5180b6610ddd3
║  64318c249231b00310cfb3a18ca0b6e74659e10016a3ead1e87c2125b170f2175e750874298755d50b095f28d4b84568d5cf71c2b27362123ed76a145293bb58
║  649dec368e3fbe63e7c9ab877a9885b59137dad922192ada2293b8691434901048162cd6f3edcb958b46ed67a733e22a372b7926ac2a42af6ce80c22c39d4c29
║  28b491bf7c4e32f19925d4d2a3c4511364d7a12685436d83fdd212cb6d9d09f0c34baf069a79775223d05724dd52ca1b36c9c0ddc294d214e15aa183662c04a4
║  41fc5377a59f4d3d92a2f3685bf34deb0d04e0c6bc1d8b4637e49a7657cbfcafa9c03c6ad968942bd69a3df6fa77ca7dbc88c4dee6c1d677b47019243b390b41
║  192496f74c926f212e61ee733da13a91458e1d2f174ef4f8c8e29cb6f24eed9c2c15b9fe60344a70a7f2c79206ea5cf9fdbc7fc743d7bd4fd1bd1e7d5b2a13fd
║  dda30d39e36209eafd5297565d63d6b390268757f122aefcf53beef600fdce1bcb4bfd703a9256c61957eb3b0e001337dae4e16a958fd1c3dabe68268c43d2b4
║  cef3343a0a53245384c5ac8bbc8d4f78a61ecd29d76c55491187a3f8abd2d6ceae8136327fcb28c1149f252f91f17de007f7da88d6c1872ced191379b5bb44d9
║  1951106db806ad6ad0e2f3a0c751cfd3438bad4c5806ad6ad59bec12ebbfa04f59c027fe4c735646fc5e7baa24c081e0bde287e3af61ea449eddcfc8e83505c9
║  109a793da79bea0fac5a6373f6128c03e5cc6cf662cb480e1f6fc8d6f98503bc931c58d8ccad0c51db52b35b30828c0958b124bd702cb724d975b6a9ddf7e58d
║  9673be2258095eab2123daefb930700dd7e2ea119d751c271818d3d45e6094644fdf4d8aa1d114257d35707fff772a5da921d554f3c1994e021b6ccccc2a42be
║  ce4228e75bd74f970f9c6687b886cf3d10baefdee34f48eab25e16323f929474d9e10e409c825cd77425d4f4109d6048c091b1db3a28e50a692e441efe7c71bb
║  da6e1a56bf2579018f6c259eb61944d3099a18e46a5031630b94dc305239bbe97b3fcfcb168d39ef777f099a97204a59791499b1ec8e2a8d1c1d4d446e7db8de
║  77ca03e942feb66da386c48fac13fbabca8309eb93f59855a539eea914286d3ecc1c5d593215610c6629b64f1c3048cbe55d6d91276619c9de53370f3b3653f9
║  4e77791fd5e4307b3ff2304dbb2cdb39be89b3f2cff54c31e8b830567a87bf3652d9192697ac120f420b3342a8bfa14ba0f396ce6f55a6c995b7369300ca848c
║  00c6f80e194b5d5f537aaf7e6387a591a2e1d14e203947aaaf757ec6e83927517752bfdbe8620de23cbfde33872d4cda729ce0bc7b117a041a05035e1d9b09f9
║  bda63a863fd8a7c30f77bd8b28f9863d4f99afb8bea590947997e4d7086f148a3ff2d16051a21730af32dcd72e498f72b0ef1fdf6bc464152302f09cffc718be
║  6c77e4ae8e3849208dbe529d8819e4b18fa855af64f0b701ea0114e079c3ffad33fc7f436daac99f13dff2685ea60805cb428a0aa4c5a7846a8e3dce9a65fdac
║  90053a1abb881a738e4303ef891ddff4102bda1f372f51c7b2e083d03fd1aadc2f6520c13ff5673dcddb9dcbee0957ffe73ce634802a0477ee4d12ebc0d71fdf
║  45b1a7c4d330cf02254ded99be0dd77a3068d50d5c6c1db8d587a421522b2a426d91c6351bd5b0c7ea742f2e0f5ba5cefd5746b2a85d3b66478f536a21abfc9d
║  630e20a40489efb550caa4fbe71483f13a92ce91d1fd6479de9099686297a795becfc1b266cca0bb15a93a1458ba219c84e8f9aaefe494618507e2e748637d51
║  ab6c6ce24e2829da8cb96520a5d6bc0867e939ae991f4105a5c8b7bf35d9911147a0a0f5e786eac4a000f42d57d242f97a08c318883782245914be245a29f2fe
║  7da2f9131442e0f808588d93c8d2dd4558848893a3ad49567b92a2b6babfc8ef058df2023c466d8f1f2636484c5ca7dae8000000000000000000000000000000
║  000000000000000000000003080f1620232831
╚═══ 1 ═══╝
*)
