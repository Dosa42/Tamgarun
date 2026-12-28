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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  bc8794cafd33fcb003dd78e4ef8f167a257cceb47c6d00013a732b8a80fda2ed6fa7b1fce2796094fb29f62e33bbda7bb6591fbd57209ef06b10dcf658dda001
║
║  05a7d5ed2bc24a33662fa01b2b8d0a2f15858066eaf78d698d350873416527284e8238ef499980d542a4b5d528597919fc4e1f734bda2e50b3afb3ce19421302
║  8b82820a3d4648ca2b8a0b94ba6a589f4afe90b0cadc6ab0c256dc8572d37d66f3a045c339afd309b834c6032ed6fc1689962bc11fd98e0a68fa96d8016bc2ce
║  24ad1b0f58863d6c1eea6490a8c2e5c81151afaaf550ad975d72ad59726203db1b2c1d6eaeb17bb8ad92f90450ceda72ee3a2c8c4aadc3be572961a8a40d41bc
║  a507bd7642e00a107948463913361a63db903e536d7ce3c96af7759c031f886b730ea207622f43bfb80ee5d5946efc73b75e41ad9242ac8661c316bd4489f730
║  daf1e5fdcd4170ade0a773cdb341eda31bde8bb2321220c39782d0aba3f8f641f36ed6a956859d85f06687f752efb69df21d6a0ebb8ecf8a2505dbe87f10a293
║  55b01f04136a02986583ebbd0cd8292df221550a45d2e59594a9c34fa7981f7eb9e8551373f60ce3b143bd5dd8173380333fc79fb96821e3542f9bd29ba5780b
║  c775355610b4f323be579007154d640a58afd7fba6bc44681380e62bdda58f5b608c681bd96f8773928f774740a6926008839ac8dcc6d5679071963c9b615528
║  fcf337e6b05a3c0fd1be6ea644a83f7ba1d72d1bdc05e49e09087b0a0c5385440aecb9f4dc87d9a97d30e61715f9fd7a51e86e37dd226d655642897a1de43f44
║  dc0e9d2893d43f057fad82a6c293fc880dc2d8444c2d68736a19dd77f794fca1608599b094d4cfbaf84045d4d1203cc0a704cd5dae4466e2113589a03b66b359
║  45baaa83c5551aeffeacbc6f71e8ca315af446d6d4efb7f2d76373de5b122330da526b040d057cbda5b078ef2e44ba91931a4b559452eb536f143f92cb9212c9
║  a653543f5fbde163254370b5f99feec9bbc22ab1326400998bdb3124ec0b54bb698c279b4b91a47cd11ac2001b7c4072cacc8831f2605e07f9bfab74d00832de
║  06db2ab844dece40b553fab0822ad1c84a6bd0c49362c44007054d1784b823d6b971d0fa346a30d2b9e8fe7d1792b4064da39461165a029c5f27c607963f89a2
║  ede1cea94bd7908910b815fd9e35eb1ea327127c7dd36321a2bb964480e61c3793893c3e982bf19cc3fd2cffd2df8726ea4dfde87f4dd52fcc8d93b175ab0646
║  c7e5e26fb9494de11ce24d0b415db38f0ef1dccbab9f83d6c062228283da40e5304556362c7f94f281471bd069489f15bffd540d80d8faad4df53d945c096ca6
║  7e6579455de1439eb64ec90b919fbce47eb5e0e3342f437e5fea92db992a50ef0c49a37af6e89bdecdd651a99a39376a5f8e23a03726144c0440c8e1b76cb3f5
║  266fe6e1ffe685c203b48453c2c87f780721e1635e1d2eb86328ddc38307cb62a3f52caf11b0978106602950ff7a7796e0a1ece1f7bc552b95dfcd0f0f9bc5b9
║  0c99cec16347ef8ba4eb7825f180702e79abb74213abfa4b0653fbd91f894293d25a0c618e6b32555a19663bcffba971879e71b41c5eeea18aa31d9b2f0b49b2
║  719a303fd0f74501eac002b0c024ba5ce48769104b1c2a6c99f7584e28f8e50001d2650f7f318d5544a34a386e74a5f96ac58b89f0d1d8ea5b3098868e07dde6
║  a24273fcaeb8cbb13e27e22daf8713f94e22c731354903ff106ac0676374894245cc1bc695ed5f37c2515a36f4377d0873f7b6652dfaa7f1decb7dcc266620ba
║  6082cdf6e0df55bedb4d627cdad40853ec9e47ab8f7e82ce795fd8dfb3881b7361bacc70463f6fb28729f84de7707a8fe53c53274b88519ce18d1345dfeecdde
║  ea014e22e4ac6c4517dabd0c85a4063451da20334b8acc7253957a657e924c193d6ea61f05e5e224959d2d38edbd59c2812fbc577ab2198fb913d59e27635c50
║  69cd3eb7ebdce2b77fcdd6f15e7f097609cb2c6d0653723cc80c4136f7e8ea00b8420dc4d65600e827bf5ef9892bca3e0080e97facd5792ccb0e75b9f223c0ff
║  9edb4e480562429f07e098a808901508d82e5a59365df2eae9881e2708ec552fed1ffb7def802626c9f1c30662e6e23383da651f01532e935e36cbcdba65aa81
║  b26f2e42e6fbaf6aa42752284cd77b59f219e227689159817b667c8f7863d916cecf578126b62b2adc4b3839d7e5fd7fa8ac38ef545a734ca0a44957466f4f45
║  cb61b104f201ccd496c16e15c534fd0d0aa4e2f4c0815b6de43d115d192a545d7069b3a41d197ab7b17807291d0cb64118194993c38c69e5d2d04c8034c95695
║  d162dda2fb7c7c1c955805cf96eebecf31c1db4dc5f3279b512f2bcfba5939698c655d68096bdc9212fde91b985b6706697e80f15b82900022a1df879e9516a4
║  614eda6bcc5d49d52f88557ceb5edfe7641afaf2bca6fe76a992e1b95672a9f3e8e9b443a46a50908a0ad847e57407f7c3649b11e284094905aefbc3dfdaff6e
║  56fec73a301967343f37152dad82134d75e82a1efc01f2b95e9e8a47953bc30ba8dc00e68abf8d781deb35a34b54b7249a8cd4d133284bf82e989e3ca571d00a
║  e281837f96ece18853b60f428fb2d6d8223d76af197d025d0b1a97dfe2e2698af22abe5dab21b2fc7ce1259331e10155249182a4e904ad474f8b5e1470f17398
║  a64d6613ef06fe5eca12b1441db638214ca4ceba1e60301b1ecbddd48b3c77170a30589ffabd775cf4d7a7ce99c8b46679cd6b39284505c91ad18983d165a633
║  f45b7e1041d7029ca8db7aab211a746bf2a4c767cfe123e1ca36656153153d4a0f3f054b09667b1266071317060555b93fd5f49aab41b48d3827fa39e6e45d2e
║  2d374d423f7f9a1047c9849cf7722d79b8d9ed2733c34b072d7fd1dad38373e423c49271bcb607ca719dbd5df263cd4ab96e35185a13279958d46ecaa2ae6758
║  7e502c4e90cc895afedc36ce6582c58e01ab06ed8a941b21adbae97c93df7ee7edc4a79a40e1d7b4857e9a5d93286118750ed959db837af33bf2ef7c1f4f7631
║  22ad397a039d50150a5391dfef96a408a347c546d612cba37b193c6c975b2cfa5fbffdf4b006bdd1ccfff32dbfe2cf647c53afdc75b9901713abaa9507a84a5d
║  b8fc897ea00249eb2b2ffc16a60e8737a15b501193b402a66cb565b17aec3567a117064c5633d0923a98cbbdc4cc67f5c436fe75b4463e95bfaa1906ee56e6f8
║  20b5ce40f548914f9e02fb7bfb3adef7d138c02ca2410084d5d1fd945d7a413bfc053b98da98bfdd8e3c8513b8c497b87a500265441268e6881b402a3d162667
║  e01938e15990c6f20161d099841f0807b45d9b67668ee53112c89b4c977418b752dea067f0dcc3f169ae35af3de13aef6eb82f5cecb0bbf248da9bc3bf573684
║  77f04f5405bcba55fee6230f057e5eb0de8a253c9b81f1b99b210bf244891b019a590d0e7c57ba2845844ac116b3789b432148558df32d1222e02330d791739e
║  9b813fd482de3713654e7a599eea2fba87425f454564aa7a72e3375f54c776664e9a17bb657b59c349f6dbc0375f9c92c27da3534294689fcb422e3fa1883424
║  cf17b993e318ea6910c71c05fa8a0cc269ad056f6c1cd7ae7f0e6341edc8465c6480c8bcb95691ca5ce5a7ed1477c2552078869fd98292cd8968a130e581959f
║  f3277938bb8a1d918090f18ae5dcba576540146a22951867af74f9ae8045904059f9a19bbc3ed069f5f86a63b61893007a4745aef77a57cd35ae234127d56fca
║  c2ac6b570862e20d8a04474d86d4225158905d3463f3c60b04af82c3d1ded5d9ca0327ab70587ac306e06406ca2ec225b6c7b3330a62b0459e310cf73ecc3ae6
║  a96a265b62220ddfb39021cb045f521b2158338e149e48e1bc0185d61fdbf09767dbc5503a9c204263911d0f37c815c1781d1c258951140dcdf80ae8bb986ee0
║  bee58b7107236a6000666b0c8e1698c280dc699afe1cfc88f3131b01c77bf531197ea675a348e6a59452af5d4e2ca2701f2276ef31bf0b13106964129ae18c55
║  2a6b443b06ac27a756fa7e11ec7ab270b3f3a36612623ca8ddead9001a4656406cd8fa785da9d2c389c774da0fcf6c5efba66bf64d8837678657ba8233948cf3
║  db4501839cb95d319eecd266e28bea6859007f82817b806af85eed3014314999fcdb6897da2a72f5a2f662ee1e389458695d032f7e1f4c3895be2fa563f4904c
║  ceb7755e6aedd318676a307d1230ba3733d47a896a213f46d4e4d04864a6207e2f8f51879d775911ea31340d78385372d9236fe5d9bf275833cc6b91c79e03d8
║  44919aea7799f1242f7456abc51d16818d23cf10d6fa495d3fb373033247c2ba2b9fe6495ac4cb12f6ea341e89f420325a9069e30840fbc8a2738f4d1fd5b69c
║  c962b538cb7acb4cc5210280b5b098ecd9857fe85aa0d08750a7e9bb8631222a789d649220b403c8616fce8a3baa727b7909354c4c44a23e26755b3512abef75
║  25f5f143318cf3d30e7d09c8d43e7948f658518dd7eb44d2a6b791a971443ac0600e52fc4489f77686c3a8b1c87cdb98eda185303a6e2cda0c8b184d9a91b9b1
║  4cdc4be0bb3de7769602847954dbeff4fa6ccb321148cf31997209ef703fde2c12d424e68abcca1699651bf8baafb49f5301685fa81e638b905524446092791d
║  073ab6d15fcb3aeaa82e815e306679925c62452e62a2791d73b13d68b1673678eea40695a4b348aa0c5723c0c04018849b38973fb242d2c2157b70af64c713fd
║  0c978feb3a75604e14bc58e0975cb11863236a0496f6abdfe38356ff4eda39aab4175293072e1420e0d211cbb9f733697e348a39d08524983dd2e2f07a25aecf
║  ce584e5f0f47ef6331fb6b5f7e933cfb1ddac079bfab58af43d3257260f8d9da795e9b51625782bc83fe48049ac443b8e2f7951bada91981070b3c3f2a219086
║  8d6b797712fb37849cec077c71709f94a2c26d281da83fc12238524cdcd6929a4c447eef70415399eca9b857dad025671314152d9abc84b1ad86f26a62fc5c7f
║  fe2736d67682d44a71108adce7dd60c9366911d3cadd4cb906f95f195a85e4b9831f88df40978056d0d39961eb6dce3cefd0614729d8a525721abfa8b9adea17
║  8d59172e5a3d5ef7def002c936b727f9d1742ff098baff17f1e7fb2e7aa9dfdc9e6508d98956cadd4113cc7f6c6769891b941120ab415076dabfebd49059afbf
║  a7dd25b8808eaffe8bc966d82cf1767a9148b26fbf9b1386f663cc3cf70dc7e132abb1914d0566d0053f2f3d8f251dd7f186c58eba10a29f0b259b8c9fb892eb
║  50da06d745694be2037453fdb8adc7cebbe9db1e1a0788e879b0887bf4b458fe098430e37a58f81cff9d1ddda8a5f8d525e85718215e30df6629025031feeda5
║  7906047d9dd535b1e6937a2634012893f518531c165e6236717262c2214204fa00adf66ca50c779054529a031c62f946317372452e3ba6de50922a051587ce06
║  11db1283bc4500a4e20080044b65f9edc34f893a05af8b863d6216ee9a3c70879993dc5c0c79d4ff4a6135bb111adf9b8174bb14e46a66b3db69898d2c9ba928
║  c239b70bd89aec1a256e9121c8e4a7db33b942da8e80b8e2a07ff47b56a1115785e8622a6a936b2d969fa63bb3f6e0e9cf50a50cb4c99eb6439478e0fb441d17
║  4698c0eee8efef152358760a1d1398e129a3ad03a89ce900386855b44132ebe0ca9b23ea6b371e55437a353d7254509fad5f24584179ac6d3e0550638f1827a9
║  3fa5371640e079854265e4d0bdbde9d44575aee1bbc5e1e6dc20a9c3754d5a6fce6f387225d6fe4a0ff633f424ad126c35c3dc9c500a32bcbe7b94513e3b60f6
║  392e1e059c3c4791527b39e60883f40d6c109d1c7b12904373d7009f9671964665c43327a73962eecadebc16d4d3369af3ba2877eb5e7858547b94b5c5d0ed4d
║  dbb38df98ca335d874a556d5ed81211ad2f369eefb6a749eb2c86f73c5f621d68a2d7eb5bcf961b43c57021bd76049c74bd9e533cb53721031fb8c0205ed5c47
║  388cd39c0bc9d2bb3197f69da2e8a8f559743e41c8956734676883b66dca5f559c2983151ae718de7bdd047a4c158c46d16c1abcf42348bea150edf949b0df6f
║  4c52027b9c309f62d145094de07c9c1827cef26f3dcc0362f911e4c41eb0ba4099abbd5f17d81c1b91ccf42ffdf122fcbac763319a6cbca1c9e8661eec91902f
║  9b37e725dcb0f5f0c3159d09540679727e2be45b5ad9ae4a61a6ebe590cbf4d74464082f2e470bbd5ffdc7ce87565f5191f13d05fdd7ba2c913aa68be197b9e8
║  87350725a2d791c2fd4eaeafa98f0d3dedb7e2cbd7aeddb67c6440aebaf33502d058c36a092c464b70c12c75b2586f9798e742bc2a2b416d15f4c5a980691dda
║  fe7757a09805553a0620bc7189b144af5047b5f1cd37d9446f12a5fb7803673c6ca3a46945ef95f8bc6bda1c9a6cce97fd73a0d8aedee400f6afd052eaa57481
║  c4cfd4f00d4285b0b6ec72839de131515a62838fbed1d94b6c848ab5b7fa0528297091b1b9ccd9f10f5a5f80ce022c3754d2e7fe000000000000000000000000
║  0000000000000000000000040a0e171e282d34
╚═══ 1 ═══╝
*)
