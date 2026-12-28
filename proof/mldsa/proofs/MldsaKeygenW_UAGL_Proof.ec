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
