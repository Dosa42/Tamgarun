(* The step w - c s2 -> hint of the signing functions. The program forms
   w - w - c t0 and (w - c s2) + c t0 in place and passes both to
   polyveck_make_hint; the hint is MakeHint(-c t0, w - c s2 + c t0) of
   FIPS 204, Algorithm 7.                                                     *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaRound_UAGL_Proof MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaKeyEnc_UAGL_Proof MldsaPackHint_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof MldsaKeygenW_UAGL_Proof MldsaKeygenDbg_UAGL_Proof.
require import MldsaUniform_UAGL_Proof MldsaExpand_UAGL_Proof MldsaChallenge_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof.
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof.
require import StdBigop.
(*---*) import Bigint.

lemma vweight_eq n (f g : int -> poly) : (forall j, 0 <= j < n => f j = g j) => vweight n f = vweight n g.
proof. by move=> h; rewrite /vweight; apply BIA.eq_big_int => j hj /=; rewrite h. qed.

lemma vweight_ub n f : 0 <= n => 0 <= vweight n f <= 256 * n.
proof.
elim: n => [|n hn ih]; first by rewrite vweight0.
have hw : 0 <= weight (f n) <= 256.
+ rewrite /weight count_ge0 /=; have := count_size (fun j => (f n).[j] <> Zq.zero) (iota_ 0 256); by rewrite size_iota.
by rewrite vweightS //; smt().
qed.

(* the comparisons of the hint count                                          *)
lemma hcnt (c w : int) : 0 <= c <= 65536 => 0 <= w <= 65536 =>
  u_ldrsw (W64.of_int c) = W64.of_int c /\ (u_le (W64.of_int c) (W64.of_int w) <=> c <= w) /\
  (u_gt (W64.of_int c) (W64.of_int w) <=> !(c <= w)).
proof.
move=> h1 h2; split; first by apply ldrsw_small => /#.
have hu : to_uint (W64.of_int c) = c by rewrite to_uint_small //= /#.
have hg : u_gt (W64.of_int c) (W64.of_int w) <=> w < c by rewrite gtc ?hu /#.
by split; [move: hg; rewrite /u_gt /u_le; smt() | rewrite hg /#].
qed.

(* the flags norm_flag and accept, 32-bit variables that hold 0 or 1         *)
lemma flgF : !u_eq (u_ldrsw (W64.of_int (b2i true))) W64.zero.
proof. by rewrite (sx_b true) /b2i /u_eq W64.to_uint_eq. qed.

lemma flgT : u_eq (u_ldrsw (W64.of_int (b2i false))) W64.zero.
proof. by rewrite (sx_b false) /b2i /u_eq. qed.

lemma flgA0 : !u_eq (u_ldrsw W64.zero) W64.one.
proof. by rewrite (sx_b false) /b2i /u_eq W64.to_uint_eq. qed.

lemma w01 : (W64.zero = W64.one) = false.
proof. by rewrite W64.to_uint_eq. qed.

lemma flgA1 : u_eq (u_ldrsw W64.one) W64.one.
proof. by rewrite (sx_b true) /b2i /u_eq. qed.

lemma flgA1N : (!u_eq (u_ldrsw W64.one) W64.one) = false.
proof. by have -> := flgA1. qed.

(* the zero polynomial as an array of words                                   *)
op wz : wpoly = Array256.create W32.zero.

lemma wsub_self (A : wpoly) : wsub A A = wz.
proof. by apply Array256.tP => i hi; rewrite /wsub /wz Array256.map2iE // Array256.createiE //=; ring. qed.

(* w holds - c t0 and v holds x + c t0, where x is a representative of R; the
   words of c t0 are those at b                                               *)
op hsA (m : global_mem_t) (a b k : int) = forall j, 0 <= j < k => vec_at m a j = wsub wz (vec_at m b j).
op hsB (m : global_mem_t) (a b k : int) (R : int -> poly) =
  forall j, 0 <= j < k => exists x, reps x (R j) 0 8380416 /\ vec_at m a j = wadd x (vec_at m b j).

lemma hsA_out m m' a b k p n : frameN m m' p n => (a + 1024 * k <= p \/ p + n <= a) => (b + 1024 * k <= p \/ p + n <= b) =>
  hsA m a b k => hsA m' a b k.
proof.
move=> hf h1 h2 h j hj; have hf2 := fr2F _ _ _ _ hf.
by rewrite (vec_out m m' a k p n p n) 1..4:/# (vec_out m m' b k p n p n) 1..4:/# h.
qed.

(* the ranges make_hint asks for, coefficient by coefficient                  *)
lemma hs_hrp (x t : wpoly) R T : reps x R 0 8380416 => reps t T (-261887) 261887 =>
  hrp (wsub wz t) (wadd x t) /\ lifts_wpoly (wsub wz t) = poly_zero &+ (&-) T /\ lifts_wpoly (wadd x t) = R &+ T.
proof.
move=> [ex hx] [et ht].
have hc : cbnd wz 0 by move=> i hi; rewrite /wz Array256.createiE //= W32.to_sintE /smod /=.
have hc1 : cbnd x 8380416 by move=> i hi; have := hx i hi; smt().
have hc2 : cbnd t 261887 by move=> i hi; have := ht i hi; smt().
have ez : lifts_wpoly wz = poly_zero.
+ by apply Array256.tP => i hi; rewrite /lifts_wpoly mapiE //= /wz /poly_zero !Array256.createiE //= W32.to_sintE /smod /=.
split; last first.
+ have [-> _] := sub_lift wz t 0 261887 hc hc2 _ => //.
  by have [-> _] := add_lift x t 8380416 261887 hc1 hc2 _ => //; rewrite ez et ex.
move=> i hi; have h1 := hx i hi; have h2 := ht i hi.
have hz : W32.to_sint wz.[i] = 0 by rewrite /wz Array256.createiE //= W32.to_sintE /smod /=.
have es : W32.to_sint (wsub wz t).[i] = - W32.to_sint t.[i].
+ by rewrite /wsub Array256.map2iE //= W32.to_sintB_small //=; smt().
have ea : W32.to_sint (wadd x t).[i] = W32.to_sint x.[i] + W32.to_sint t.[i].
+ by rewrite /wadd Array256.map2iE //= W32.to_sintD_small //=; smt().
by rewrite es ea /rngz /rngd; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

phoare hs1_w_87 (a : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_sub :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = a /\ Glob.mem = _m /\ UGhost.safe /\
      a + 8192 <= 18446744073709551616
      ==> (forall j, 0 <= j < 8 => vec_at Glob.mem a j = wz) /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 /=.
rewrite /okv /sepN hc ha hb h1 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
by move=> j hj; rewrite h5 // wsub_self.
qed.

phoare hs2_w_87 (a b : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_sub :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 8192 <= 18446744073709551616 /\ b + 8192 <= 18446744073709551616 /\ disjN a 8192 b 8192 /\
      (forall j, 0 <= j < 8 => vec_at _m a j = wz)
      ==> hsA Glob.mem a b 8 /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
move=> j hj; rewrite h5 // h4 //; congr.
by rewrite (vec_out _m mem b 8 a 8192 a 8192 j (fr2F _ _ _ _ hf)) //; move: h3; rewrite /disjN /#.
qed.

phoare hs3_w_87 (a b : int) (R : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_add :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 8192 <= 18446744073709551616 /\ b + 8192 <= 18446744073709551616 /\ disjN a 8192 b 8192 /\ vr _m a 8 R 0 8380416
      ==> hsB Glob.mem a b 8 R /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_add_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
move=> j hj; exists (vec_at _m a j); split; first by apply (vrP _ _ _ _ _ _ _ h4 hj).
rewrite h5 //; congr.
by rewrite (vec_out _m mem b 8 a 8192 a 8192 j (fr2F _ _ _ _ hf)) //; move: h3; rewrite /disjN /#.
qed.

phoare hs4_w_87 (h w v t : int) (R T : int -> poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_make_hint :
      to_uint v_h = h /\ to_uint v_v0 = w /\ to_uint v_v1 = v /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      h + 8192 <= 18446744073709551616 /\ w + 8192 <= 18446744073709551616 /\ v + 8192 <= 18446744073709551616 /\
      192 <= to_uint _sp /\ disjN h 8192 w 8192 /\ disjN h 8192 v 8192 /\ disjN (to_uint _sp - 192) 192 h 8192 /\
      disjN (to_uint _sp - 192) 192 w 8192 /\ disjN (to_uint _sp - 192) 192 v 8192 /\
      hsA _m w t 8 /\ hsB _m v t 8 R /\ vr _m t 8 T (-261887) 261887
      ==> vr Glob.mem h 8 (fun j => MLDSA87.poly_MakeHint (poly_zero &+ (&-) (T j)) (R j &+ T j)) 0 1 /\
          res = W64.of_int (vweight 8 (fun j => MLDSA87.poly_MakeHint (poly_zero &+ (&-) (T j)) (R j &+ T j))) /\
          fr2 _m Glob.mem h 8192 (to_uint _sp - 192) 192 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_h, v_v0, v_v1; elim* => h0 w0 v0; call (polyveck_make_hint_87 h0 w0 v0 _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hA hB hT /=.
have hh : forall j, 0 <= j < 8 =>
    hrp (vec_at _m (to_uint v_v0{hr}) j) (vec_at _m (to_uint v_v1{hr}) j) /\
    lifts_wpoly (vec_at _m (to_uint v_v0{hr}) j) = poly_zero &+ (&-) (T j) /\
    lifts_wpoly (vec_at _m (to_uint v_v1{hr}) j) = R j &+ T j.
+ move=> j hj; have [x [hx ->]] := hB j hj; rewrite (hA j hj).
  by apply hs_hrp => //; apply (vrP _ _ _ _ _ _ _ hT hj).
split; first by split; [rewrite /vpre1 /vinp /okv h1 h2 h3 h4 /= d1 d2 d3 d4 d5 | move=> j hj; have [] := hh j hj].
move=> _ r mem safe s [#] h5 -> hf -> -> /=; split.
+ by apply vrI => j hj /=; have [_ [e1 e2]] := hh j hj; have := h5 j hj; rewrite e1 e2.
split; last by move=> y hy hy2; apply hf; rewrite /vrg1 /outN /#.
by congr; apply vweight_eq => j hj /=; have [_ [-> ->]] := hh j hj.
qed.

(* one polynomial of the hint                                                 *)
lemma gh_e_87 k u r n j : 0 <= j < 8 =>
  MLDSA87.poly_MakeHint (poly_zero &+ (&-) (kv_87 (gt_87 k u r n) j)) (kv_87 (gr_87 k u r n) j &+ kv_87 (gt_87 k u r n) j) =
  kv_87 (gh_87 k u r n) j.
proof.
move=> hj; rewrite /gh_87 /MLDSA87.PolyKVec.MakeHint MLDSA87.KArray.map2iE // MLDSA87.PolyKVec.polykvec_sub_iE //.
by rewrite MLDSA87.PolyKVec.polykvec_add_iE // /MLDSA87.PolyKVec.zerov MLDSA87.KArray.createiE.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

phoare hs1_w_65 (a : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_sub :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = a /\ Glob.mem = _m /\ UGhost.safe /\
      a + 6144 <= 18446744073709551616
      ==> (forall j, 0 <= j < 6 => vec_at Glob.mem a j = wz) /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 /=.
rewrite /okv /sepN hc ha hb h1 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
by move=> j hj; rewrite h5 // wsub_self.
qed.

phoare hs2_w_65 (a b : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_sub :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 6144 <= 18446744073709551616 /\ b + 6144 <= 18446744073709551616 /\ disjN a 6144 b 6144 /\
      (forall j, 0 <= j < 6 => vec_at _m a j = wz)
      ==> hsA Glob.mem a b 6 /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
move=> j hj; rewrite h5 // h4 //; congr.
by rewrite (vec_out _m mem b 6 a 6144 a 6144 j (fr2F _ _ _ _ hf)) //; move: h3; rewrite /disjN /#.
qed.

phoare hs3_w_65 (a b : int) (R : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_add :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 6144 <= 18446744073709551616 /\ b + 6144 <= 18446744073709551616 /\ disjN a 6144 b 6144 /\ vr _m a 6 R 0 8380416
      ==> hsB Glob.mem a b 6 R /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_add_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
move=> j hj; exists (vec_at _m a j); split; first by apply (vrP _ _ _ _ _ _ _ h4 hj).
rewrite h5 //; congr.
by rewrite (vec_out _m mem b 6 a 6144 a 6144 j (fr2F _ _ _ _ hf)) //; move: h3; rewrite /disjN /#.
qed.

phoare hs4_w_65 (h w v t : int) (R T : int -> poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_make_hint :
      to_uint v_h = h /\ to_uint v_v0 = w /\ to_uint v_v1 = v /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      h + 6144 <= 18446744073709551616 /\ w + 6144 <= 18446744073709551616 /\ v + 6144 <= 18446744073709551616 /\
      192 <= to_uint _sp /\ disjN h 6144 w 6144 /\ disjN h 6144 v 6144 /\ disjN (to_uint _sp - 192) 192 h 6144 /\
      disjN (to_uint _sp - 192) 192 w 6144 /\ disjN (to_uint _sp - 192) 192 v 6144 /\
      hsA _m w t 6 /\ hsB _m v t 6 R /\ vr _m t 6 T (-261887) 261887
      ==> vr Glob.mem h 6 (fun j => MLDSA65.poly_MakeHint (poly_zero &+ (&-) (T j)) (R j &+ T j)) 0 1 /\
          res = W64.of_int (vweight 6 (fun j => MLDSA65.poly_MakeHint (poly_zero &+ (&-) (T j)) (R j &+ T j))) /\
          fr2 _m Glob.mem h 6144 (to_uint _sp - 192) 192 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_h, v_v0, v_v1; elim* => h0 w0 v0; call (polyveck_make_hint_65 h0 w0 v0 _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hA hB hT /=.
have hh : forall j, 0 <= j < 6 =>
    hrp (vec_at _m (to_uint v_v0{hr}) j) (vec_at _m (to_uint v_v1{hr}) j) /\
    lifts_wpoly (vec_at _m (to_uint v_v0{hr}) j) = poly_zero &+ (&-) (T j) /\
    lifts_wpoly (vec_at _m (to_uint v_v1{hr}) j) = R j &+ T j.
+ move=> j hj; have [x [hx ->]] := hB j hj; rewrite (hA j hj).
  by apply hs_hrp => //; apply (vrP _ _ _ _ _ _ _ hT hj).
split; first by split; [rewrite /vpre1 /vinp /okv h1 h2 h3 h4 /= d1 d2 d3 d4 d5 | move=> j hj; have [] := hh j hj].
move=> _ r mem safe s [#] h5 -> hf -> -> /=; split.
+ by apply vrI => j hj /=; have [_ [e1 e2]] := hh j hj; have := h5 j hj; rewrite e1 e2.
split; last by move=> y hy hy2; apply hf; rewrite /vrg1 /outN /#.
by congr; apply vweight_eq => j hj /=; have [_ [-> ->]] := hh j hj.
qed.

(* one polynomial of the hint                                                 *)
lemma gh_e_65 k u r n j : 0 <= j < 6 =>
  MLDSA65.poly_MakeHint (poly_zero &+ (&-) (kv_65 (gt_65 k u r n) j)) (kv_65 (gr_65 k u r n) j &+ kv_65 (gt_65 k u r n) j) =
  kv_65 (gh_65 k u r n) j.
proof.
move=> hj; rewrite /gh_65 /MLDSA65.PolyKVec.MakeHint MLDSA65.KArray.map2iE // MLDSA65.PolyKVec.polykvec_sub_iE //.
by rewrite MLDSA65.PolyKVec.polykvec_add_iE // /MLDSA65.PolyKVec.zerov MLDSA65.KArray.createiE.
qed.
