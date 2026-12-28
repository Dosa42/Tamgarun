(*
UAGL ─ MldsaSignHint_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignHint_UAGL_Proof.ec ◇
║  kapsam ─ 15525 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  7d68c5212d2efa91848dacb7264970d69c6c5ce816116b5075baf579622860327991ec6198e7a4b87b3a8641a013ebaf7587a7e8485359d0768b982adaefeb0e
║
║  ef8822226fc37a004a09ff7f4f261cd80c27d7f84d977c6230e84affe484d382c2e96b4fb0ebca6721053e01f0020010f7034dfc38fb635d16c0a94742c61882
║  510360f992b96be700968df967b29913a5b47f5c041bde156df259a102202bae8ec8a6cc7aec3ca3f3d61ed0676e42db6d6421a8ffdd26c21b0a93082739276c
║  873066367ea1edd4b786249caa4a39fab3691ee5843ae20cc2caa179c6178e203ea9d7e0f68dd363ab96b8350eec2a809f7dca88e05618924215fe3b9f72792a
║  414ab71d254f3fd213be8a6b88e48cdd8b4622051e83d1d9c4f61bcc5bc9fb13ffd6e2becd67b3d3b12129afe4b5fd02f827a798c8516eddde27cb77eeb81318
║  42cc81de78374a0a6362d9a88fc1e8f94cc170d74d2bbd332a760f57444b94f724510a77b0e485ce5e27d96f707071d144f3474244c0ba22c58920e0204d649e
║  ddf19ff50792fb38c62284b0b5eb718f450c473c5810d26fc7bbf43ff23affc27cb2bb8c33ded78a978da6035096c57f3b3ed0fba5b045484c7e0a5993e3d2b5
║  268c4440683a737ca4e7b182e76fdc25484814eb3bf6d9cebe5fe82f7c2efad2e0aaea24b426df622094bc78f8875eeef860ddfeb62643300d28306e03b76daa
║  cce7bf2e04430b69c896d2daa891e89c5ac7e3a8d9fc0a61d24be8c86c816e67e47bbb58ac42ca9a9239951550f7b353c7c00c1f332081389d67e0901d8797fd
║  3290b396d4e7df212df0993ed16cb68f5462a614cc44ab24d481f36e7a6b4222a2c20a3c68344576ff934511e0515ca8fc18ac80be3bb14460c738a26fc29493
║  04d5293bd24b3ace012df53a9c290e6f90c019afb9197857007f4d7a0f7a5bfef2a1603137f8999e1d1d1d51d63a1da296652607ad1af93104216f8232e877a0
║  fb57dd4ce5fa69f5c037660f8b448b2c33d517e138a52c5ba1c6a82a3c41010ed3211d45dd030a026060da6c3f7e88fa951d83b1e2ebc5ad65f6468659ef6d47
║  de6e1e81467110bbb8c858aa4ddb8b52dc67ab989607c69dc69d4812cec1a4194527ff22ee8345f86017a08e839b2a1e77e264c5627ff32557d467d944634032
║  e8179fc7af1f1faca348e8da1936282d67dc9b9d1a015329fad5dd47a5d5ac9186c724e98c9df890af67655f9d898846454c9fdf3ace7e491627f915900b2744
║  1f9d10593444da1f39c07711783cedd519ba5e743477e241848bd20f6308f824ea56930f2565cfa87f87245c2de70674142f1e16b6033f7fe7a6c3d91bf68ce3
║  b3edc62963a85f5b9132e460af6d0d030c3b34188b75afd0ec8bd91164259e2527769dcab584faae510b532ab1f35e16eed62b84a3a1da4a20aa5969b737ae17
║  400f3154a225f2d34b343f9a4d01df304f540afd3c7a91e393b4943ba9eead889d2086ad45fc3b06624518c7cac24902e10963ace066e0a20e812698dfcb054d
║  abf429ba4d80e0ae76170afbb44702edec77abc69f04921b593286e60bbac2ca4d94c8c5c07648d6139b551d33d21741373a41932d2712089898d46dbeddcf31
║  9f0d756f247d0add314ed3d9ef5e824feab99e9e213158f0f08a9d87fde326323c5a00daa02873fb372d5ab1c0b9284300a154e1e58f2877b92f4acf2616053d
║  a556819f93635f1cb6cd3cb02a5e8f595f69e4faf39f37b56498dcf242984b4df38782955abd25de128cf98f21ccb0e9da604593d94a51d7c6e5f13703d8007c
║  56a37fdef177643fa214a4db46ec0b066b928bc8cc5f2e6393ca42927204d8a31b8339c5c315ec1337d79d452970ec4926cd5666270da85f431262912c1d3e91
║  fbad9f281728f04c1346f4c659afeabd7e54824b03cadf62c7424605e2519c88e58b1cdb5cd18f64216db58e41c8ef15764990b7764aa69a421f6a97ece418b9
║  63ffed079b6ddea5483d7cff90f5a78f106b09e821b70a7fae51f35d7b4a0609161fdae807a9ce67fa6b0dc69ac5df47ab2ca3bd3eaefa8d774023d3f337b11d
║  c0904878188dafb8c41d5202132629832fa12ae49e9241587d4c8c0a5ba7323a9d9c94a3df1c5e1da3ce60d08360022f1226baf4c8fe7dd76be2c73649e3fc5a
║  f3a4c39e49a830176b73314bdbcc05badf378ef1c20b0552d51f4c1a200cf109e23f31bf757befe9ad4ac34d16d91aece56f3130b1688de93c9ae59fc0ab98ed
║  810c9aaf7491cc828e498ac59671ff7e2de5c07985edd93d3ed58accb92f9d174371c6db904361e94cdb1bb6e59e29ab439040ababc9377e2cec5bf81cf7ac92
║  cf06621d82b352ff333faaeb459b017652b797cfb62d93a40da0fb9460a99e22e0e38fcdea50228e84d5b57649a1d809afaae5c151e8a0fdbb42814e615a8f5a
║  3a6e787d830be8a4badd6bf93183c75a45cd73a2e47f21385455c04f806f8a97d358b4503d4e5221745cdd97683e1b9840972556c5f614eb7f3aeb48d97db599
║  e603b62081c6f1d9a556e23a4dbcd02ac52a2d09dd888f623c652ea27037b69d05b891444d7e05c10b5ce0be23f15e0c78ff80efbfa5882a70b65f6ce20bddde
║  89cd88516dd62543c47fe5c0d677651f69290002b2e97a083465df7d1a1f08fabfe8552a76fd1886da2148692496b7e8eaf5230497d6ddf76ba6008aa255ec9a
║  45045b88930693299e4b8441f9398e8cf145f8f34150262cad37816e4312ff67ad46a0a041d6727183bc4875403de768b07b275fc054f43099507e919af86000
║  ace77a2c78463cbb20fb6beffbbb8cbbbaf0a8b2bd7bbd1807f8c4fa5fe0709a8439e2cc0391e046cc72bdd7974b865eabe4ea2f55b7aa4ee302f6072da1a1fb
║  00d97db775a6a104730613fe16e720dfab226d02491054a2b5db98db49acf78c0fc7af7a668c998fac4c0ceb0cbe1c6cbdaa77d31bcb71ed58b0081f3e2c8970
║  ab244be7806a4851ebfdb44903a49f6f0ab1c74337352ac469bfe28cc0ebfa8156aa161d6b74ed5fb060ff789ef97295f5d91b42fb5a562aea7a1c04c24d4792
║  8395577ccbedd515eb51c64ce309f963dca7c2144b62e5710b6c481ddc134aa75ad1ff4894999bffa6f98a5f45bd557271f66b7d069dc8d53ae732cac499b349
║  d48b4327e88c4aea7def494a5fa88362aeb4de95efd8e0af39cb4ad249c1957d05474d76ef003c0b0ff6b602268923f354dc375b0a893c846427505d37457213
║  9cadb97643e5b885e8c68d654eec8892fb6ab60ce55a7846719429f248da8e0557317b1c9cdf12f361bef6ba59529aa2dff2c57146eb82235dc706fc166c6992
║  a0a6a8225e4c775a83db935c9bbd7e4b56cef10c4d1a8a70bcdbf93dbabab6f29d705f015143a0c37dbeea0e53ffe32c0d43d0ee1d5e6bf3ee60ca09c48d2854
║  49d36c8a14bdb02e463a9d10aca563f24beb2dda5b2a3c38f85b103a98ac58c52976a5f8e5bb8e9f25422c4c1b15ad8643b1d3ee7c5ddc67485a0ec16919fece
║  e59512f8c4c3b24eb3a4157f342e3696e5de7bd317368dfed555b783a108ee6282ad2f26bcaf2ba6b964fbaa4e6f76369b443ce0e0d1a322228b2d48c44464f3
║  7f298d86cd3f98b6b4177e878f4c7fe1fc7cfcf66e12488522896bfee5787a7c878b28bc20689cdeb609900637c5853342e33e14b73794825586ef59a745b890
║  25ce9ed18c2f91f79f2c94ba89b8c10679fb52abc40c59a4f092791ee6b2569274549a52023eda35738fd26a93299a4a328d02e95e24aa4834d50d95753b0649
║  6bc6eadafe56e684feb50e3575ee279602dd3f3070efa4129cba92e52af878f07832269105671c5744f7adf50a5394b28ffa5806187bd84dddf38109fdf989b7
║  53e3bd480e0da0815685efc361e0b8a1ff6872088e9dd305a25c9da1e9ffc3a4a196b3ba63d1939670cc0405ec3d365e6072ad39bad8322c6a4ec8e69b3565bf
║  323698e9fe7e14dba1aa5f4b1acbd0396a739ba06c223163622dcccc5f6125676b1e84e8686c9e94c0a37ebb7c0803017c516522c93593c2e0856c9064300187
║  1d096a69c7e0398be80ce2e139c2d908ed145cc6dde055c3a653c8d81d46674feea253e53315c14da82cae6196fb69647734db49d289738b2220f7076926b9db
║  1b4826001880e8640e942c091dcaa1848447630f2cb38952d15e97bfb23ee5f107215a2ffd301110fb3f85bfeed95453a45eb215499bd1c2fa4c6d2cefc75ea1
║  0612fb6d93253c9d79947796c5b67511a277c3c161b2716932bd41f3666ab0501182faf27bdc07a6610d5c7378c9ee41c7521712ac91437016b66cda75b04106
║  823a88b3802c37b5727c0a1ef8016a67f754b1e2bea63a8c8ef2d2acad3b2c2658c45eff1474c7e165b7bf82e3d3329c377f8eccceaafa44fea6f32894d1265f
║  0f6ae06d111bcf7f77cfb0261878b53f84832ff5ec88e1dcf7cd4aad277f9924f294b5be5323855577e98e3f5183496a6eed2b825461ebb0dea6976d699bb510
║  837779866989258eadd1729467e2aacfe62f5d29565720c9c75faa3eea9b21fc71db0d5edf4a07279ab85049a8d8cb288c22e07fc9ebffa0b1044447bf1f23ba
║  f090f05fceae3ccd29995f72adbab015a3cfc5e903e8c2a80914e4e29bf72b89797bfb1edbf29fd6420d91dc98ca4cdea95a67eddbdce71a9c6e440b1fe5d942
║  34ecb1a430f5a63fce1639817509761d5b019dd5cf41c074e264559c90bbdab786b8608a6ebf8c58da0a1a7590d29cc6353a0a727e08156d771eeb8f0b009ad5
║  56e3e2d39c6161567cb5b74f356510cc92e7951d34a0ce31a29ea8de2220432825ebe7fe7b8490e939791b8edf42b57d7a7fc86593072dababa85afdbf61a11f
║  b136a402d47e948f00dd7f072894048bf43d080cde58451af0be0fa4fa64ff5a4f927e083f7f88badf42124f178e4b69cfdba813f981448fddfb14ff55ac008d
║  e55401c6dce512243f48eea89e8c0c87b24573e4722b1e7f3471d815617081b9158eb22107b0b013b2eb947755062abb9ef814d239fbcf6dc1d183de187f0881
║  6fae3124e3c55d0bf82ffdd68451ae745bdd8532768eb2a68ef463f48d4547804676a32b1438677e3c34c9fc47b7509e109301e629508da4ec339a15099d59b3
║  ff163f550b6b2e6e9f089ffe6283f12cb4fb6e37e2694a6db715f69e8b5ded515efdd5dea16430222f7673aa97c3577ec08414ab75454f395d8c289ca78327c2
║  a8973216cfb052b2b73c7dbb0de6d1bebaf964c0827ebf4daaac65e5302325ea91f6f53b29eb5ac8ef64f2df4c1b8320624975fa1fdb484ff3c244f29ba55518
║  1bdffd3d97285162bc1048d359587aeb8c45a7a3b60afe1774c4bea8507f853aae326551a8c18015242f10f6860b56542f95a4d591314b1439c2a9aca9514b5b
║  90b73c19855a94db0bbfa62f2e0321dda3caf1a58e4a95f753383209782135abaab32084166597a91795bb69fc1b1d74e7eafcf4934c3b9f7ae9a3dda17b94ec
║  9af127fa412f7e37993c8e88b85bf25b93cea1e1d0d187a68f098bf3aeff021f7c6b73eab88ef33537cc3c76bd3c946f16bce1cd42b47847135ff4672711565d
║  d5d68ea7e562f9ed8db567373ff6682620a3becf064c03a18b4a0a826c403c857446d2951559822f29703a1bc4adda35fb9945d0f088242052a52dd73b066e09
║  3d20bd5c7245ccd5cf0bc4f1b0834576fc131a4adb3c06ef256fc4b5fba4f9adb6fbf6fd62d305ef899c19f07efb0effc9b53ea625a7a692980ab9f7197c2d20
║  78ca9ccaecfe3987d95e4755c730f57cb453fcfabd0a008f80b687a770a295c922cf3fd2e499fda208ad4567a7843868d5ac89e46767ce31faecbb70c2ff8a7c
║  8e6a165c1d609800a9bce22505af06926ed08fbfe82c76d507cdae4f7e938c27255ba05d61e57554073aa8cfd6f82fdb153d394ee95cce0651fc016dbe5ce2d8
║  21c10fd0dacce8d3d162da7a241b4fa7b7a5fa2fb49e8af83bd885a1bd9606b6331046030f08c1dff2af2a6aa1797fe2ef02eba2192c13ee921f30b3d7134244
║  c08869a0d805392071d8ab6a3f62bc4536522a5035723601c642f64b0e492c75082138e13aaf0f46e43e0ed90dde0da1cd467b2ca817e7f2c221675ba7012f62
║  0b66cb725d986ded74000e2e56df0dc85860f2090c57c2251110f8819a9edbe84149f78e380f652233e2cff1ba4ff8c9874607ba6dcc23e52567e09a257502c0
║  83557bb710ca59c5f8f89ea3e8f2283c85245dc1c1da8d0c3264607abf41f39084168f75e7cf8b13f319dd38b9461369198cf114429662ae38d33d8eea1bde62
║  f42d34443617a72001a58b42811b5d2c096b4cdac4e2c01e90b97df00dc93600fe86358fe5a3c19ba7f4c2bb29442b55c33dead86761becdbbf68a09083a67f4
║  73b456aa69b3089feb66aceab998418165a387d05be911f76bb3c89cd1c8aa50b82eec1611df3c69034fba673bbff2e0b97516ce51cd407fcd77c06e44749f48
║  14316b8cd9e50b1d2c3895cddffc09646f7a9697a2a8bbc4ebf6061e2632737abbc3dc0c1d2d4a8991d2e4ebf7fd2526313551c8cb1f26314450a4b0bdc1e7fc
║  1e2b616c707586d7000000060e1a232e354048
╚═══ 1 ═══╝
*)
