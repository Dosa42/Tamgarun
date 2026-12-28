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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  89f744cd98c0f4301c7a3eb1f2acca79eab54f09ddb1eabf6d9ff500c12008715ad376a73ef36ea0892f454751cef8d6eff65bc48d2b4332ef9d60435eeab507
║
║  98db27fe29bc6669450a1c2a8cb8986daa28373db358d1812d22661399197a437a8f8ef94f7a26d78518b254d6bf1d70ce506dce848d27f7f20793da036b1b1d
║  7521539d175d593a221db01128fa1829d4789f3199ddc649cae952f48d97e10f1d0292695d81dd35275e1fe20f41400a62798f2c681c4da774a74abe6f0f265a
║  d701fb4111c08a5248dd4532b7b3668d87cc4d7f9402b84edafeef64fd818548641d642fae0e34b1ce5ad590b044be6f80fed57ffc6dcb2ee10a462bb67d65b3
║  ea51fdf63c07e274be180f0c33ad4d97fe10a902f6a8cc9dd91bfd4758b84bd6a80f192ac74fdcde7be1d2aabdc72e15de90c1ae38f3aeabb42ee849028215f7
║  90586c8665acf3e1b8689fa1b2a913219ae2d63992d5638df22cbc193805a792d489f86ed94e6f4ce939bc67a176c18e3c0db12b58c900cab7b576b8362b6b87
║  a51c07bd69e054d75bca99fdfbb337c0df916bc3fc9777cce73e2d760e7b0c454bec5b4c28fb1efa4cdff98492777c99959578035d41ae3e26a83e6a480cc997
║  3409eb6d13bd0dc9a29d2dcb6e44174836fd9dfc0ba7af3cc42e9b3395d1b186149ceac7423492550e785dbbab95063e5c4586bc2ae64c1c7ebada6063b0dc3c
║  a785df2a44df0a54c33917a670aa8eac5d844f543d8c35e3daf27c376a5694bc9b5c550f5a64a9fc0ff74584abcc770d291b9aae18ae0e056ecda193053639ed
║  d64afb53ecdec84eec242da9c3dbd100d2029cd89bf18bf7c95f1e5e833226776fa8052d75ef5e918b7d27c6dd6f803f037018845abd732900b40b5c62cd71d7
║  815c407f0511dcb70946e0a04221b285b1177c0c8bc69627ac1404185c9f87ae4b16243d91c19a082b146f9a58248b3a797e11b90ae1dd6a40483338783ca317
║  9e80556488a47039ebed9ad60f5bf759b93da624ebf9b42fa346bfb7d990c96f0f8b6aafcc7dcc3bb15c45132e20f978ef87ccc4b43cabfded059eb99eb45080
║  e92b22be43ac60ae202ba26ca290657f5176f4edf8ca87327387c55bec84bc8dc16903d2340954754dcd3b434bc59f97318a453387443dacf129a64aff97eb44
║  27150a0860d3a8a114d16c06dbf920c0f77e5af6fff5944e3ed4509171120e7cffefb9adfe287a73b04f8d557d36f78d7e2918891594e34309efabc3f3710f8e
║  c2216244616c35dac94a00dd2ef69251164c602b23d23b11c74c504f165edc24d34c78661a4760ef6c7b6c9cb9d67a8fb377a94d57598e6b5e7ae913caed22bc
║  21f6d7791b245812190bad8770c2c15cb6db5fa6cb803f30e371d7601ca4d06accbaed71ed7ff42bc4fe0abf3f023b4f27fef4e52fdd17fe38f942c7c15c32cd
║  b0b14f5ccc10c0c55264b280c6298a7b160af21be4f1174c00631908e7bc8e5dc44fc03eb7b1d584abb5f85945166eb7f0f1b0ec62f4cc72039b11ef1cda3f68
║  648328518f6bbbaca1b8661cf508b0f9363a1e885f4d3afb232299c65f79c00ad6ca64903c30696b8f2b3697c89e673e175f0820db2b8e0ab425f236f6bc9991
║  cc6f2dac2c808cf894ed0cd418adefbada3d124319a431557e5c34ccc6ce5cd00f0fcfd710bc5063f767606a2ff140244d69a9ee448125b89a078a2595e6206b
║  4f19ee174c09b56f3a6bb2aa6a6cd0a96db1aea1855d8836f6e36be6be34fdb9e8bf2d2857b4d022773982bfc8a33ef64710a8ad505bb430931cad7791238b3c
║  99844ce08bb7efa840e6851651205665580ed3687f96559a0f1c53286afb9ec0cee8990eedfb21440df2035e49c8b8dce2a58092e1b5c5c39d1972e513ca29b1
║  3649671474f931aaffa2aeb5187740b3c2d0ea8fa0f9f13e55c8bd1be0576d5d3537954e817d9b2afd923d4928f283bf50cd11f11467bc285602d30611b3f22f
║  ae700f0ac9cf5e37213969c8a860812e69ff659c2fe684c65a0f4b9dee24761fe47a6e9370af4e9e35165f0c46b159a2529c54e67664eefe4c9f90b885e987b0
║  e54a97f5ecdeb8519e4d41050a38ecae609fc6de6eb563c28c8abb025b0c20e2a451095f850f48f2886089cf582857add73c070ab983f6aef1a145d0099c3bbf
║  5e3e9789df3d8d96e5c0e280960748a545003d53171fbfcf20a09b1dfbf1a10634ea23023078378f9f1b746e831357baeac0d9c163b7a0d2fd3cc39e8ba4a973
║  b9adf9755a12fb8d985b11a703f354cfe94829b63de3649c1986fc99f8b2acbdf7b3cf8b719e2208c65c1b280a8d0bb6c3f743ae5c0942b2ba39827052c95206
║  3aa143bdbb5e454a921f837c7c13ac7bca2a4591e9bddc2be2d7440250dd471da2d85a426c0def6703a4feb802ada9b8fd780bd8f989ae5eb09059a86699b788
║  823043c8214484f34f6980e5f6bebc439223fec30a4e232cc926ce8c71bc8f79a0652528cb7c2866917d9577f1c99a3f3bfcc21ee1a3c5ee33760a88f131b935
║  26e681b291821d72543a00be180dabba786a3bfeb5db72c1975fad945a572cdb2c632dbd8cfc1abbbf4e38070266ec259c95cfb975a76edd4360310416f2b1a7
║  132b0183b3d9a71199e7c20217dc512f7866f84900ac19d74d59792fbe924792c8ab52143065adf0c9fb28693b27169908c59232964ed77ba4e7622dd04ca5f6
║  2002f0a092cb89fa42ace05e5b2f42ca7b812e6973457e6a8ba3ab1f5fd3733d31a1895e28d2fc6b62087618759acc5d6a8c9df05fa373e10e63e48af0f52075
║  0c0795693253f8d621965603cbf3337a826a54adace850e616ffce04e236ef221c3e99bdb2503663d7c8e645b9826a0543402a09a14844825c1515e351d7b9da
║  7669fd5ca5f8bf69e2f46dd722ca00215cd2162bdd72657dd9fa4bed9290044ff54a1ddeb70381f91e9345d2e5f1284cb331e5c70e5410d7fe74c73e8d759c0f
║  21189c08f657851ceeeb9e4c24e7294701ffd8e98aff80b722db2514cafddf1dc43a331869ea4468eb0c5e757e583ed9ce4e1c56e21751405bbb0254856c60c3
║  e5f3bc5c1a2db09979d80f23ef7c022040777a6b41d6ee1b4b9d52851a012eb2e7a48a66305ad2f937fd7e9dd3f2a8b1dc231c565570e63d8a71f8ddac7fe1fa
║  7a51741e29b5c56be0265980bccf2bf0d11f1b1a21783dfe59a9d96e2a2ce0b66b63703468841aaf4d5b5e7a568d704f7e53502864b0cccf555fe0cb9affbeaf
║  4c3e6d77c3867999976a9a77c174058142a72b461742ef35271b13d7f88899207a4da5bdd1a668a37b9fa3d1203fce49211326454bc344acc374fd62fa56f992
║  ebbaefbfff0d7af91a949f180bbfa8f3bbe0c0ab09c298714b34b60ce72f656e6d22a2daf2c4d016f06835a7f78324824ade6fb773b5815d7877965f13f8a7f6
║  c120f92d575e23dba067c9bcbbe170d3a82a34f324b3500d6be80d8bb8f2e4bcad320f5dc4f33a4dca0677e033af35fdebd21f04808a58b064f2e70bdf5efb32
║  51d1286a6c145e20df6c805ae378a78af4579abc85565ef90bb45fe54bb33f42195f1317cc27b53920a63e21dab1dba2715f08c20b02fb8355a5afc255aa1cad
║  500128f781c219b816908543f53496e49b31ab2e1d3f4f6476473fed9e5f2df3454c498ed6aab7eccc07b40a14c0046c4aa4124acb9eaf703eaa7cbc72e180d1
║  4de0c3df9c4f30ad641d21ba49e2e82212dc74a27aae9bec335119c5d556a236d88a9ff7d527b8c90042e9fe2fa3e9624dd4229811c4b0281928815c90fde02c
║  dffbdd269626ee55eba50b7efcb38eab9dac4654d2eeafca675e5a29aba202f306e71421e9bb2ff00c148c77750cbb5e47df7f83874d4ed0b5afdd9aed95cacd
║  478c88013045252656386796df04843fb14d31907459e4bb62a32aa51589031ffb5378f6377b37aa0cb156f9258e59d5323700e86a8ee03fe83e6c93a4415521
║  8f5c2fb1255320ac25753798a2da97b487d46afd3d413c69d15766a197924a8023844cb460160aa2fc41a1d39e5718536424d861368ad7a1df6dd333012b2525
║  a93f043ff11ccb52168755078092ecfc6ee8d781120923a69d16e479be217f969bc6062c72ba88d1721e462a7462f850636cfe36332cdb6d7e18291d1a0192dd
║  34cb2c6107161068b83593cc736800130b19dd46a4282c55261f5da67f391be2cbbdc868f2c4ce895be031fb027653d0b1960fa36cb6ddf7dde929ad72ed87a0
║  51bde3d03de690aa65db437018b39dffdf0fc49b16ee0a4ff5bb776b84a5bc2253b40b06a46cd8d50d66bf5d3b5a0cb45580f8f755dcb475a0944ed729739233
║  514c8b8c6bb67329d81f58cce45cf68863561c975e71460157a82656e049b499607f078622bc2217536678e41d061fd03230d7807088d28ffe36d5601cc819c7
║  4c3d91742ad8eee48b86ce07dc1978ec2096d010f129864c414d1cf57498f3fac61441637c8fff43eee034fe5c193ed02b65b3d67e7f44a69f6c69a194059a7c
║  69898a595dbc7fabe3b9a8d09cb5688334f1b0a3bb4fd2e46d44a0c9b4dd8a45e26e3eb6d39b9e4228f1b2717dd7c03d239a663fb5331d8636e387068b499337
║  131e132d268872035bbfb23d3ffbbbe0e67467a5b9ef52553f70d11e97496dfa00e4c29bf1489cd11c76e529cf1777aa3fb629393b836902660317a3c9187bb9
║  7090150cdc0ef189de5640bda3268d9fe17fd405802f4d8de238995da7767086b672339aef933e98865657a83be7df4ad5ccec8390a66dbb61217b04f7f46f12
║  20019918ae59f71f5c8e0aca9c0765379f22514dfbf8309bd4c7f2fc1fe2465ecd02353ea12be11b02ab2b20bebb4bbdb6c69872f3f1daa77a2977ebd30c42df
║  0605e7bc1231588aeb0f2113d3cbd6e6fd8498cdacfbc0f435edb6fd1e9d2162777593e01a9684043d2eb49435fb407ab0561cef8e740fbef6b2019b35faa268
║  14e7199d0b0565305125c296c8cb953eb6b1861b3a774fc1544687b3391d733924d3000d0917a1024257a9de7440084f6427dafbd3b749b20900839fc420403b
║  41be85ec1868b15db8ae716545cc9a3ea2e815eca81919ad82d6b4f320786faca738176e7f7a4a644f4554cb20549a7f48a09ac392d1f2276da0f998de9ac68c
║  c3f29a7aadf1713ef1fa1db9ca8508dfbd522d9409667d981b550ae6f4db4c885dd6cbe9e0fceb7e706e396f45ae9c367c2a2adfc6acbcf0a5b411b5ba91d196
║  9c3794292e7551a5fc90f19ec7e29df33ea89eefb1f6e677bf33c51e31fa0e348c7e90796ce683b5ad7277924cdf2ce7c7bcfc21295bbe07ed13cf125af7d063
║  e5f851f4df91472ad6d4f477607a3ca2a735a0b1e4cf7b75edb58c6ebab04ad8ae5af5eb7bf45e947cacad9e023ee5d371397ce99be3e198f146b7f2a8d00a3b
║  82e566edf118b8b2e6d5ffc03022c42285843a794594adcd486aae8ebf446266b0f5154fe85632596814d6a8f23513761af62860e1d7cb634ec8baf63f277b04
║  4d5ca0cfdcc6f65be76993417a5b7bae2594ae3dbed37476427f53e508a21796009b2aa664805a6efed4fea08b13b4b8b0bbb52c2d9c83ec9a044e9f6cfe06cc
║  418d2ce876a985eb25dc9b424b4a521718b4e2efda1616513e711abd6776e6febb35180a5b096b405d0c977463d169b79738dc312eaf454c98df0edd8a1895d1
║  68e882834c4c93e360cea5c32f5ec159f190a057799d95e2bf6669189ae2c0da08e36f5087eae412c3dae748b844d3ff7710f7edbed7ef1ff5b6285a0654ee1f
║  e4334578d644d7d0f62a0be7b8040c23bbf7dce63bb2a740092f51005ab7c5085234c45eb3fe7f6fbfd364ac420b899f0e440df3a85549bdc342b6504eb06664
║  e71f43f1f06248c83fe36f46dfaf26e7d3077d6b621a029ba628e9ba1290c7e57bcb076b80a6e069ea29490a5ec118f05760811fc79a716f9a4a9b9d60b559dc
║  03706d1cc01c5563c6f2c7c4af48de70f61615140d55dd137baf5ce5994ae9f06d8933df45cd12161207fbfbed2bd9df5bb89769718eaf7e47d06c16944b04ec
║  9b01c4007889fcd7d7e1f69c517de55fca1b24f83a22892dc3dd219146dc557ebcb59a090564edf5d540cebde3b3aab3407c9358d8608cc42b2f83c70240fe06
║  40e7c188a95ef24fe02cc9361d12f6dbdce3e9e9b03dd8de764af67ccf4751d5098c0b304feef3655fb1b97ce4f26067cf67e2e92b5c9c2150f3a024acaf98ac
║  04769bb119a5af263dcbf7e5af2bd5df9d1e3b018053d0df6906c9af5d9276d730aff5202a92465dc131917eccc64009cfd2c378b213815a1c16afefffc05900
║  498532251f65d7e65c1651c26d0ac126f6381a17247eb2cc7285a1a76478d0b930bee1cf040d1b10ea61bb1cc3391cb1b83197be4a1cdceedce031fa5bc4f577
║  427d666152c0c73b76fcfb31a15574e8d66a37bbc93279bc5871698e02774464d94ffd9d27218d70b30b5771e667fe568c5ddc56e5479e9bc5fc11c3f4c8e74e
║  4344b2e60032f0051240585bb3081d2a42597a7c8f9fa2d0dbf2151820526472779299c0c3c8f5fb12748184a8c3c60b3d276eadf80000000000000000000000
║  000000000000000000000004070d1a282f3135
╚═══ 1 ═══╝
*)
