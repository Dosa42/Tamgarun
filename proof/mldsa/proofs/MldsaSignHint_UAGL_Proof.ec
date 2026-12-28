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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c26f36ed2154f005c325765853f5c6bd910bf5aba2e662087350679afbea7b8628cbfdf6547e5e7c63bb508af11f7929cc2245938ede15ae2d9353b96a88950e
║
║  9c3a2d6ad329a8e622734a70b50ac1ff5eaca40d233b8e82e9b23f5bd484a42ad3cee43e12cc3532190ca323de931602659ae94eff36302317e84c5cf3de6966
║  3f529ca529374702e002e8d427b47b17291548740109b96aac37821dbd26712c02e21ce07618fea6e291120d457459655dbcff53962e3b50815ce3c1988052bc
║  a40f02839e440a80260a2da4bf75ef77b60034bde324a28cd6b7368c008e3391edf99f2e73de66a634689f14f4089a81430f00f909199bef65b6e7ec7b38d103
║  182ba7d101418e343c3ad96295a2423c64ce7a6d02cd951729bbd0c4ed076fa769cd894d3474f8d30a8b27dad17406311bf41f35c1356b666b5e1026c1b23557
║  50f100888c65cb300ed34ec43d85eac9f1d2c967bb7a38d2e2479b51264c9f61c716bf1beaf897c86020ac9b0d96a2f81f9075e98d31f01085513f41e3224e62
║  d35bec9cf34fce35aca760de752624d3052a69510111388377fb1de179241546a94aa403d7f86f0d45341945fa04d58c5fc2459ccc34da3917ded558a3e4c7da
║  35f46e727703492c65e3bfa80ab894157ee27d00863fbd59cdfcf5fc8b2b15d9b7a5f628974601e8886f6cbbc21320b680a5d9a8156d5c312ff054b35884d014
║  9752779609d44e601aa09915df7e73bf507ffa2909bb513536eb63d49f0e2560b94f88a69ef8b1ff08ae2ee623f1cc36afea4869dcfe4d3c470b5004dbb6c62e
║  01762af7b8e24eae5f5308a82cda28005e313ff37cd7f84174b147017565c73d66a8ae7be95accfdc9fd432e4d9266249da5fd7ae8a809d9e0d388f12a5fcaf1
║  f53c191ba19b3ce712ded8da3ed0f89dca93c87575cfbaadb332c05aa5c2a50166268f829d6befd590c7d21ea83e358dcf1c03b0ecec9865995228aab1c04f08
║  95b4b3fc6ce9943e48c2000ff6286285c1d078e9815037bc05a012d813f6cfe3daf4eb671835bd45701f770c2cc0899987bae9526e827bbf5e3a1897cc5d0960
║  9e56e2ae42ee99ae8a08bc53b535cb20bf829c58483735b129747b81a84564e584e34c526e146f5402c1d20a7f511c7d86dee74a74e42de619e6f08cb5f171d2
║  84da1e15160f2566b4c2a5f2aef1b885eb4aabc028669205eb2c5637e06af6c816a8340bc19c4ce99b040a6f288e7ca6514a29590c5e7286d8411a31c8d9b560
║  7d4177376c1abcdd6bb8a18f344cf1eee05c9fcc90c0df28eb75eaf4b44d94aa81d9b539d06ab9900eb102f781af7122b7e36a447b19476c05ccd03e5b8136e3
║  0c3b9c70b2ac4bc3dc062b325907b15826aa05b99e8917e0d3073d9ecedb78760a4cd25a8b1a7137078404cd4c9a19e5f58b6b469bc2b8c88aec3389148631ac
║  5e1b63cf77360474400c5a028c3d77c5a5e165efabc3cd84388cc167d381aec1edec901e7019071d66c8ac4af249820c84cb6657fdfde23832037388f18989aa
║  bada8590530d5d3f8f8df16c41a00f4e119e3612796c4ee9780d7a198a9e3fec7dadb400aa7419495f58c7423458d2e61a4e6bff5a8997e28ebc9da08340e0eb
║  d1c0e993aaae0f2cf63c570213268b3d7075b18c44052aab8597d732a8c9258a7eda4c11e33bce7582798560df95c46a112bc7414d024bf2b59ea6b2bef11de7
║  e571e4f2981730eb646a6b8fd8331ffddaf06628cc98dc843816dd384e3e6479edc800c427d1ee6dd53abc60fad36dbe7c558ce34018aa29d655cbbe6c9b4c73
║  c5b2d7e614de935e2d74eb0a160d68d03ef81b68ee8db75ec972c4f36546272b1d4b9700030c028943ddbbb8f5e4945a26ce5a8b8587817bc2cc217c9f6c2df1
║  b3ae34b4b90cd8df188007b76fc3fbea3d4e8ffe3e66a5e79fb49f0fa9de0c123b989be91c14079dfe1d27b1bc47c65abacacb3f8805bdef14f5e562df0f3c21
║  a9b33d567da2369e2723520e8172c00ad82b6b100a5b2ffe5818b56ee993d9fe37dbc5ce7e17ad482379228728ad992c67b7224ba857d16034c5e20331f81b1a
║  6f6b172d2013dd606b3ed81fb9b07bf14448bf74c2e002db84b69d4ffefecc0ea9ff42b8c60ef29d04460f23a4b5195fa9487d238b4de78deae54e24d32e923f
║  d2493ed2e9296d13a217008479b4775a02d2409c5f23af479176c9b1d5cec7adde5ccdfac42f2930f456e4223341f68cceb1e9efab9970519fdb930f0cf22fb7
║  b91180c4bec96036ae55905eb7a0211d60d5cbfe3f42d136feaff4925c1350997d28f4e090c79cfe97ef5195d91e88357a8b5a229d9dd978704825ab04b18113
║  e230184af3dc4d104b4d991dc078a2747888ba3a1c264737b1cc496a26dfd9e49af36e926256b34bea43e1693daffb7b6ae0cb21f6ae426bdb163edb08543f5e
║  38ad2af0e7889e66c35c2087b680e632e4c7849f559b5970f4755a5d9d3d56ce5afaa5a46dca2f96fdb2926696278e3e95c0d40a1bbc35475d56e2ef95f4c9f6
║  20f752ded48c547f3dcf2f38dae9f3706e825106bb5aa2484104778f8f14e3ec891a0adcda31ead2967415d6851d33e0bed134db2eb4451145a2b53f23a20eab
║  39e1bfb81bc84a691cad7e61adf9d6250f1711b88cc829dc9086e6db7c937c48631d666ef9b53cbcf9f4652ecb48e616a78b650563d675b07dde7e40d8bb330a
║  5de7a9917f2400201332cb9c4cf89cd9ebe6ba706ae9b2ca42766b88cc3b17c6857d0e2d17a3622951fc6bdabc5dacec0b8f9269952cf06e375d2f5c560bfbfa
║  7ac8ab32389923de50394e82918336f704a5d72adee8375f31210cf1db0bb16b610674da3f6a4471c9b21e82cdb133951cd1d2374574d83d13fff0762e7da5ee
║  9d934186ba7d51ca01602deb2900ad2640e9411d23a8060322b13f1d5dacb89476f05203f1f79feeaa3c66f5fa25f5545cd33e96526a235b1e7b25d8b5b5480a
║  a775e0c00b5b0d755f6e84ee434430301d9b95e4688a60419a6f4b17b3e5bb3d361779ec5949781dd91e08653473bbb641b4139ca776fda17a782d4523b3cad9
║  f5e39ea686a48b1b4362d84645556d89434f074d74d563c6a1693161b70ed1cc24cccaab1ca600d821aab7e6dde9b63fc6698d1134bea0a7c4beba219f012eaf
║  b7af7748ffe011cb4618ccefc3c8bdaf1e5d183d8bafb27c010a4aa54a87c5bcef7fefbf38d3b9cf7f168408788b1c0bb53ba73877969a6f4e0238d40fcaf44d
║  9f5a683a5da00a32f7d4eaa72745c3a43361b0c1513f9d5f6f469b8481c3853018894beca936dbee7060c7903791c1ad1093112d61287adf366f9401292955be
║  378ab7f97e9f7f64fc249c098a9a6abb7dabb2f6707795583256a2b4bd9d94699e619257cbef923c8c40ea728f0852da0f02047edaa8cf9ea384fa683991a3b0
║  30fd3ce26446e7ce74cdd26c5546face667aa8517cb15a13a7eddc44ac83cc90384ae31c49d91977cac0ff3d801f94825ebbb5296e86107692fbad1b2e62d9ff
║  a586dcedbe5bca9317678a612d1ca35cf380eb621855b53095e22325bebc8370071d64889423db12eb1bcfaaef5e90ca771d97dd4a9393ba9b1371755898acab
║  44fdcbada810d61a7e30fcbc32a42aa228255ef418b0f9e5cab3850a7894bab718d0903958ff65a68ef0d0c802a4f4f0aec6fdde5758c743b5d3db9c764d8c26
║  7f73e8c415392086ca566b641228158c865c8570195bdfd92f9b630bcbf54d85623de5aeccded60c435e810b3b826111f9760b8d9c901d06f957e7ccc41d3efe
║  1ea4889c372449e96c2dcb5df5911cb240c301874b4ddbd023fd190dd7f52a9b6a90c2f00330d836ba40e938293136b8093f4db23637252b13edf86ca68fdbfe
║  21bd794bd54f30741045d82002aa1d10e687f59fbcc3b577ae73dd17696dc2eb681f3c4da91feaf78e3912ca489296f5419d837757c069d5d71f1b053fae2219
║  d979b126006ed14a4031418ae473ed07c68726db0facd6f10814db694824a6fac672b5ee9ff2f14e17e8328299c016bce52351764d5ed40ab01ea5c2a9f48fd4
║  0445bb1711014690b1793999c397d86117811e90a267e943f4f6a8b5b462586a63e181b4fe6b37755189f6da9ef9858119e0ae709940ddac0890d5dc3badf9a5
║  ff77ff933329604325b766bf8dde05f5d96484228c9f17bfab57090c6399d8e8c419f6f8dc69fcd918ea663aa9f842feeceaf3854f06049dcbc9aed022360492
║  4c5e0816dd628c94cb402a91a82acb7c707c4570159a26dfbfb861cecad9c981d8bae45abeca92d25edfef93a08f93489f9e45ade9581dae6424166a9a8d1276
║  4ea3dfa064ff42a2af02890b86698021b577acf78f4f20964fdb41614043c985d48b0acf41d3fdf61542ba4987dcf70355f41e0dad3eac69db9f1ccff2d7f031
║  9a36dadd6238340498ba134a176667ae8144e61640ce3b8805c96333d68c578b0c7459d1a804b38929d4356135dde575ecdba4cb54aa53217827501df8b56c46
║  82509f163ca3f64cd7fe1ba3ec64c4ee267a6ca25c8fb1ca07484247a85a0f85ab6db3022c1ae5bda75b6c541f8b2b934889b4861bf50b2fb5ed6f0ac4ca24ef
║  63342b07daeb3d87fa232dc568e071dc800a8f2768b026ecef01fa3df0751349c8148960e6730c69d76ef753f3d8860e0557e45552c4c98b4b19092a9b89f673
║  410ca9084cbbb8dc8c800d0cea6aa1ac6d59670d602562f1874c9db82eefc5774a91157ef9fe0ba445e307d9eb166f87023a4d93608a98aa1d45e9968dbdb0ee
║  754d23f810f9902d642c76e764b4c4ae7ee39f97649943d38297597b6ce4f9fafe95fd9b49ea5307282f4f6aa8fd4b770583c93111e5359fc75dccb7124305c2
║  46fd78d1593d9b30dadf0bcb40eb0f1aa202d73b5a2fb01c12a552a1d498afe31fd8505388ac887708449d6a59e76b98e62d40214ac5c3db9c26095a8dfd75c7
║  d5123284845e49081b9d91b9f06066657721a6a9f1b111b6d53f5f4c4933fd5a2d084061f4d4f9a584f30ddd2bedb17c0ffba9e1f2f51ab4e7e2c4716545cdf4
║  5d9af2b88ccc459a4a1e2befd23ff743f5e6c827725c4ad2befdbd8e95f33841bb8a46ca68efbc1756acdfa340cbdf606c70be5d14ca5846b57ae2e66fb72336
║  0a9d17d7b59fda44389e3d9b8f905b0a226e3c39d554bfda9ae66d12889dd4396da2f64b6ce2bb8bf3d980bf2d3f6b9d13db122d414f5ef26108e7cf1c2901e8
║  24623de3252c62eb8bd7fbc9726276ee9d5e9460ee23778a4822dc741fe2f15c66e697d53672875b41e9ef86331a9238342fef3f3621ded87bda350877a4167e
║  ead2271ac34ea935ed8da1ce3bec0fa6fa05b6dfe5328bf7a8ae49176c2a18bff93fff5df25042c779495a64f7cce3240738241a7ed7741737e8bc9b93541ff2
║  bb45cf2e6ebbbc15db5e05e0fa2a872b8f2f8ae4739f680052477dfc27ec27b5bfe08c165bcfe62e7c4642f921619853f341987ac4804f6f25cff6564cf1b878
║  58f6d539092e0c795becfe7af3f931c46e295e011b12bbccd03e542cfba07e9c90719dcebf73211cc127cbdb8e2187eda8bb214416a802eb27422efa3f0d4257
║  b4f5ed9e59857bf9c9b541493fca6e4bae6a24885493bff94ee9545a02833bdec8514c91ef0f845b8f9425dde797a3e7313344b20799b4f3faa5758ece612528
║  706db77c048849e3177e6da629e9b23d358c4a76b3b549b02818de4c398293efb75ffef35d3aa8100453f449bef3f54291bb2ebbdbbe0e6aa21ad165e48fed16
║  07346cc02efa8e4cb83750e96dce63152ca8d820c167ba1e1f590a89ad230b8a19e679470ce03d3f387c6263a5750683d9f81b3f1b88c8d82107c19d47bd975f
║  b36eb3c7a40c372893a406192189dabe81b1ca51d45c93cf7095fe8369b36ca4cde0fedc6ece74433bafb674bb3c9f3beecc876588cf927b283f8ded9c392aa0
║  bafef885bce249ccd3f18d898880ebd4a9cffe344c4f60f14246c4dee2d7199f0f25d0e059b1d63fdea42bae381c7dc7b2db9f196227181d4a586590e97a1b7c
║  a43d761ace5634692458e3e95f7ec8a20437adcff8c2475ece381801c4e9f5c282c2aee80ed558b76036191c3e22efaad7fd54a2036db5d5345f6be17a99d0cf
║  6072cfbddba45dbdc2f0d34ad0d245b8ab530bed9d833e73761a542d508986f393cb0a7e7e84dae8b0172481476157e62282f1671b02cdd13a40109182a70e50
║  c648e1e55ae5bc4fafb5df55c47340cf60699c75e9464e06a2c086a7ec61d1e56eaa12e9d14c38006412249a0dc0dea3059cef05ff3838578eab346c67cdbe7b
║  ae1102dab951cb00590e6d88d8f91a8b9be0531878ada3481e75d8fdd5dc973e2bd72b3ffb3609a9a5d0066d10ea6b4c68f35d249cfeecb619a81f28b20e72f4
║  f9f35a1209b9ddb7bb5a9dc591931ef5a6d71fa0516f7af9b2318a1f2b77ba5b7433b9981120e1469581ca68939dbd7f12722fa6be957afac17184c0caed0d48
║  19405a76adcd47707799aeb4d6e2ef139cbacef92629527191c0d9ed0a4b4e7f94a8abef0c223b3c57a0a8b5cff5fa13213b5e66cbd3f45eb6bed4dbe2eb0000
║  0000000000000000000000060f141c242f373e
╚═══ 1 ═══╝
*)
