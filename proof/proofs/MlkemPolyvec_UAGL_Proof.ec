(*
UAGL ─ MlkemPolyvec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_polyvec_ntt, _invntt, _reduce, _add, _basemul_acc for a vector of k
   polynomials, k a run-time argument.  MlkemVecSpec_UAGL_Proof.ec restates the
   results with the vector operators of Spec/VecMat.ec.

   polyvec_ntt_h, polyvec_invntt_h, polyvec_reduce_h, polyvec_add_h
                            the polynomial result for each of the k polynomials
   polyvec_basemul_acc_h    r = sum_i basemul a_i b_i * 2^-16, |r[j]| <= 1664, k <= 11
   dot_hat_h                basemul_acc; poly_tomont:  r = sum_i basemul a_i b_i
   dot_inv_h                basemul_acc; poly_invntt:  r = invntt (sum_i basemul a_i b_i)
   dot_ring_h               polyvec_ntt a; polyvec_ntt b; dot_inv:  r = sum_i a_i &* b_i *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256.
require import NttTree.
from Spec require import GFq Rq NttRing.
(*---*) import Zq.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof MlkemMul_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Loops that apply one polynomial function to every element in place         *)

op Pntt (old new : wpoly) = liftw new = ntt (liftw old) /\ cbnd new 1664.
op Pinv (old new : wpoly) =
  liftw new = scale (invntt (liftw old)) (incoeff 65536) /\ cbnd new 3328.
op Pred (old new : wpoly) = new = Array256.map reduce_coef old.

hoare polyvec_ntt_h (_v _k : W64.t) (_m : global_mem_t) (B : int) :
  UMlkem.f_mlkem_polyvec_ntt :
    v_v = _v /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\ to_uint _v + 1024 * to_uint _k <= W64.modulus /\
    0 <= B /\ B + 6 * 3329 < 65536 /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) B)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       Pntt (vec_at _m (to_uint _v) j) (vec_at Glob.mem (to_uint _v) j)) /\
    frameN _m Glob.mem (to_uint _v) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_v = _v /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _v + 1024 * to_uint _k <= 18446744073709551616 /\
       0 <= B /\ B + 6 * 3329 < 65536 /\
       (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) B) /\
       0 <= to_uint v_i <= to_uint _k /\
       vinv Pntt (to_uint _v) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (uagl_poly_ntt_h (coefs_at Glob.mem (to_uint v_p)) v_p Glob.mem B).
  auto => /> &hr hsafe hk hv hB0 hB hb hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 e2] := lea_poly _v v_i{hr} (to_uint _k) hv _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  rewrite e2 e1 ei hc.
  split; first by do! split; [smt() | apply hb; smt() | smt() | smt()].
  move=> _ _ _ _ mem safe hl hbn hfr hsf; split; first by smt().
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hv hB0 hB hb; split; first by rewrite vinv0; smt(W64.to_uint_cmp).
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

hoare polyvec_invntt_h (_v _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_invntt :
    v_v = _v /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\ to_uint _v + 1024 * to_uint _k <= W64.modulus /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) 32767)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       Pinv (vec_at _m (to_uint _v) j) (vec_at Glob.mem (to_uint _v) j)) /\
    frameN _m Glob.mem (to_uint _v) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_v = _v /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _v + 1024 * to_uint _k <= 18446744073709551616 /\
       (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _v) j) 32767) /\
       0 <= to_uint v_i <= to_uint _k /\
       vinv Pinv (to_uint _v) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (uagl_poly_invntt_spec_h (coefs_at Glob.mem (to_uint v_p)) v_p Glob.mem).
  auto => /> &hr hsafe hk hv hb hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 e2] := lea_poly _v v_i{hr} (to_uint _k) hv _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  rewrite e2 e1 ei hc.
  split; first by do! split; [smt() | apply hb; smt() | smt() | smt()].
  move=> _ _ _ _ mem safe hl hbn hfr hsf; split; first by smt().
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hv hb; split; first by rewrite vinv0; smt(W64.to_uint_cmp).
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

hoare polyvec_reduce_h (_v _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_reduce :
    v_v = _v /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\ to_uint _v + 1024 * to_uint _k <= W64.modulus
    ==>
    (forall j, 0 <= j < to_uint _k =>
       Pred (vec_at _m (to_uint _v) j) (vec_at Glob.mem (to_uint _v) j)) /\
    frameN _m Glob.mem (to_uint _v) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_v = _v /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _v + 1024 * to_uint _k <= 18446744073709551616 /\
       0 <= to_uint v_i <= to_uint _k /\
       vinv Pred (to_uint _v) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_reduce_h (coefs_at Glob.mem (to_uint v_p)) v_p Glob.mem).
  auto => /> &hr hsafe hk hv hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 e2] := lea_poly _v v_i{hr} (to_uint _k) hv _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  rewrite e2 e1 ei hc.
  split; first by smt().
  move=> _ _ _ mem safe hl hfr hsf; split; first by smt().
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hv; split; first by rewrite vinv0; smt(W64.to_uint_cmp).
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_polyvec_add: one loop over the 256 k coefficients                    *)

op [opaque] ainv (r a b k : int) (m0 m : global_mem_t) (n : int) =
     sepN r a (1024 * k) /\ sepN r b (1024 * k) /\ frameN m0 m r (1024 * k)
  /\ (forall j, 0 <= j < n => cf m r j = cf m0 a j + cf m0 b j)
  /\ (forall j, n <= j < 256 * k => cf m a j = cf m0 a j /\ cf m b j = cf m0 b j).

lemma ainv0 r a b k m0 :
  sepN r a (1024 * k) => sepN r b (1024 * k) => ainv r a b k m0 m0 0.
proof. by move=> h1 h2; rewrite /ainv /frameN /#. qed.

lemma ainv_rd r a b k m0 m n :
  ainv r a b k m0 m n => 0 <= n < 256 * k =>
  loadW32 m (a + 4 * n) = cf m0 a n /\ loadW32 m (b + 4 * n) = cf m0 b n.
proof. by rewrite /ainv => [#] _ _ _ _ h hn; have := h n _; smt(). qed.

lemma ainvS r a b k m0 m n :
  ainv r a b k m0 m n => 0 <= n < 256 * k =>
  ainv r a b k m0 (storeW32 m (r + 4 * n) (cf m0 a n + cf m0 b n)) (n + 1).
proof.
rewrite /ainv => [#] h1 h2 hf h3 h4 hn; do! split => //.
+ by move=> x hx; rewrite get_storeW32E hf //; smt().
+ move=> j hj; rewrite (cf_store _ r r k n j) 1..3:/# /=.
  by case: (j = n) => [->> // | hne]; apply h3; smt().
move=> j hj; rewrite (cf_store _ r a k n j) // 1:/# (cf_store _ r b k n j) // 1:/#.
by smt().
qed.

lemma ainv_end r a b k m0 m :
  0 <= k => ainv r a b k m0 m (256 * k) =>
     (forall i, 0 <= i < k =>
        vec_at m r i = Array256.map2 W32.(+) (vec_at m0 a i) (vec_at m0 b i))
  /\ frameN m0 m r (1024 * k).
proof.
rewrite /ainv => hk [#] _ _ hf h _; split => // i hi.
apply Array256.tP => j hj; rewrite Array256.map2iE // !cf_vec //.
by apply h; smt().
qed.

hoare polyvec_add_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_add :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 * to_uint _k <= W64.modulus /\
    to_uint _a + 1024 * to_uint _k <= W64.modulus /\
    to_uint _b + 1024 * to_uint _k <= W64.modulus /\
    sepN (to_uint _r) (to_uint _a) (1024 * to_uint _k) /\
    sepN (to_uint _r) (to_uint _b) (1024 * to_uint _k)
    ==>
    (forall i, 0 <= i < to_uint _k =>
       vec_at Glob.mem (to_uint _r) i
       = Array256.map2 W32.(+) (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i)) /\
    frameN _m Glob.mem (to_uint _r) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ UGhost.safe /\
       to_uint _r + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _b + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint v_n = 256 * to_uint _k /\ 0 <= to_uint v_i <= 256 * to_uint _k /\
       ainv (to_uint _r) (to_uint _a) (to_uint _b) (to_uint _k) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hb hn hi0 hi1 hinv hlt.
  have h0 := W64.to_uint_cmp _r; have h1 := W64.to_uint_cmp _a; have h2 := W64.to_uint_cmp _b.
  have hi: to_uint v_i{hr} < 256 * to_uint _k by move: hlt; rewrite ltv //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have adr: forall p, to_uint p + 1024 * to_uint _k <= 18446744073709551616 =>
              u_addr32 p v_i{hr} = to_uint p + 4 * to_uint v_i{hr}.
  + move=> p hp; have hp0 := W64.to_uint_cmp p.
    have es: to_uint (v_i{hr} `<<<` 2) = 4 * to_uint v_i{hr}.
    + by rewrite W64.to_uint_shl //= pmod_small; smt().
    by rewrite /u_addr32 W64.to_uintD_small es //=; smt().
  have [ea eb] := ainv_rd _ _ _ _ _ _ _ hinv _; 1: smt().
  rewrite !adr // ea eb trunc_addW ei.
  by have h := ainvS _ _ _ _ _ _ _ hinv _; smt().
auto => /> &hr hsafe hr ha hb h1 h2.
have h0 := W64.to_uint_cmp _r; have hk0 := W64.to_uint_cmp _k.
have e: to_uint (u_mul (W64.of_int 256) _k) = 256 * to_uint _k.
+ by rewrite /u_mul W64.to_uintM_small /=; smt().
rewrite e /=; split; first by rewrite ainv0 //= /#.
move=> mem safe i hn hsf hi0 hi1 hinv.
have ei: to_uint i = 256 * to_uint _k by move: hn; rewrite ltv ?e //; smt().
move: hinv; rewrite ei => hinv; have [h hf] := ainv_end _ _ _ _ _ _ _ hinv; 1: smt().
by split => // j hj0 hj1; apply h.
qed.

(* ------------------------------------------------------------------------- *)
(* Sums of k polynomials, in the shape of the specification's ntt_dotp        *)

op dotk (k : int) (f : int -> poly) : poly =
  foldr (fun (i : int) (a : poly) => f i &+ a) Rq.zero (iota_ 0 k).

lemma foldr_padd (f : int -> poly) (s : int list) (z : poly) :
  foldr (fun (i : int) (a : poly) => f i &+ a) z s
  = foldr (fun (i : int) (a : poly) => f i &+ a) Rq.zero s &+ z.
proof.
elim: s => [|x s ih] /=; first by rewrite RqRing.add0r.
by rewrite ih RqRing.addrA.
qed.

lemma dotk0 f : dotk 0 f = Rq.zero.
proof. by rewrite /dotk iota0. qed.

lemma dotkS f k : 0 <= k => dotk (k + 1) f = dotk k f &+ f k.
proof.
move=> hk; rewrite /dotk iotaSr // -cats1 foldr_cat /=.
by rewrite foldr_padd (RqRing.addrC (f k)) RqRing.add0r.
qed.

lemma eq_dotk f g k : (forall i, 0 <= i < k => f i = g i) => dotk k f = dotk k g.
proof.
move=> h; case: (0 <= k) => hk; last by rewrite /dotk !iota0 1,2:/#.
have H: forall n, 0 <= n => n <= k => dotk n f = dotk n g.
+ elim/intind; first by rewrite !dotk0.
  by move=> n hn ih hnk; rewrite !dotkS // ih 1:/# h 1:/#.
by apply H.
qed.

lemma scaleDp (p q : poly) (c : coeff) : scale (p &+ q) c = scale p c &+ scale q c.
proof.
apply Array256.tP => i hi.
by rewrite /scale /(&+) !Array256.map2iE //= !mapiE //= Array256.map2iE //= ZqRing.mulrDl.
qed.

lemma reduce_lift (A : wpoly) : liftw (Array256.map reduce_coef A) = liftw A.
proof.
apply Array256.tP => i hi; rewrite !liftwE // mapiE //= reduce_coef_sint.
by apply incoeff_cong; apply barrett_cong.
qed.

lemma reduce_bnd (A : wpoly) : cbnd A 74902 => cbnd (Array256.map reduce_coef A) 1664.
proof.
move=> hA i hi; rewrite mapiE //= reduce_coef_sint.
by have := barrett_bnd (W32.to_sint A.[i]) _; have := hA i hi; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_polyvec_basemul_acc                                                  *)

op prodk (m : global_mem_t) (a b i : int) : poly =
  basemul (liftw (vec_at m a i)) (liftw (vec_at m b i)).

hoare polyvec_basemul_acc_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_basemul_acc :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    1 <= to_uint _k <= 11 /\ to_uint _r + 1024 <= W64.modulus /\
    to_uint _a + 1024 * to_uint _k <= W64.modulus /\
    to_uint _b + 1024 * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) (1024 * to_uint _k) /\
    disjN (to_uint _r) 1024 (to_uint _b) (1024 * to_uint _k) /\
    (forall i, 0 <= i < to_uint _k =>
       bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = scale (dotk (to_uint _k) (prodk _m (to_uint _a) (to_uint _b))) (incoeff 169) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 1664 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
ecall (poly_reduce_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
while (v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ UGhost.safe /\
       1 <= to_uint _k <= 11 /\ to_uint _r + 1024 <= 18446744073709551616 /\
       to_uint _a + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _b + 1024 * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) (1024 * to_uint _k) /\
       disjN (to_uint _r) 1024 (to_uint _b) (1024 * to_uint _k) /\
       (forall i, 0 <= i < to_uint _k =>
          bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i)) /\
       1 <= to_uint v_i <= to_uint _k /\
       liftw (coefs_at Glob.mem (to_uint _r))
         = scale (dotk (to_uint v_i) (prodk _m (to_uint _a) (to_uint _b))) (incoeff 169) /\
       cbnd (coefs_at Glob.mem (to_uint _r)) (6656 * to_uint v_i) /\
       frame32 _m Glob.mem (to_uint _r)).
- wp; ecall (uagl_poly_basemul_h (coefs_at Glob.mem (to_uint v_pa)) (coefs_at Glob.mem (to_uint v_pb))
               (coefs_at Glob.mem (to_uint v_r)) v_r v_pa v_pb (W64.of_int 1) Glob.mem).
  auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok hi0 hi1 hl hbn hfr hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [e1 ea] := lea_poly _a v_i{hr} (to_uint _k) ha _; 1: smt().
  have [_ eb] := lea_poly _b v_i{hr} (to_uint _k) hb _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have ca: coefs_at Glob.mem{hr} (to_uint _a + 1024 * to_uint v_i{hr})
           = vec_at _m (to_uint _a) (to_uint v_i{hr}).
  + by apply (vec_frameN _ _ (to_uint _r) 1024 _ (to_uint _k)) => //; smt().
  have cb: coefs_at Glob.mem{hr} (to_uint _b + 1024 * to_uint v_i{hr})
           = vec_at _m (to_uint _b) (to_uint v_i{hr}).
  + by apply (vec_frameN _ _ (to_uint _r) 1024 _ (to_uint _k)) => //; smt().
  rewrite ea eb e1 ei ca cb.
  split.
  + do! split; [smt() | smt() | smt() | smt() | by apply hok; smt() | | smt() | smt()
                | smt() | smt()].
    by move=> _ i h0 h1; have := hbn i _; smt().
  move=> _ _ _ _ _ _ _ _ mem safe hl2 hb2 hfr2 _; split; first by smt().
  have n1: W64.one <> W64.zero by rewrite W64.to_uint_eq.
  rewrite hl2 /bmspec n1 /= hl dotkS 1:/# scaleDp; split; first by [].
  split; last by apply (frame32_trans _ Glob.mem{hr}).
  move=> i h; have := hb2 i h; have := hbn i h; rewrite /acc_val n1 /=; smt().
wp; ecall (uagl_poly_basemul_h (coefs_at Glob.mem (to_uint v_a)) (coefs_at Glob.mem (to_uint v_b))
             (coefs_at Glob.mem (to_uint v_r)) v_r v_a v_b W64.zero Glob.mem).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok.
split; first by have := hok 0 _; smt().
move=> _ _ _ _ _ _ m1 s1 hl1 hb1 hf1 _; split.
+ by rewrite hl1 /bmspec /= -{1}(add0z 1) dotkS // dotk0 RqRing.add0r.
move=> m2 s2 i hn _ hi0 hi1 hl2 hb2 hf2 m3 s3 hC hf3 _.
have ei: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
rewrite hC reduce_lift hl2 ei; split; first by [].
split; last by apply (frame32_trans _ m2).
by apply reduce_bnd => j hj; have := hb2 j hj; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Termination, for every input                                               *)

lemma polyvec_ntt_ll : islossless UMlkem.f_mlkem_polyvec_ntt.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call uagl_poly_ntt_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_invntt_ll : islossless UMlkem.f_mlkem_polyvec_invntt.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call uagl_poly_invntt_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_reduce_ll : islossless UMlkem.f_mlkem_polyvec_reduce.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_reduce_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_add_ll : islossless UMlkem.f_mlkem_polyvec_add.
proof.
proc; while true (to_sint v_n - to_sint v_i); last by auto; smt().
by move=> z; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_basemul_acc_ll : islossless UMlkem.f_mlkem_polyvec_basemul_acc.
proof.
proc; call poly_reduce_ll; while true (to_sint v_k - to_sint v_i); last first.
+ by wp; call uagl_poly_basemul_ll; auto; smt().
by move=> z; wp; call uagl_poly_basemul_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

(* ------------------------------------------------------------------------- *)
(* The call sequences of the K-PKE functions                                  *)

module UVec = {
  (* key generation: one row of A^ o s^ *)
  proc dot_hat (v_r v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_basemul_acc(v_r, v_a, v_b, v_k);
    UMlkem.f_mlkem_poly_tomont(v_r);
  }
  (* encryption and decryption: invntt of an inner product *)
  proc dot_inv (v_r v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_basemul_acc(v_r, v_a, v_b, v_k);
    UMlkem.f_mlkem_poly_invntt(v_r);
  }
  (* inner product of two vectors given in the normal domain *)
  proc dot_ring (v_r v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_ntt(v_a, v_k);
    UMlkem.f_mlkem_polyvec_ntt(v_b, v_k);
    dot_inv(v_r, v_a, v_b, v_k);
  }
}.

lemma tomont_lift (A : wpoly) :
  liftw (Array256.map tomont_coef A) = scale (liftw A) (incoeff 65536).
proof.
apply Array256.tP => i hi; rewrite liftwE // mapiE //= tomont_coef_sint /scale mapiE //= liftwE //.
by rewrite -incoeffM; apply incoeff_cong; apply tomont_cong.
qed.

lemma tomont_bnd (A : wpoly) : cbnd A 1664 => cbnd (Array256.map tomont_coef A) 3328.
proof.
move=> hA i hi; rewrite mapiE //= tomont_coef_sint.
by have := mont_int_bnd (W32.to_sint A.[i] * 1353) _; have := hA i hi; smt().
qed.

lemma scale_cancel (p : poly) : scale (scale p (incoeff 169)) (incoeff 65536) = p.
proof. by rewrite scaleM ZqRing.mulrC r_rinv scale1. qed.

lemma invntt_dotk k f : 0 <= k => invntt (dotk k f) = dotk k (fun i => invntt (f i)).
proof.
elim/intind: k => [|k hk ih]; first by rewrite !dotk0 invnttzero.
by rewrite !dotkS // add_comm_invntt ih.
qed.

pred acc_pre (r a b k : W64.t) (m : global_mem_t) =
     1 <= to_uint k <= 11 /\ to_uint r + 1024 <= W64.modulus
  /\ to_uint a + 1024 * to_uint k <= W64.modulus /\ to_uint b + 1024 * to_uint k <= W64.modulus
  /\ disjN (to_uint r) 1024 (to_uint a) (1024 * to_uint k)
  /\ disjN (to_uint r) 1024 (to_uint b) (1024 * to_uint k).

hoare dot_hat_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UVec.dot_hat :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    acc_pre _r _a _b _k _m /\
    (forall i, 0 <= i < to_uint _k => bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = dotk (to_uint _k) (prodk _m (to_uint _a) (to_uint _b)) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
ecall (poly_tomont_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
ecall (polyvec_basemul_acc_h v_r v_a v_b v_k Glob.mem).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok m1 s1 hl hb1 hf1 _ m2 s2 hC hf2 _.
rewrite hC tomont_lift hl scale_cancel /=; split; first by apply tomont_bnd.
by apply (frame32_trans _ m1).
qed.

hoare dot_inv_h (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UVec.dot_inv :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    acc_pre _r _a _b _k _m /\
    (forall i, 0 <= i < to_uint _k => bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = invntt (dotk (to_uint _k) (prodk _m (to_uint _a) (to_uint _b))) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
ecall (uagl_poly_invntt_spec_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
ecall (polyvec_basemul_acc_h v_r v_a v_b v_k Glob.mem).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hok m1 s1 hl hb1 hf1 _.
split; first by move=> i hi; have := hb1 i hi; smt().
move=> _ m2 s2 hl2 hb2 hf2 _.
rewrite hl2 hl invntt_scale scale_cancel /=; split.
+ by move=> i hi; have := hb2 i hi; smt().
by apply (frame32_trans _ m1).
qed.

hoare dot_ring_h (_r _a _b _k : W64.t) (_m : global_mem_t) (Ba Bb : int) :
  UVec.dot_ring :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    acc_pre _r _a _b _k _m /\
    disjN (to_uint _a) (1024 * to_uint _k) (to_uint _b) (1024 * to_uint _k) /\
    0 <= Ba /\ Ba + 6 * 3329 < 65536 /\ 0 <= Bb /\ Bb + 6 * 3329 < 65536 /\
    (forall i, 0 <= i < to_uint _k => cbnd (vec_at _m (to_uint _a) i) Ba) /\
    (forall i, 0 <= i < to_uint _k => cbnd (vec_at _m (to_uint _b) i) Bb)
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = dotk (to_uint _k) (fun i => liftw (vec_at _m (to_uint _a) i) &* liftw (vec_at _m (to_uint _b) i)) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    (forall x, !(to_uint _r <= x < to_uint _r + 1024) =>
               !(to_uint _a <= x < to_uint _a + 1024 * to_uint _k) =>
               !(to_uint _b <= x < to_uint _b + 1024 * to_uint _k) => Glob.mem.[x] = _m.[x]) /\
    UGhost.safe.
proof.
proc.
ecall (dot_inv_h v_r v_a v_b v_k Glob.mem).
ecall (polyvec_ntt_h v_b v_k Glob.mem Bb).
ecall (polyvec_ntt_h v_a v_k Glob.mem Ba).
auto => /> &hr hsafe hk0 hk1 hr ha hb hda hdb hd hA0 hA1 hB0 hB1 hA hB.
split; first by smt().
move=> _ m1 s1 h1 hf1 _.
have eB: forall i, 0 <= i < to_uint _k => vec_at m1 (to_uint _b) i = vec_at _m (to_uint _b) i.
+ by move=> i hi; apply (vec_frameN _ _ (to_uint _a) (1024 * to_uint _k) _ (to_uint _k)) => //; smt().
split; first by move=> i hi0 hi1; rewrite eB //; apply hB.
move=> _ m2 s2 h2 hf2 _.
have eA: forall i, 0 <= i < to_uint _k => vec_at m2 (to_uint _a) i = vec_at m1 (to_uint _a) i.
+ by move=> i hi; apply (vec_frameN _ _ (to_uint _b) (1024 * to_uint _k) _ (to_uint _k)) => //; smt().
split.
+ move=> i hi0 hi1; apply (bok_bnd _ _ 1664 1664) => //.
  + by rewrite eA //; have [_ ->] := h1 i _.
  by have [_ ->] := h2 i _.
move=> _ _ _ _ _ _ _ _ m3 s3 hl3 hb3 hf3 _; split; last first.
+ by move=> x hx1 hx2 hx3; rewrite hf3 // hf2 // hf1.
rewrite hl3 invntt_dotk 1:/#; apply eq_dotk => i hi /=.
have [e1 _] := h1 i hi; have [e2 _] := h2 i hi.
by rewrite /prodk eA // e1 e2 eB // -mul_comm_ntt invnttK.
qed.

lemma dot_hat_ll : islossless UVec.dot_hat.
proof. by proc; call poly_tomont_ll; call polyvec_basemul_acc_ll; auto. qed.

lemma dot_inv_ll : islossless UVec.dot_inv.
proof. by proc; call uagl_poly_invntt_ll; call polyvec_basemul_acc_ll; auto. qed.

lemma dot_ring_ll : islossless UVec.dot_ring.
proof. by proc; call dot_inv_ll; call polyvec_ntt_ll; call polyvec_ntt_ll; auto. qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemPolyvec_UAGL_Proof.ec ◇
║  kapsam ─ 24823 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8ccaf2f9b2a19dc20656a63f7a06a6eac1059f2370902741328815b69ed791a3122d408320ee272b6ce298e0ed5512754d4b3a2c9aae354b5ba82ff4e428f202
║
║  38ead6ef2a24ce0dd4947e7381695dbb2fe24e395988ad5ae4d4f4246dff1e0dc9a1fab48c1ac5de9bb9a9e62aa3356231b242288ab152f19ee39d491cbad288
║  7c6471c16fe0f153dcbc9375554f1e7b9cd46867eac3062d3b8fd1dfa6f806a41482e9bcd9abcee8037a1b7c20104fda78ed5bf7c804980fe306b8414184e01e
║  2c318f07aadaebc1af393ad91ce22331b5c39118fee6edb2c8668318a65e4f07173fd52940228b2d5faca67d51057dd903c906993d447712edae67e9d5489c49
║  1898313879123d798658f894f89a46864d98bfe848789705bd57baeb5ec593e7c7143fbc429e4364dcf9e8aaf69eca1bb2895fd19bcb01b32fdcde5b3f968c39
║  95852a0d7db63e8d6647e9b645fdb9b4ded918c7d6c32c030cb70f30755cb7887f7dfc3a8048a8164a4e98ad47cc39442213c393fe87e1bb2ea001cf86359355
║  cfad1c3e19b9f3a59fa0e0e07a7556b5f7c90727310dbceaa1148de6eedc688187c205f9862b114376fe54854345cad07e3e0e2539d8fa2ece1a31c43089b374
║  877f3fccf96524fc38a2d33d4d8dcd7353466667b399a1d335522e93d5ec6c95fb5b90de4380db45f0311573156d216dec10b2f5c503afe43b4a5b7e1ec27b4a
║  0201fff4668a65a3a4c91078484284f9f9379c5582c3bcf1cb7756470050114486323f128e7624d795b453128297d7d06ed16ecb272793191e3a6c8ed85e6b41
║  1f9781e08b3961e092ffaea6364244449db7da07659a78c60343693c6eec0257118026ca348cb47d06a4d400ce319f7916881ea938d92b874a41a44892be9846
║  effc91e32f932f959e6e46840edf17c780b049f3c7787a8aae3c2bb4fb6f0b8913c967b9fa1c5160e5f913e49a5d05eab026fe77a4c7430c48958881ca6322a7
║  76533283cf6d37212d57ec10eb3e32809e9c37c76f601056df9f62ab3eb4bd6c9e90b42b98fe21792d3de6faf9daa30906bf6328ce67885322b14935d2c1fb3b
║  5c280709d01424a55202da2fd04dd002b6f4faf608f5add53a4ff9358ef5e5e6f4a71c547401f32314e1a8b154198becff91a28fe601fbc4f3b910085f2b40ac
║  359d289b8d2d41858c3e1e8ce2402d1e2ad44223351653f7bb0bf483e0f22bd1ccfd14e256d537db49060a83ba045399a3cf1d1399e9e27080cb48d8b3449179
║  bee518caaf3c8083aca64b85aae98dd8dcfb5b1a3933a1a64f92caa6136e3f3263909f79d7713d22f9aee812ef41938c8a40f26f7e5ed41f6dec135db7cc2cd8
║  00882f760b4ef04c10f48a9bb09e94acf02f8a4aaaba9a29d0ce777fbdf840c42077ad358c56e980e375fbf218311b89c5fb60c7b62b4ebc2dad4a376db723ac
║  dae66ee5f4cd8ca88a1132ea66c2cf992dc6aacca1f59380e9564ccaa3e5bba5d20a6b989e1f6bc8e088e85b3e25386067949a29c914a4567a0bd4d9ce035283
║  b2812f53a6ac3fa484b4dff1f0c3ac2138e9e58b975d6592b5a4ab1bd60881ea93cf8be2ba429473e8cd8dfb0684965482101010a950af4e20a96aa37f26dcbe
║  874d8347b210162984e1c67b78cf3d9e0727d52bb3b59bb9c6b32119f07495b2005cb07044ed0021c8783039066f0fc8c40e8a5cc1942bd238df5a6d70c07fbd
║  6139c778c97b1f30f60efcaa42d463c8ef66dd9cd08c674290e0de78054e5590cfd4746761329ff6ebde1e989b9c7ccb5b8f885d56e54332cd3d08e3a142e99c
║  df64c0a9bff88df33c121ce5bd6a551ba6f76915cd206501aba4aae919be66ec0ef2963f8cad3d8fda051d3e7221a38ab1f625f3a1eefb64be86dc1e7c1b4f53
║  bc601cabb30edaa868f5baf736b446d349da48e12f4e90207e5bb3077f3e805712a7a4c594770c6e61747f56de21c66c7ca9988485416517da8ae57cca4ee59f
║  f63abcc47f200ccccb0ea341b36705c994fc36870fa3631c3975669685544588c26396b6753d97a5622f98490ffb612ca73805f510a0ee3ba75256a12c31ef0f
║  3b819da2af85bd78a15299a99ef8aa6604d2abfbd371ae698cdaea3090278061ec7fc56e470c2b3d8db2b0a1f61222f7cc5af940e7287e36399dc53e679e4f71
║  76fc842d1f76c1ca009a10f8ba860de1694bb1634e431ae57e9360475f8d7e5de6a85df5a11eb0d10f3bb5757065c0c25d28e69aaa450391e8a5fd000f6b3535
║  9beb646b1fb96ba9fffa9ca9aa1b621cd97a9d62e2a34096ff8d2f3f13081134e4c22242c50088bad0fc01c1759c4e7ca2eaad33c402628cc4e5d6b209946c4f
║  7dab4de41d0ea93bb2a3a2720bbfb97b96e45454da8e5410985f90d8ac9a094a58bfd10f477e9915aff3add05a23e4bf973fcd5516c11e5ebcf1740d54d1598c
║  4712621d1d349afc838815bc30da311d2fb930fba9d1a5cb3127fd81957bf9f2018397ac3a42fc1a6c4ea57f731039617fa5ad5d52d9a33125e0c4f5fc5d525c
║  4696476f9430c0e39c158faa999e1ab81b06ddf17156e5ee6e2d502f36f4d065f2153813e81cdb411df2a65d3a83a2862a4885aece7dd45f084e5a1b990c6a9e
║  4ca19973dcf46a88749645a167d889941ddee0101d5031d59448579e30cac886925d1352f77b540976789b82717d75dbefe4b89985fc7c6963cc39eef0b5f79b
║  88a902ae5c1097e43963d2f20a0cea88b020d509a081a085e2d0361ac07731aa5ba1f2bfeba24bfc2b53b78ef73fec1bce50c04e7dfa28c3689db65d443c17ef
║  e2e9b8ba44e840df9cc99ae6d16f483df05dd99175a0238e49baddda66c65f33f233b065a6fb33bbb40fdb7ee763a7914c02907fd92123f159df30d618339f39
║  84b49206ea2fed9918d5fcf6f9433ef0f4f3083002bf43dd1644c5b57214213a9830b3f344a970ed962c27efdc350aa3e4a9dac4febf7e7992a244bf9c7f5fd6
║  e1c4e30269f47adcf37aceb16d9367e6ac6b232c954f64e0f3d14117d21863bca3c36f65a1015b7eb76e341adb52ce6b20a77b2ada11534269aa986c0e57c962
║  e18088243eae6419661676866e552c7aee0d6ea641a648a2c4f93b92f85626d54efed7d7a59364313d454291af4a73cff3428020c2b23bca293567752550fa33
║  30c8b925dac976fa92255804835b1d6c3e761ead41ae26c57d4409cdea41063a7c3cfe3a2d50cafac24439de8b83aa2894ccc60a1ca8bbc012a23d6588d466f9
║  3cb21c1ed303adaa19b042439aced237c514fa2e971ad12ec9842fca71e9a35bc7f6fd5b0bbddf3e73b9722f5b874959de1a719c108cfa9dc5e4ac63b202e44b
║  d7fe41550b5ffc0d149982d7338df9ca0a0342fc331c8937d85d466464bafa255f9d14e9afd3d8740e1677395849fb39d00d9cc84d0f3b3c019e2e1583bd0c89
║  f87aab9ca9503780dad1d8cec4f583e04df29753becd22d291bc3c672176c17b1f612314ab37597a2f99bd712f5e4e4a1a4241dabee97d1c5b820d3f0fb8b435
║  e4c9030ea8c38aaa5db9a1df189d86153380f7349fc1a2070afebe16f45e6168adaa04ccb8013889f7109c9aa2577d9ec46cba022ab34cae0130d865fe679b7f
║  a4d1370781d6e16c3fe952b53b097556fc8636d54124628f90a456fea569dffbc1fec09545cd80990f61087170975bf642ad1e7bf12be9803357dcf37fdfead9
║  a384851528033fa402ddf332de6586bff6ae9393d74f7761f867b9611770842d0baa3a2538e31cee12ef8f03dd5f2c2860ed0314738ed24ed519a5dc79a8a5ef
║  bac7814f76d662ded210877c7fbd63c59a79544910cddeeea3466ee34eab34309b646c06109a607970d69daa18c5c58ff29a5a8838a0d9aaf72ab1c9fa113fed
║  10bcad58ac9f2351513413bb893587da7c62e01b3c4d8442be95dc09a612fe1e8911e4968137d429302dfb93f705666ec1eaed4c79fb6ea577a6fb9bb5b725a7
║  1968165d480a668c31d3233c09b20a456507e418795226c6af06d5028dcf0fbc61d6d2e42d6afaca18208cecaaa689b15ee0f5faa1fa5ce2ca0be15347fd4421
║  db7f71d1f0e2da62a8ebbdcc14a430a503291214d94a196c20b57dcca9649c1c0f4258859ccc28c347c52e5b08a04ee72dd1d62a2487c32d545b7bb89125812d
║  8d274e1103192cc62f35ab99c17e4e3c001af1e29bf94245e266469cb7279bdc3a719d62ebc4820dabbf7fb145eaf27ab539a8f1c3b8735f8598296aec4b3b43
║  1470c963292d58f6a7007ef114b1c6440c9cf24865cc8e87e6a4bf9c57994f3a4e5acc58e2e8cb4b4990f7ca7ddf0b85e42fca1b68de88e7d7a40b07d2f6ccff
║  79e683bf308237f9b5bbc8b0c69cd9197634648a3469bff0d5a4de165d7f88244bb1c2b7e89be433a12ebc990f617bb7a77717515b0d575cf488e55e8ddf240f
║  25aebb185090f6dc046b9296ec69f36a184d74b4a823fb8aa68abba4732d96c2ca4d64ee1484ee66cf161dabe2e4c85fbef4f02328c7a64ddf1fbc6d402337b7
║  e1ac302fe179dbcf14a20010ab84e167d33d80e1c96191f2efe97c64dc1d59ffc518c0afd116c9444aa6d97acd5caa2988c37da0a77418445b7c8075725e9455
║  21c4b16567cd6f3af37ce9c506353d0e5f05c5a201ac5a0a0ea52efbf7bd16058642cf4df7c6434ee692a31bb9dffd8c8e11324057fae7afefadfd6bbfcfc539
║  4abe29132bff58d93c1d0e00463d3121f51a70cad30c22af826600c617f8f066c608eae4193ddf61960408c90dbee65fbed3933bf2ee3da53521505608010b26
║  e2e4e416ffdc606454284fa6aa7b6dcf5fbe16c7be5465533595c9c48a82885ba5c9efe1779c71b037fd6b46332fe3cdd480016c58fe0d4cb5235f50b081ec5e
║  b8753ef1ebc9459d1d3e73935d14508d52618572955201b2f36289f963bdd2d7da7204ddc34d735c16ab74c573a2caa48846c6fc03226c516fd9c1fcc71e2b12
║  6b2c1a0a74d863fa83681e82072aaf737db83a0483d5efb5c79551b09d9f7e2a25ff9c4e098dd04b98ae4868e6d742a2dbe917cb4ba6801d55c7e70c67500930
║  33da7e7af868dacdc44bb6b3de2eddace9636d537f27a21672c49b5689b88451aed9ee29f0fb500da3c08785a7d199b37e8c249c881477aed3c65bbe61de6371
║  7d8d7f719eb20948361481ea8e5f631bbe47308f02c2f10c59e47716284232840d452a4a2f24230d5b75787c04b91d22c836f67e230e198483345634cce69047
║  83db9fe925e5f6a9ccf53be47c90f9923c4d7817f552cde5b2225b7965c9ccb8ff1a8501a94956299e2dc99d53de274f277f06697361975a73d69129bc5b41f8
║  7e7fc9113f7183c866b10b44ecc51dd3a5eca21031e898103ba97dd1a5c1c3a46dd06bf40285defdde8ac6e37ea15495880e5a2f4b7fed62345950a6656457bf
║  9ec49fcad2eb3eafb2d03343e81a38e6407a543f362546e765c944411740fe243346397fb99663cd3101380dae0d27bff6a8e03ec2055b4ef2790a18775f7816
║  4649887bf05e4081627c976895c156e0abff3269ed5a43206da7abecd0622c1e3dd6c92fb5f02469aa33cf064d1d1f3119c1f84dc8fa470cf93668b477119d5e
║  fc99df6850508fd5b0f4909173c9a1d50f301a0f5a9d8fd1244a897503b5144c147390b6909232711ecabc20fc1fb6dba4786c162c2e088e1ee1a1ee0a186de9
║  a0435e613939da4053370d1f05f66be6bfcd9d5288efc2af4b11050e10d7123e97da56856fe338fb52c59951f3dbaec016e9a6a8f7d41fb9dd715f40c85efd2b
║  013b150071ab5b93eb366404ecf6a51c2d545887a384bb336157e893095b5bdcb180f7f3b4f3ed43750d06b0ad3f88bb94ff3714aaf70c51a8672860cb88da1b
║  6b1f276366197c0deb0de1a4f3c374eecbc687b88b39b03d139a193d54e1805140abb7e8d344a47a87a665f785739794ab8a1e8c75606be33672f78524a6e2bf
║  f38a63cbc9957cfc695b04e4b0cc955e42d922e28c1c81cd23e8c1a241bef2dcef72a4f6fc834bfe6b35f0536261dffef6a88016a38882fab23fb59468b1e785
║  c28ad332a63661c0a883634e75f42485cb5f50530d63f581c2d1cdbd879fa5ec3ebee5bea9e31d598350a073999fc72f8010934ef9f663125966f35525fee628
║  b862c2fca5f8b5c04604716383bc35914876429413b05fef69fb2923893a40b1885709ac459f398b78eb69a81b208a98b4242679f146b87fc882e0ba2bde988e
║  99f832851dda53cd3614d7800dddc09640d9cd87f191536ea933c0e5def4ab0df64cc8c3335fa23922dbc260dcc68a7c13a98319463968f409d2315ef543d708
║  2dd96ea53cfbbbdc94c8a308b47fa5f20fd9adaec3b9eedbedafd6b243beefa5cf157d946c21ec24bdaa5173eea113809f4bf24b1ec2c00c185e56558bb65667
║  0bf7b75e8d65db7d5c8d71c9d29fc0062368aecac00bd672cb43f084e2cbb566d76e6c9d2f68a39515f9bb326cdf374caa4cc45b7a3c32103f80157d8bcd6320
║  0911335dabb0c6e0fb0c1c419caab0103d52878a9199cedae2f0249ea3132f3eacc3d1e1e9f491a11421274673758199c3206d7da1a700000000000000000000
║  0000000000000000000000090f1a1d26283136
╚═══ 1 ═══╝
*)
