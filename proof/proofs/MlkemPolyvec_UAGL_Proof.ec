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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  be3c64709e0255b79a6d43fd2fd453222045419094a0af01ee014bf4dd0e0781ad3c3afb571fb2b1af8fa38efa98610420b0371b8662a2007cf926cf0e7c9906
║
║  667f573d13e608f0f2a97e7cdac5b62875e3805f207a5d7ed01b3aaa159046ec38582223f510bf2cd2bf2a5b10a8e72b76eccc1b6d74185c39acca689d48de8a
║  ff93ab347fc1a2a7d42b7f4e53f9f339dc7987a3da9d53497ac03aa29111248aa55cc6f33fd969926f0f15c53d1d7317a5581f700df809cbbfb705bf67075a3e
║  4f81a3f620995f96389b637cfddd52aad452f873f0a13d6beb1c50b1e3ae814330e08ea77a22f0c86490b9f191ab0e52cf07a2101f1ef28a7916d5302f9df0fa
║  05f276fc23c0083d648673e5a8fa24a5663b7e4c185b38a8865484b10136d0fab22d89e347287e11c82e378ed6464aca16a3a6dbd7275074031aa26be53eec39
║  259f144617db64df49bd8cbe40685c44a722c0971abee48a4d0246e7b371dca5cb202ddfb6e3eec31f3bb2665c7ec4666b09713c47d5a00440fcf80ef1e01a4d
║  38c7014e7a9edf8ea63e0878cb9011280bdfd2866148f66763d7f0cbb71285a41175c0a8572c0438abd90188a33e50b06414f5a62b2dd8cbbf4969d28753d218
║  dd2bbf14b7d9a367b00157670288ef1c8420a7e5212d6840d9198b418e36b31f6b61fd5668e430d53ba4e31dd8a53e9a64f69fc0c2bf54224c8079bd1ccae5e7
║  731ef0686d8de910a68fffc2fd05b3ad0f1fbe3554f9165fd495ce320e1fd7d6fa7a70960e398b3a02acdf78d6696d5e797b62f513741cb8ba27b42d6dd87dfa
║  88953e02f7981b71ce43a0f22bb18ca73ef64c5d58b1e8c4b806742c34046c42f387b423f33cba80d9bcd712a9ec2f801fe86b869f8ab8e8a8735ed7cefdb5d0
║  7a85c62f382a534e47b8a7ba63343c272acd9480a7cb1d7ea67cf00fba235f72d0337206b6b76641f6b91556232b64fd16472f69d59264d0382fa845b8656238
║  56e500c125d46c8fb087f5c580bec0edbf0bfed406d4a51b843055a42a37100fcf69c0e546803bce9840e9a6301b8741c2c8a1ad41fae0a20ec29e01de51ee3a
║  c99e2a9df5b3e05d5280184c346115eda80b24e84f0d1565b6ecde5ff84c17e3bd621ab01122767a0f1a249b11bbafabea28d35ee21203cdc349b48a13d2737d
║  88bf2b059f6fcacb8b580e044f5390dc18d3dfbb401425c8c7be628d8335e038ea07555dd96e77fbb280b7ee454f532de16e2ce928b0c6c0f4cece50a58ef59b
║  772a8ab5d66855d2e350720e1bf1530685173c67f90f8375cbf223439e99a376287e9282a4c88a6bc744bdda9a05ab1a394f968217478174c5e8ef020f7520c6
║  0e6e81fd0fe2759aee4411f71f6a2ed14f3a1f2176c3acff452d7283fb020abc18c4971e47fa2de570a9939739967c449ac2c51dad032c471245fe8c145b45eb
║  edc72e70b69bfb85077d606b93d9e2199077beeef892666d94bdc9737be5490fbf85ae9c8359e80385a5198c4786a33334043916cd9f30181b396d7b30e822f9
║  c6aa7986f1acc1648ace01cfba905b2028d7dd8a0931bbcdb7f774d2ce33c3bb68dc3c044a512e6f8720302941535485928b194f967e9d1d42e8355d3e91e1cf
║  fbcf548c670512c18679d66a67eb40488ea7de8709a53eda379ea7627b72cf1c53093990e5d9f42c9d25db749d4f0d5928d6caf268c08d62c24dc2f9d700f84d
║  89ee377d24a13bed3447b2c4c1a2e92912c4fd0d8741ce7d6457177c73539fe467eac1c626789f1314a871976cf091ae048122f4ac84e335d6b705999d80635a
║  9294d3cd998ea89fd6f00035f7caef08fe1210630346c1980cc47132d919acb648b2758b479072cd7e8841e5b56354219c330eb108c6466fc047643f7faafad3
║  2fd4ffdd03bd2b989cff202b8feec4b33a50289a520730d8abaa12794b4e36c64ce3134e74174253032e5b089c9fe3057134118b6ec012104a6009bd3f48644b
║  98d7074dbd3197a8fbb3fca4ba5de28daa0eeeb95d3589c174aa4c129994d482085327501296c0c80644fad335c8fa7933880d616769c48186ecb6b3ac0ed4b6
║  6fe9a5d5b557f0017bb5da3c89fd12600129f937b22a9e07c53b6ec3ecfa0c29206567b69a7884a9b5e111ad0e8e61e3eba2949e129936882dd19219da6b4d4e
║  ce761f81d077ea624804057bd3f538f2d767b5449b05deda1414995191c81739e16f7245db3289d7aca29fa0546142cf749fcc76476b7d5fd4f3a6ffdb8e1e09
║  39f970c28385a12874546279895b5bdc29368a2ceab4f46ebdd33a0d70e10965b4c2d8cfade53ed47103ccd2fa589ff4580c9161ed6bb624b66db52055691625
║  0da95c36c1bf1b494dceb45a7f659d9c7ffe0f4ab114e9a2bb0ddb6ed1050e8662d2114feab2fd22967fb20f72419d7be665c2b5157226bb837823d7b1313501
║  1adb09ae5af34b1cdd5a479d4159e4e017743edae5fd04e574bf84f43e835c077d33761adb05fbdd8713b0608580ac30c89f95f71ee62d33566deafe2d0b6209
║  fdb86b02abc89b1a74bee5ff434585c70f1835c01d13947f5864d89569d9850ab950b351b323f9c89dc3b03f61b3bc65792d19014a15993f311a864cea61df3b
║  fd49c087873f9a3c6580301ea4f2e88824cca378a206595ae15f3dcc5e6ea213b7c3cf3de5232158a0ed29aef5e2a4323c34261de63d16e89f0af52d5097e058
║  f21d594a057dd732e9781915839c3d858b9a90939df0eaaf3d30ba5a13fa7b03a3b698c0bd1d5c550001435da377c636f357f93bc8f1867aa932da09551983ab
║  b2ed8d54ce4df42fbf8828adc1ae54b9e493d1312f29e2a5e95e93bbac447a47781d9befcbfa980de09ff116e12d13b507e0fa30e9fe308809ef5b3c048c4e38
║  bd11027315f1ca55135bd7f5bb5f9fa5673af0c988bf00433be6303c72710820ccd2856a395e42b28a92e33b126e78d637df925abe5c2ba4da006e1d3f7fea4d
║  7ab9d1fca86523feafc7c8a45d0c6f89f3909318d2339b2bd30974d1e97f2e3c0366dae9d0131a01d79afbcaacfc2a8fe1abac9d0c567bc341e9a886d0d94b7e
║  69b2c35003b1488c4bfe3f2320451201e207d62e057a4d224d172919ebd9d625b0bb1c70a31592b6342e42d1830e4ac9ab57b9c238aa1df37d40b418b40797f7
║  360238517c094d7a7cf9eb36485afa3a7c0ea23bc73a7acd47b655022f9ef6fe8aba14269b8cab478c4c4884ed41fa01401ba2d0da8eb6c665195f5c07902cda
║  6f73180c109b14d7cb0eaa1015cf5ab52740fa089285693d9b829470bf0bf7f8151d2f3be573b66d079a68cff2b0e8355c00ced9b5a336ca7c0d2e5efa074c63
║  52e7b89117eb83c3a1c0d8a71a50fedd50b55f0d9e161b97faa51bd2f33324cbb6d2e94586cc55dd07c7d7a4b4aa56d123b8bfdf56718ffdf3dfd9dcb6b4eb82
║  0eabde6b1b334fbdfcfa1308074911e449663cc08948011463b1de65fd8f4bef00a04beac1121669fa490874e3d9e3d668bb0a22b008b1a0b532d5d1b679baf8
║  7b823c9c2a8ba49d0c2965971d1985b5402c087399432c1e84ecdc25e41248eeb08c99675ef3ede347661a641256e2f5773454770a941359c37a16b549df9569
║  b920a93954a9a874990aaafe872aac640870d366dd68df98e927443a3af85106aee0b8d10be21a2a62dd6dabe5634ac487c35fb0478dad707b0493d805e84770
║  1c3162e8b1806c973ac9d6bd509e16c3265db32155c7bc2e5c34e2f45cc58144839aa8cb1e80a8cd0880f3f200ab4e3715716985429bed3184efaeb1f7118ba1
║  26e3409b534ce6b9146158dbf54ceb0142d87380a596bacd45dcc95abcefeeeb38d4471e5c0b67df33288f3fd40e1aa50c89bc94d95f0a5d9461cfff8c08b0f0
║  76da46cc6aa6bbeb70b2974dd9c744aeb31f490f0ed0cb52acafb8c66fefda46ca152c1ef511c68380e472408516bb6953db862c735048484db221e6e85a8fd3
║  2e4afec70ca5cddd60eabfce33793375faaf65df570fd4231b2e9393fb3b3a2de6f0edc6eb26f396e94443bb92b23d479dd7a32a4fed19cdc60a4bbc24ca2f41
║  fb01c92ae740c54d9f70c9f7a6641980e09d58cd70424641f0194880adeb48b31f52d2092457f3cb9775b904ccbae012f35ba99686ebe7bf9395322af210b1b4
║  395c2ee73ad7dbc1094c7894df3b1e3364f4984bbbcb85f8f4a0a723212c4fc138594b63a5c546c342404c5c9b220437eef67761fc849d91f87f664250e1f50d
║  9c309465e681ce1a07f828dea3e63f15cb7e1e500b06f606d8688d78374a7bb6fb8783c798ff0311408966dc3faf8ef70f83d11c04bde7c1f12bda8acf492f5a
║  e563573b88b55e80f2a6d24346fa754ace3b86df23afeffd5041a4b4dcbde609f0b1d4ee074e6ea170352ce95244c1d769b6954c77e5c4f268c0195f6c5eff59
║  29c7d907df758013172e5917df1468cfd141bb2fa610391bffbf6a637ce9c3ba119e26a1a31d3c9ba4c3208b87b4a114a7d8ae6e6c1d8c340027474f7dff8103
║  2f80319072832530eb2f1526afd80968876facf643afd46079cb9938aea8c0c70003871f671577a5699f0ce23bf514dbb7d0d96772abbe254a063d366ebdc362
║  22b382255da69d280323f5aeaea82525fda4eea61087ab68db6fd16c7d6b594a4699609711159fa3ae5288b38d588ffd0e8f741c6914e322d1845b725d411f64
║  ee96322c657896444b11c5f69abd277da8aab1f63cac543d62e603bf0c29e5c7d56a52fcae06c680a988162e2c65edc3e30cb315d456157fa3757d8f40c2b1d5
║  d4ccdda30ff6007a828007fb1c8e1f9e8a6eb402e7dd3797045b0ae9e9d350f38e761003e584b386ba61f81f29b0dea5d9b02c0da58dce5758c178007fba5002
║  e53b80b2bbfe26b5539285ccec61307e0e92f7eeb675a50857c3d9f2e8c426bc0fafc26423db88b138a6ac15faecae414870c8dfa17b948634ef445490482ea7
║  1fe5b7ae70eab043d8aadbef9c2f6ab7533f5fc1308acb8ab60fd77019c8a9ae351038682a949d88f8332ed9d176f10a1efbd33616183474d4eb5e485f077f50
║  eadc49171e1c92d34c84dec96c40fc70e2c6ea4bf72f02a8ffdc20764409e754d1520df2e986a3a314c53fdd883d8c020244877fd390072889fa434d9742ef88
║  0bb39f2826ecb04249c0d92a27d659bbcf4fb80dc76587d0c74bd43fd8ecc5f5a7c36f55254983c385c745d2e2f93170a9a0488a9edb93ca6265833edbcb0978
║  61a198c34271b5fc87f699c74cbd6abc7dd18263f254bba4fe1a15e466ba9d99414757cb7ec54b2c04f05e1a6c982ae3db7e48678cc81929320895182fc70af4
║  949e77ed732cc0114e928f297e2457ada85d14d1c9c8c436d86e0afec755221b04a71db21802dc0f3ab2352d517a20d334dace8fb1c46a57e63f3cf1f58746f2
║  9275720f9db451b2bb4eab8a4caa9b0355e5fc67c51ba6b9290d2f63410fd10b5568cbac8184a71a3b7a4b2fd13a41028226ad7d7159bef811c2f90f2e462daa
║  f2a17bc498dca5ad0298276d152fcbde67f88f92dc731242698daf1a044f3c33134099ab4e4ef272a92c9be3d49b3ec1665bf690f71d00ba05491ddaf30e146a
║  94a6b04aeaf29855a3738a33eb2658629a407586dc12e2600d92a56a093cbaac212ffa0480eb8492fdbfeea9a032940a47c56777fd15a79b504c407dbb78df55
║  eae5b945dbcd5ee8d89b8be3fa9c7fd3aa3b66162dd8194d2047c9049f1d7242fbeac01c45f249b95209989ab90eeb28cec73dacd4d1e65733569d8d01aae5d8
║  598e3818199b37a0b0d198c90cad5e676dbeb5289dfa829ba5966e388b4b13fd1f31a67feb8b7dd83a5bf5d4f4a45ab6c2960e72de8e04848066286ff992df62
║  3a8e4d973f7928a5a9ef51017af44ca79bb591f33192b9bf25c280ab4fbc9fefdb89d888a4adfa7ab5c3d9347b0d04c9b3d272f5fe5a16159aef4ab1b0ff4da9
║  a502278a4e175f2ce8ffa7259e49181a0622298d48a963a409c6a1d5f8e8173882c79992df0f11af1e43d7ff15ec7bef914013bb8aa702004b3dfcfc16220402
║  9f17d426e92d766beddab8bc952c6817992beb7f425446d4a2601e7ad66309fbd03653ea2f1369a47e904c362f8bf92055833e587f3ae54d36881f4a3e8ab485
║  c582db9ae2239304f11810dd8cd1f8a079e676a6a3c88176a805460bf05da7039a30924bb481240c6373436444cac15b9411027cdf250450c21dd47c7a05857a
║  0927821bf96035c542ce409146601cd07b7f604e92d0d63a48025a4f4ad4f5d9a1ea6ca613d3bebfa10fbf302f2ba460b5627bd624bd42e3464bb998c9258528
║  79b48604e95b9bcfdcb117374816eb9741dbd9cca466bf68a81e3d6cd167c5b545f3ac4d5ea8c7b7f1ec8cd3a7b9de76205ddd0b765b8851a4b5da52862d084f
║  e6700386081d20ebff6f06e50582737e2d9eec02acf5df0d53cd8def5e1c6cddf1f255eb2e02ef40f4b407d9e228e005a4f5ed1834236f17a46ed322a00a2c9f
║  101b1d274264717bd9dc0d3fa8f523798293aaca212c3e496696a5a6c6e3555e74c20b0c545aeaf606509198bdf61f2c5d8eb1c5c8dcf2000000000000000000
║  00000000000000000000000a0e141e22282e37
╚═══ 1 ═══╝
*)
