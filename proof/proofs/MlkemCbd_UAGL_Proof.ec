(*
UAGL ─ MlkemCbd_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_cbd against SamplePolyCBD_eta (Spec/Sampling.ec), eta in {2, 3}.

   cbd_h    r[k] = sum_{j<eta} b(2k eta + j) - sum_{j<eta} b(2k eta + eta + j),
            b(j) = bit j of the 64 eta input bytes
   cbd_ph   liftw r = SamplePolyCBD_eta(buf), -eta <= r[k] <= eta, probability 1

   The code adds the eta bit planes of a word t under a mask with one bit per
   eta-bit digit.  dig e n c is the word with the n e-bit digits c 0 .. c (n-1). *)
require import AllCore IntDiv List StdOrder StdBigop.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32 Array128 Array256 Array384.
from Spec require import GFq Rq Serialization Sampling SamplingCBD.
(*---*) import Zq Serialization Bigint BIA.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof MlkemCompress_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Digit sums                                                                 *)

op dig (e n : int) (c : int -> int) : int = bigi predT (fun m => 2 ^ (e * m) * c m) 0 n.

lemma digS e n c :
  0 <= e => 0 <= n => dig e (n + 1) c = c 0 + 2 ^ e * dig e n (fun m => c (m + 1)).
proof.
move=> he hn; rewrite /dig big_int_recl //= ?expr0 /= mulr_sumr; congr.
apply eq_big_int => m hm /=; have ->: e * (m + 1) = e + e * m by ring.
by rewrite exprD_nneg 1,2:/#; ring.
qed.

lemma dig_add e n c d : dig e n c + dig e n d = dig e n (fun m => c m + d m).
proof. by rewrite /dig -big_split /=; apply eq_big_int => m hm /=; ring. qed.

lemma dig_bnd e n c :
  0 <= e => 0 <= n => (forall m, 0 <= m < n => 0 <= c m < 2 ^ e) => 0 <= dig e n c < 2 ^ (e * n).
proof.
move=> he hn; elim: n hn c => [c _ | n hn ih c hc]; first by rewrite /dig big_geq //= expr0.
have h := ih (fun m => c (m + 1)) _; first by move=> m hm /=; apply hc => /#.
have h0 := hc 0 _; 1: smt().
have ->: e * (n + 1) = e + e * n by ring.
rewrite digS // exprD_nneg 1,2:/#.
pose X := dig e n (fun m => c (m + 1)).
have h1 := ler_wpmul2l (2 ^ e) _ (X + 1) (2 ^ (e * n)) _; 1,2: smt().
by have := mulr_ge0 (2 ^ e) X _ _; smt().
qed.

lemma dig_get e n c m :
  0 <= e => 0 <= m < n => (forall m, 0 <= m < n => 0 <= c m < 2 ^ e) =>
  dig e n c %/ 2 ^ (e * m) %% 2 ^ e = c m.
proof.
move=> he hm; have hn: 0 <= n by smt().
elim: n hn c m hm => [| n hn ih] c m hm hc; first by smt().
have h0 := hc 0 _; 1: smt().
have hp: 0 < 2 ^ e by smt().
rewrite digS //; case: (m = 0) => [-> | hm0].
+ by rewrite /= ?expr0 /= mulrC modzMDr pmod_small.
have ->: e * m = e + e * (m - 1) by ring.
rewrite exprD_nneg 1,2:/# divz_mul 1:/# mulrC divzMDr 1:/# (divz_small (c 0)) 1:/# /=.
have := ih (fun m => c (m + 1)) (m - 1) _ _; 1: smt().
+ by move=> k hk /=; apply hc => /#.
by move=> /= ->.
qed.

lemma dig_ibit e n c b :
  0 < e => 0 <= b < e * n => (forall m, 0 <= m < n => 0 <= c m < 2 ^ e) =>
  ibit (dig e n c) b = ibit (c (b %/ e)) (b %% e).
proof.
move=> he hb hc; have hq: 0 <= b %/ e < n by rewrite divz_ge0 // ltz_divLR // /#.
have hr: 0 <= b %% e < e by smt().
rewrite /ibit -(dig_get e n c (b %/ e)) 1:/# // modz_pow2_div 1:/# modz_dvd.
+ by have /= := dvdz_exp2l 2 1 (e - b %% e); apply => /#.
have eb: b = e * (b %/ e) + b %% e by smt().
by rewrite -divz_mul 1:expr_ge0 // -exprD_nneg 1,2:/# -eb.
qed.

lemma ibit_b2i x r : 0 <= r => ibit (b2i x) r = (x /\ r = 0).
proof.
move=> hr; rewrite /ibit; case: (r = 0) => [-> | hr0]; first by rewrite expr0 /=; case: x.
have h: 2 <= 2 ^ r by have /= := ler_weexpn2l 2 _ 1 r _; smt().
by rewrite divz_small; smt().
qed.

lemma pow2_ge2 e : 0 < e => 2 <= 2 ^ e.
proof. by move=> he; have /= := ler_weexpn2l 2 _ 1 e _; smt(expr1). qed.

(* ------------------------------------------------------------------------- *)
(* Words                                                                      *)

(* bit plane c of t under the mask with bit 0 of every digit                  *)
lemma plane s (t : W64.t) p e n c :
  0 <= c < e => 0 < n => e * n <= 32 => acb s t p (e * n) =>
  u_and (u_shr t (W64.of_int c)) (W64.of_int (dig e n (fun _ => 1)))
  = W64.of_int (dig e n (fun m => b2i (s (p + e * m + c)))).
proof.
move=> hc hn hb32 h; have he: 0 < e by smt().
have h2 := pow2_ge2 e he.
have he32: e <= 32 by have := ler_wpmul2l e _ 1 n _; smt().
have d1: forall m, 0 <= m < n => 0 <= (fun _ => 1) m < 2 ^ e by move=> m _ /=; smt().
have d2: forall m, 0 <= m < n => 0 <= (fun m => b2i (s (p + e * m + c))) m < 2 ^ e.
+ by move=> m _ /=; smt().
apply W64.wordP => b hb; rewrite /u_and W64.andwE /u_shr to_uint_small 1:/# pmod_small 1:/#.
rewrite W64.shrwE h (of_int_bit _ (e * n)) 1:/# 2:/# 1:dig_bnd 1,2:/# //.
rewrite (of_int_bit _ (e * n)) 1:/# 2:/# 1:dig_bnd 1,2:/# //.
case: (b < e * n) => hbn; last by smt().
rewrite !dig_ibit 1,2,4,5:/# //= ibit_b2i 1:/#.
have ->: ibit 1 (b %% e) = (b %% e = 0) by have := ibit_b2i true (b %% e) _; smt().
case: (b %% e = 0) => hb0 //=.
have eb: b = e * (b %/ e) by smt().
have hq: b %/ e < n by rewrite ltz_divLR // /#.
have hbc: b + c < e * n by smt(ler_wpmul2l).
have ->: p + e * (b %/ e) + c = p + (b + c) by smt().
by smt().
qed.

(* number of ones in the e-bit digit m of the stream from p                   *)
op ones (e : int) (s : int -> bool) (p m : int) : int =
  bigi predT (fun c => b2i (s (p + e * m + c))) 0 e.

lemma ones_bnd e s p m : 0 <= e => 0 <= ones e s p m <= e.
proof.
move=> he; rewrite /ones; elim: e he p m => [p m | e he ih p m]; first by rewrite big_geq.
rewrite big_int_recr //=; have := ih (p + m) m.
have ->: (fun c => b2i (s (p + m + e * m + c))) = (fun c => b2i (s (p + (e + 1) * m + c))).
+ by apply fun_ext => c /=; congr; congr; ring.
by smt().
qed.

lemma shr0 (t : W64.t) : u_shr t W64.zero = t.
proof. by apply W64.wordP => b hb; rewrite /u_shr W64.shrwE /= hb. qed.

lemma shl0 (t : W64.t) : u_shl t W64.zero = t.
proof. by apply W64.wordP => b hb; rewrite /u_shl W64.shlwE /= hb. qed.

lemma planes2 s (t : W64.t) p :
  acb s t p 32 =>
  u_add (u_and t (W64.of_int 1431655765)) (u_and (u_shr t (W64.of_int 1)) (W64.of_int 1431655765))
  = W64.of_int (dig 2 16 (ones 2 s p)).
proof.
move=> h; have e: dig 2 16 (fun _ => 1) = 1431655765 by rewrite /dig /range /= -JUtils.iotaredE.
have := plane s t p 2 16 0 _ _ _ h => //; have := plane s t p 2 16 1 _ _ _ h => //.
rewrite e shr0 => -> ->; rewrite /u_add -W64.of_intD dig_add; congr; congr.
by apply fun_ext => m; rewrite /ones 2?big_ltn // big_geq.
qed.

lemma planes3 s (t : W64.t) p :
  acb s t p 24 =>
  u_add (u_add (u_and t (W64.of_int 2396745))
               (u_and (u_shr t (W64.of_int 1)) (W64.of_int 2396745)))
        (u_and (u_shr t (W64.of_int 2)) (W64.of_int 2396745))
  = W64.of_int (dig 3 8 (ones 3 s p)).
proof.
move=> h; have e: dig 3 8 (fun _ => 1) = 2396745 by rewrite /dig /range /= -JUtils.iotaredE.
have := plane s t p 3 8 0 _ _ _ h => //; have := plane s t p 3 8 1 _ _ _ h => //.
have := plane s t p 3 8 2 _ _ _ h => //.
rewrite e shr0 => -> -> ->; rewrite /u_add -!W64.of_intD !dig_add; congr; congr.
by apply fun_ext => m; rewrite /ones 3?big_ltn // big_geq //= addzA.
qed.

lemma dig_word e n c m :
  0 < e => 0 <= m < n => e * n <= 32 => (forall m, 0 <= m < n => 0 <= c m < 2 ^ e) =>
  u_and (u_shr (W64.of_int (dig e n c)) (W64.of_int (e * m))) (W64.of_int (2 ^ e - 1))
  = W64.of_int (c m).
proof.
move=> he hm h32 hc; have hd := dig_bnd e n c _ _ hc; 1,2: smt().
have hp: 2 ^ (e * n) <= 2 ^ 32 by apply ler_weexpn2l; smt().
have hem: 0 <= e * m < 64 by smt(ler_wpmul2l).
rewrite shr_of 2:/#; first by move: hp => /= /#.
rewrite and_of 2:/#; last by rewrite dig_get // /#.
have h1: 0 < 2 ^ (e * m) by smt(expr_gt0).
by rewrite divz_ge0 // ltz_divLR //; move: hp => /=; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Coefficient k of SamplePolyCBD_e, from the byte sequence f                 *)

op cbdv (e : int) (f : int -> W8.t) (k : int) : int =
  ones e (bbit f) 0 (2 * k) - ones e (bbit f) 0 (2 * k + 1).

lemma cbdvE e f k : 0 <= e => 0 <= k < 256 => cbdv e f k = cbd_coef e (BytesToBits (mkseq f (64 * e))) k.
proof.
move=> he hk; rewrite /cbdv /ones /cbd_coef.
have hm: 2 * k * e + 2 * e <= 512 * e by have := ler_wpmul2l e he (2 * k + 2) 512 _; smt().
have h0: 0 <= 2 * k * e by smt(mulr_ge0).
have hb: forall j, 0 <= j < 2 * e =>
           nth false (BytesToBits (mkseq f (64 * e))) (2 * k * e + j) = bbit f (2 * k * e + j).
+ by move=> j hj; rewrite nth_bits 1:size_mkseq 1:/# /bbit nth_mkseq 1:/#.
congr; last congr.
+ by apply eq_big_int => j hj /=; congr; rewrite hb 1:/#; congr; ring.
apply eq_big_int => j hj /=; congr.
have ->: 2 * k * e + e + j = 2 * k * e + (e + j) by ring.
by rewrite hb 1:/#; congr; ring.
qed.

lemma cbdv_bnd e f k : 0 <= e => - e <= cbdv e f k <= e.
proof.
move=> he; rewrite /cbdv.
by have := ones_bnd e (bbit f) 0 (2 * k) he; have := ones_bnd e (bbit f) 0 (2 * k + 1) he; smt().
qed.

(* the digits 2j, 2j+1 of group i are the two halves of coefficient h i + j   *)
lemma ones_group e s h i j m : ones e s (e * (2 * h) * i) (2 * j + m) = ones e s 0 (2 * (h * i + j) + m).
proof. by rewrite /ones; apply eq_big_int => c hc /=; congr; congr; ring. qed.

op [opaque] cbinv (e r b : int) (m0 m : global_mem_t) (n : int) =
     frame32 m0 m r /\ disjN r 1024 b (64 * e)
  /\ (forall k, 0 <= k < n => (coefs_at m r).[k] = W32.of_int (cbdv e (bat m0 b) k)).

lemma cbinv0 e r b m0 : disjN r 1024 b (64 * e) => cbinv e r b m0 m0 0.
proof. by move=> hd; rewrite /cbinv hd /=; smt(). qed.

lemma cbinv_rd e r b m0 m n l :
  cbinv e r b m0 m n => 0 <= l < 64 * e => loadW8 m (b + l) = bat m0 b l.
proof. by rewrite /cbinv /bat /loadW8 => [#] hf hd _ hl; rewrite hf //; smt(). qed.

lemma cbinvS e r b m0 m n :
  cbinv e r b m0 m n => 0 <= n < 256 =>
  cbinv e r b m0 (storeW32 m (r + 4 * n) (W32.of_int (cbdv e (bat m0 b) n))) (n + 1).
proof.
rewrite /cbinv => [#] hf hd h hn; do! split => //.
+ by apply frame32_store; last by smt().
move=> k hk; rewrite coefs_store 1:/# Array256.get_setE 1:/#.
by case: (k = n) => [->> // | hne]; apply h; smt().
qed.

op cbd_at (e : int) (m : global_mem_t) (p : int) (f : int -> W8.t) =
  forall k, 0 <= k < 256 => (coefs_at m p).[k] = W32.of_int (cbdv e f k).

lemma cbinv_end e r b m0 m : cbinv e r b m0 m 256 => cbd_at e m r (bat m0 b) /\ frame32 m0 m r.
proof. by rewrite /cbinv /cbd_at => [#] hf _ h; split. qed.

lemma cbd_at_coefs e m p f :
  0 <= e <= 3 => cbd_at e m p f =>
     (forall k, 0 <= k < 256 => -e <= W32.to_sint (coefs_at m p).[k] <= e)
  /\ liftw (coefs_at m p) = cbd_poly e (mkseq f (64 * e)).
proof.
move=> he h.
have hv: forall k, 0 <= k < 256 => W32.to_sint (coefs_at m p).[k] = cbdv e f k.
+ move=> k hk; have hb := cbdv_bnd e f k _; 1: smt().
  by rewrite h // W32.of_sintK /W32.smod /=; smt().
split => [k hk | ]; first by rewrite hv //; apply cbdv_bnd => /#.
by apply Array256.tP => k hk; rewrite liftwE // hv // /cbd_poly Array256.initiE //= cbdvE 1:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_cbd                                                                  *)

lemma bb_first f l : acb (bbit f) (u_zext8 (f l)) (8 * l) 8.
proof.
have := bb_push f W64.zero W64.zero (8 * l) 0 l _ _ _ _ => //; first by apply acb0.
by rewrite shl0 /u_or W64.or0w.
qed.

lemma bb_next f acc p n l (c : int) :
  acb (bbit f) acc p n => 0 <= n <= 56 => p + n = 8 * l => c = n =>
  acb (bbit f) (u_or acc (u_shl (u_zext8 (f l)) (W64.of_int c))) p (n + 8).
proof. by move=> h hn hp ->; apply bb_push => //; rewrite to_uint_small // /#. qed.

(* one coefficient: the difference of two adjacent digits                     *)
lemma cbd_word e h f i j d :
  0 < e <= 3 => 0 < h => e * (2 * h) <= 32 => 0 <= j < h =>
  d = W64.of_int (dig e (2 * h) (ones e (bbit f) (e * (2 * h) * i))) =>
  u_trunc32 (u_sub (u_and (u_shr d (W64.of_int (e * (2 * j)))) (W64.of_int (2 ^ e - 1)))
                   (u_and (u_shr d (W64.of_int (e * (2 * j + 1)))) (W64.of_int (2 ^ e - 1))))
  = W32.of_int (cbdv e f (h * i + j)).
proof.
move=> he hh h32 hj ->.
have hb: forall m, 0 <= m < 2 * h => 0 <= ones e (bbit f) (e * (2 * h) * i) m < 2 ^ e.
+ move=> m _; have := ones_bnd e (bbit f) (e * (2 * h) * i) m _; 1: smt().
  have: e = 1 \/ e = 2 \/ e = 3 by smt().
  by case => [->|[->|->]] /=; smt().
rewrite !dig_word 1,5:/# 1,4:/# //.
rewrite /u_sub -W64.of_intN -W64.of_intD trunc_of /cbdv; congr.
by have := ones_group e (bbit f) h i j 0; have := ones_group e (bbit f) h i j 1; smt().
qed.

(* the index of byte c of group i                                             *)
lemma byte_idx (w i : W64.t) (g c : int) :
  0 <= g <= 4 => to_uint i < 64 => 0 <= c < 4 => to_uint w = g * to_uint i + c =>
  to_uint (u_add w W64.one) = g * to_uint i + (c + 1).
proof.
move=> hg hi hc hw; rewrite uaddc // hw; last by ring.
by have := ler_wpmul2l g _ (to_uint i) 64 _; smt(W64.to_uint_cmp).
qed.

lemma group_idx (i j : W64.t) (h : int) :
  0 <= h <= 8 => to_uint i < 64 => to_uint j < 8 =>
  to_uint (u_add (u_mul (W64.of_int h) i) j) = h * to_uint i + to_uint j.
proof.
move=> hh hi hj; have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp j.
have hm: h * to_uint i <= 512 by have := ler_wpmul2l h _ (to_uint i) 64 _; smt(ler_wpmul2r).
by rewrite uaddv mulc //; smt().
qed.

lemma shift_idx (j : W64.t) (e : int) :
  0 <= e <= 3 => to_uint j < 8 =>
     u_mul (W64.of_int (2 * e)) j = W64.of_int (e * (2 * to_uint j))
  /\ u_add (u_mul (W64.of_int (2 * e)) j) (W64.of_int e) = W64.of_int (e * (2 * to_uint j + 1)).
proof.
move=> he hj; have e1: u_mul (W64.of_int (2 * e)) j = W64.of_int (e * (2 * to_uint j)).
+ rewrite /u_mul -{1}(W64.to_uintK j) W64.of_intM'; congr; ring.
by split => //; rewrite e1 /u_add -W64.of_intD; congr; ring.
qed.

hoare cbd2_h (_r _b : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_cbd :
    v_r = _r /\ v_buf = _b /\ v_eta = W64.of_int 2 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _b + 128 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _b) 128
    ==>
    cbd_at 2 Glob.mem (to_uint _r) (bat _m (to_uint _b)) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc; sp; rcondt 1; first by auto => />.
seq 1 : (v_eta = W64.of_int 2 /\ UGhost.safe /\
         cbinv 2 (to_uint _r) (to_uint _b) _m Glob.mem 256); last first.
+ rcondf 1; first by auto => /> *; rewrite ueq_of.
  by auto => /> &hr _ h; have [h1 h2] := cbinv_end _ _ _ _ _ h.
while (v_r = _r /\ v_buf = _b /\ v_eta = W64.of_int 2 /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _b + 128 <= 18446744073709551616 /\
       to_uint v_i <= 32 /\
       cbinv 2 (to_uint _r) (to_uint _b) _m Glob.mem (8 * to_uint v_i)); last first.
+ auto => /> &hr hs hr hb hd; split; first by apply cbinv0.
  move=> mem safe i hn _ hi; have ->: to_uint i = 32; last by [].
  by move: hn; rewrite ltc //; smt().
wp; while (v_r = _r /\ v_buf = _b /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint v_i < 32 /\ to_uint v_j <= 8 /\
       v_d = W64.of_int (dig 2 16 (ones 2 (bbit (bat _m (to_uint _b))) (32 * to_uint v_i))) /\
       cbinv 2 (to_uint _r) (to_uint _b) _m Glob.mem (8 * to_uint v_i + to_uint v_j)).
+ auto => /> &hr hs hr hi hj hinv hlt.
  have hj8: to_uint v_j{hr} < 8 by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp v_j{hr}.
  have ex := group_idx v_i{hr} v_j{hr} 8 _ _ hj8; 1,2: smt().
  have [e1 e2] := shift_idx v_j{hr} 2 _ hj8; first by [].
  have ew := cbd_word 2 8 (bat _m (to_uint _b)) (to_uint v_i{hr}) (to_uint v_j{hr})
    (W64.of_int (dig 2 16 (ones 2 (bbit (bat _m (to_uint _b))) (32 * to_uint v_i{hr})))) _ _ _ _ _ => //;
      first by smt().
  have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
  move: e1 e2 ew => /= -> -> ->; rewrite addr32 ?ex 1,2:/# ej.
  split; first by smt().
  split; first by smt().
  by rewrite addzA; apply cbinvS => // /#.
auto => /> &hr hs hr hb hi hinv hlt.
have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}.
have b0: to_uint (u_mul (W64.of_int 4) v_i{hr}) = 4 * to_uint v_i{hr} + 0 by rewrite mulc //; smt().
have b1 := byte_idx _ v_i{hr} 4 0 _ _ _ b0; 1..3: smt().
have b2 := byte_idx _ v_i{hr} 4 1 _ _ _ b1; 1..3: smt().
have b3 := byte_idx _ v_i{hr} 4 2 _ _ _ b2; 1..3: smt().
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
move: b0 b1 b2 b3 => /= b0 b1 b2 b3.
rewrite !addr8 ?b0 ?b1 ?b2 ?b3 1..4:/# !(cbinv_rd _ _ _ _ _ _ _ hinv) 1..4:/#.
split.
+ split; first by smt().
  split; first by [].
  apply planes2.
  have a0 := bb_first (bat _m (to_uint _b)) (4 * to_uint v_i{hr}).
  have a1 := bb_next _ _ _ _ (4 * to_uint v_i{hr} + 1) 8 a0 _ _ _ => //; first by ring.
  have a2 := bb_next _ _ _ _ (4 * to_uint v_i{hr} + 2) 16 a1 _ _ _ => //; first by ring.
  have a3 := bb_next _ _ _ _ (4 * to_uint v_i{hr} + 3) 24 a2 _ _ _ => //; first by ring.
  by move: a3 => /=; have ->: 8 * (4 * to_uint v_i{hr}) = 32 * to_uint v_i{hr} by ring.
move=> mem safe j hn _ _ hj _ hinv'.
have ej: to_uint j = 8 by move: hn; rewrite ltc //; smt().
rewrite ei; split; first by smt().
by move: hinv'; rewrite ej; have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + 8 by ring.
qed.

hoare cbd3_h (_r _b : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_cbd :
    v_r = _r /\ v_buf = _b /\ v_eta = W64.of_int 3 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _b + 192 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _b) 192
    ==>
    cbd_at 3 Glob.mem (to_uint _r) (bat _m (to_uint _b)) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc; sp; rcondf 1; first by auto => /> *; rewrite ueq_of.
rcondt 1; first by auto => />.
seq 1 : (v_eta = W64.of_int 3 /\ UGhost.safe /\
         cbinv 3 (to_uint _r) (to_uint _b) _m Glob.mem 256); last first.
+ by auto => /> &hr _ h; have [h1 h2] := cbinv_end _ _ _ _ _ h.
while (v_r = _r /\ v_buf = _b /\ v_eta = W64.of_int 3 /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _b + 192 <= 18446744073709551616 /\
       to_uint v_i <= 64 /\
       cbinv 3 (to_uint _r) (to_uint _b) _m Glob.mem (4 * to_uint v_i)); last first.
+ auto => /> &hr hs hr hb hd; split; first by apply cbinv0.
  move=> mem safe i hn _ hi; have ->: to_uint i = 64; last by [].
  by move: hn; rewrite ltc //; smt().
wp; while (v_r = _r /\ v_buf = _b /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint v_i < 64 /\ to_uint v_j <= 4 /\
       v_d = W64.of_int (dig 3 8 (ones 3 (bbit (bat _m (to_uint _b))) (24 * to_uint v_i))) /\
       cbinv 3 (to_uint _r) (to_uint _b) _m Glob.mem (4 * to_uint v_i + to_uint v_j)).
+ auto => /> &hr hs hr hi hj hinv hlt.
  have hj8: to_uint v_j{hr} < 4 by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp v_j{hr}.
  have ex := group_idx v_i{hr} v_j{hr} 4 _ _ _; 1..3: smt().
  have [e1 e2] := shift_idx v_j{hr} 3 _ _; 1,2: smt().
  have ew := cbd_word 3 4 (bat _m (to_uint _b)) (to_uint v_i{hr}) (to_uint v_j{hr})
    (W64.of_int (dig 3 8 (ones 3 (bbit (bat _m (to_uint _b))) (24 * to_uint v_i{hr})))) _ _ _ _ _ => //;
      first by smt().
  have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
  move: e1 e2 ew => /= -> -> ->; rewrite addr32 ?ex 1,2:/# ej.
  split; first by smt().
  split; first by smt().
  by rewrite addzA; apply cbinvS => // /#.
auto => /> &hr hs hr hb hi hinv hlt.
have hi': to_uint v_i{hr} < 64 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}.
have b0: to_uint (u_mul (W64.of_int 3) v_i{hr}) = 3 * to_uint v_i{hr} + 0 by rewrite mulc //; smt().
have b1 := byte_idx _ v_i{hr} 3 0 _ _ _ b0; 1..3: smt().
have b2 := byte_idx _ v_i{hr} 3 1 _ _ _ b1; 1..3: smt().
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
move: b0 b1 b2 => /= b0 b1 b2.
rewrite !addr8 ?b0 ?b1 ?b2 1..3:/# !(cbinv_rd _ _ _ _ _ _ _ hinv) 1..3:/#.
split.
+ split; first by smt().
  split; first by [].
  apply planes3.
  have a0 := bb_first (bat _m (to_uint _b)) (3 * to_uint v_i{hr}).
  have a1 := bb_next _ _ _ _ (3 * to_uint v_i{hr} + 1) 8 a0 _ _ _ => //; first by ring.
  have a2 := bb_next _ _ _ _ (3 * to_uint v_i{hr} + 2) 16 a1 _ _ _ => //; first by ring.
  by move: a2 => /=; have ->: 8 * (3 * to_uint v_i{hr}) = 24 * to_uint v_i{hr} by ring.
move=> mem safe j hn _ _ hj _ hinv'.
have ej: to_uint j = 4 by move: hn; rewrite ltc //; smt().
rewrite ei; split; first by smt().
by move: hinv'; rewrite ej; have ->: 4 * (to_uint v_i{hr} + 1) = 4 * to_uint v_i{hr} + 4 by ring.
qed.

hoare cbd_h (_r _b : W64.t) (_e : int) (_m : global_mem_t) :
  UMlkem.f_mlkem_cbd :
    v_r = _r /\ v_buf = _b /\ v_eta = W64.of_int _e /\ (_e = 2 \/ _e = 3) /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _b + 64 * _e <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _b) (64 * _e)
    ==>
    cbd_at _e Glob.mem (to_uint _r) (bat _m (to_uint _b)) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
case: (_e = 2) => h2; first by conseq (cbd2_h _r _b _m); rewrite h2 //.
case: (_e = 3) => h3; first by conseq (cbd3_h _r _b _m); rewrite h3 //.
by exfalso; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Termination, probability 1 version                                         *)

lemma cbd_ll : islossless UMlkem.f_mlkem_cbd.
proof.
proc; seq 14 : (to_uint v_i <= 64) 1%r 1%r 0%r 1%r => //.
+ sp; if; last by auto => />.
  while (to_uint v_i <= 32) (32 - to_uint v_i); last by auto => /> &hr _ i; split => [h1 h2 | ];
    [rewrite ltc //; smt() | smt()].
  move=> z; wp; while (to_uint v_j <= 8) (8 - to_uint v_j).
  + move=> z'; auto => /> &hr h0 hlt; have hj: to_uint v_j{hr} < 8 by move: hlt; rewrite ltc //; smt().
    by rewrite uaddc //; smt().
  auto => /> &hr h0 hlt; have hi: to_uint v_i{hr} < 32 by move: hlt; rewrite ltc //; smt().
  have ->: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  move=> j; split => [h1 h2 | ]; [by rewrite ltc //; smt() | by smt()].
+ if => //; while (to_uint v_i <= 64) (64 - to_uint v_i); last by auto => /> &hr h _ i h1 h2; rewrite ltc //;
    smt().
  move=> z; wp; while (to_uint v_j <= 4) (4 - to_uint v_j).
  + move=> z'; auto => /> &hr h0 hlt; have hj: to_uint v_j{hr} < 4 by move: hlt; rewrite ltc //; smt().
    by rewrite uaddc //; smt().
  auto => /> &hr h0 hlt; have hi: to_uint v_i{hr} < 64 by move: hlt; rewrite ltc //; smt().
  have ->: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  move=> j; split => [h1 h2 | ]; [by rewrite ltc //; smt() | by smt()].
hoare; sp; if; last by auto => />.
while (to_uint v_i <= 32); last by auto => /> /#.
wp; while (to_uint v_i < 32); first by auto.
auto => /> &hr h0 hlt; have hi: to_uint v_i{hr} < 32 by move: hlt; rewrite ltc //; smt().
by split => // *; rewrite uaddc //; smt().
qed.

phoare cbd_ph (_r _b : W64.t) (_e : int) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_cbd :
    v_r = _r /\ v_buf = _b /\ v_eta = W64.of_int _e /\ (_e = 2 \/ _e = 3) /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _b + 64 * _e <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _b) (64 * _e)
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = cbd_poly _e (mkseq (bat _m (to_uint _b)) (64 * _e)) /\
    (forall k, 0 <= k < 256 => - _e <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[k] <= _e) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof.
conseq cbd_ll (: _ ==> _) => //.
conseq (cbd_h _r _b _e _m) => />.
move=> &hr _ he hs hr hb hd mem safe h hf hsf.
have [h1 h2] := cbd_at_coefs _e _ _ _ _ h; first by smt().
by split => // k k0 k1; have := h1 k _; smt().
qed.

(* the sampler of the specification, run on the bytes at buf                  *)
equiv cbd_spec (_r _b : W64.t) (_e : int) (_m : global_mem_t) :
  UMlkem.f_mlkem_cbd ~ SamplePolyCBD.sample :
    v_r{1} = _r /\ v_buf{1} = _b /\ v_eta{1} = W64.of_int _e /\ (_e = 2 \/ _e = 3) /\
    arg{2} = (_e, mkseq (bat _m (to_uint _b)) (64 * _e)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _b + 64 * _e <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _b) (64 * _e)
    ==>
    liftw (coefs_at Glob.mem{1} (to_uint _r)) = res{2} /\
    (forall k, 0 <= k < 256 => - _e <= W32.to_sint (coefs_at Glob.mem{1} (to_uint _r)).[k] <= _e) /\
    frame32 _m Glob.mem{1} (to_uint _r) /\ UGhost.safe{1}.
proof.
proc*; call{1} (cbd_ph _r _b _e _m).
call{2} (samplePolyCBD_ph _e (mkseq (bat _m (to_uint _b)) (64 * _e))).
by auto => /> /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemCbd_UAGL_Proof.ec ◇
║  kapsam ─ 25056 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  de49b807fa37fa1f138ed55887da624da355642f187b50302de26acc98017cbc77a94af18da3d78c47c15d385984273f0d3356d028e298ef4967590a4c370002
║
║  9a954114df919c85bd5fa7217846c0d63d09a931c82112230fde613f275602dd10e07fe2acdc57cdb96b35e5511df609f47a4fd62b7244d3055f7d75f66eb40d
║  7cf68aa8e65cc7ee3b464574e98a494700317bdc22fc7ec9bb3ce87ab2ff58825998430b92e241ddce1bd16d06338c588b1f70852ce7fac115c33b8679e100d3
║  ef586816b00b2b87086c544d9148bb2599ea8271bc599fa84416aef2708f71e5030fd7a6f4382dcede723445263126a97f4944c869261da86012d543ea5a1f29
║  00bdb521a790c1faa071ce8291ec50271db4026392b39008536b687faf4416cc1d117975336da2e60a143674c4d99aa2e011b12df59c9068323232c26180bfdb
║  17fbc4e25e5cd674ad1383ad1ba1189ab83095e142b32bde7f6a970dbc9ae871c955f50d7cda6ef589258e491b47ed2e6910d609b397a42d0856a3c3c670e1b7
║  e260dc9ae9981ca21c8fefe8eec215d3c58b53ca401fdd873720042bebdd7093f7894f464210d2f03f420760c0dc34631be53db7519c73290ff96194d88d5d52
║  473707fc1741f7072f61d7d333269603c7a47e27f1e51399da8156aec379880dd7fe015612351098ec4d280a741a658c3553d7ffd06b4f9e848dacd402a2e095
║  2dc64b67578a82b145116cf02e3f368889d8ca98989c0f873d7877fe159e00397b6850d6650d35390333902a8503fa40c5fb24ee7bd2b219f4b34173ffc50758
║  949fe0e3b08bed47afe6ac434f84550ceef104d2cc5c42c82ac102f918ecb44e93a9c0a75fd78fd3292356d9134816de0bb1261113280d98eac12ab013ccc945
║  765b5857d3ac8101d555ddaa99ec644ac95aecbe08b1bdac1ab52753d17770da827fbf97a69bf0950d3280e6aee8f834467cc77b76eea249816b13e2e6572a76
║  6ec65d9bc6dc1dbecb8eb0c3760a8af50147f35ce9cd83c08cbaf242bc02b200bfb0ae5b93a07a5b912ebaf50a2ffcf7c35f556816b2070fc46e7f845def29db
║  06e4f688deb33a243b1b88c2306da93db79287de5b0df7b3c3732af12894e216babdf5fa7d4186303c0a3d403a302766dfa89934aa923e2e450cdf8b57e4ff8f
║  be9d8b0f69bb148ed0230ab3373df0df744497a9b2574925cb8b8648e47da9d952b9e4603cfa30d71da65f601cde132866f0fceccea30dea1524224094396c95
║  49522f571e040f4145a41e63830b55dc92c7f36a05c8bfe71dbae841f27798971f1a227d927176c1999820f1d98e74afa5173231e7bd70e4d8a682d0df8039ce
║  00c5cf9a4bb48387aa4071529511d2d1a40b9ff14ac3925984a1d507f26574edb65041a8c96394e61ea3cc8b5aab12546957eb9405f6616ebf7a1c445183cbe8
║  bd911709b1a5e6a19debc0605608d182d17d6b552c2de8a6fb188e1f173da5c9ba643ce36410184e50fe1e657479832a5cc6cd4e4a1e8aaece7390c163286517
║  8eafa6c0e4c2299d598061a641a8fc2eb474c5fe60fe4d445f0afb89a7a1e91f47de9b5308ef5e4924a89a21d1999f0c9e919f13413a5c37197e5f98e25a4ff7
║  21c7387fb1d60f7a3c38ee85dd811c35762a0fe1954ee1a3832e6dc13460a5bf66861780f7a72a572f50a06ed77082571ff0fc4cb67e1d297c404c050f000b19
║  53d5bb7915d29f360a6360eb5521f02ef915bffa00b900190efe872de1ea2939c74410f162b15908039d22ac05f470de37080f3689b506f378cb8c2be07b0866
║  17376590b533b6437f9690d4ae663fe903253af69a7e0f31114f6e5695cf037f92c821280f594a2d9ca07f6fa17b6d68d05180dcb9e44e647d4005c6513a0b27
║  233e778b59e549e08e1ebb73d79e9d5c4fa8f6938787dd8ddfd24f599b13eb02e93f177670552ee9c29e249805ed96d7de4e1990aa568be3eedb2b1ac8ccf27a
║  065ed6a3e0a9081d3a179213d087e492bdb00536fc99c55166bcefe6c4a573bb57be580d5563d23763496eb05d1fa3f645874307a20f02e21e0f48cb217ec738
║  6808927da865e22f09c2dab515f3ee280e62d1be3fed5262be0a70dad59af523e003cd62a8e5da1d2b1891df34c1145b09fc044141b0f4d10aaec4710d96d9d6
║  2ae2cee1d5635999662e3ab04454142677eb8409c97fa8939ecbbff393706aa18e6de261ae9e63946b285dc5dc2f6f97331fd02cb8526f154f368357914e2613
║  8b6365bbfdbef64803df243a64c3b134ea52a911bf143afce930dda205256dcb7bbfa4beca7fa94e96e38ccf6dc9d679f8f293f7f98ef04e4d7fadfb1117fa27
║  0f8912bbcea5906958835bfe48440345757a788b25339fe5808e810d3900a30f18458c5a2f5ac0d8cbe1b67dac3fa386be0fc90a086a4838f1e4f8c16e8465d6
║  7adeeb14e7aba96dd2e508502ebfad088c61d6abb8a5b07d517a86ce6a691f1cf0793e5033ad0c8da50852d9193a37690eb81a0c6c74c8d91887ed4696308924
║  d8ac44ca7f345cbb1eabb981fc3e9700dcfab4e5be8ddb88b4d54206bfee158bccc808eae1190a9d3d8a081280b9d4bbb71f02dd4b20127c166a0e120b65f962
║  bb97ca5e890ea6133494737c8d76777eba7cd7bf901c4b34adfa97d224b69b2fdbc2355b865b3199c0ba3011a554af581ed0cea5a7985de96e05174ab78249b9
║  7c24cb45af9159ab5d59fac586b1fda22fe2d3b38aa3661adeacd0b50057b479fbd36a9dad2c1a2a4b32cdcd3113375d2342d0df6491ed0a861cbd54dc7e104e
║  6529bbc8ea97fd526173baaa5270d3754056fbb7bec8b00a6ede56b2b9dfb34e2ea95443f326f5cbb13569b71630e9f64bd0f30b7948eb1fd28066f11724ba1c
║  3c3937121f2abf28d21b9986b4e7cea06957ab65cad3a9a0205439b334d26a9b0888e53498a5f6fc1f9f5a768c9374aa2019535eed3263e65df178869670f5ec
║  8fa56e49a43400325f49336bf2f796544345140e186315062b2593dfeb1bb8d92d1d3822ff7a50e6267410d36715fdac6da3a9a24b835f46dac62463a55743a6
║  ea6f0d35198b035e2e2564aa23c741d9bffcfdcbfc152d61e95c17f09659fbea26c09ceb3e878272deb131dde1997aefc50fcfbc3739b82ecdd2376e9644c5de
║  2902e2241dac8183acdbd8efd6588c8aedb462e9e2cc5310fe9a4ab443332a76e16eae9ade82bb57233246b31302eae73f73ce492cd513453d1d2c6c4195a34b
║  50a30062c25568ea8926dc00c7f49fb8dcc0098af7967e701eb54257965020891538c1633f41443e0079e3057915fbcf7edbe4ade6f4d9d61aa715a011892233
║  6d018883f47e82e4f21a01f4032de01c496e8f53b40f34b1b45c15693b12dc4ca2f2d80b47ef7664868a7220c39789335d7cf24cda9618dc91f69c50dee75d70
║  2953a3bea6c1d8b4fb4b0c021ae61b9b91d2381d7e4de1de47e22e72cc117b931f9592c0fbf2a146a1f0bb41c4ae83bcb39ba5211da508cbc36c75513d8b4fd8
║  1e96068d29b3bad0e74f90c1d63ff8ac235f5a50e477c7f358da91ba7e09cb868373276db684cfd210d3be294796bfbdfa28963c06433f4831bf48792f9e7d7c
║  8cbc3fce28fd2e52e3d666a41269361715c56e67fbc08f9d2c43cb6d05ef004c49e023de73c731464551d7c9b6d927152a3082a4a5071074d25daed539dc6fa1
║  28acab00f2e77efb9821aacb66d7b3a2a2dc08555386a999a07c5803b19bd6c259d385d0bc54469f83d38e60d2d961b15179e9f6304c39edc555b1ae4d3031c4
║  b915ba631e8e2e6f5faba2a4d58b5d7db696ce19186616934f2bef814171094d30a80d49ba2ce24c70425b504c330d431e90c894fc77472ebe65be743934aba9
║  ab76d095f45199fd38f5cc3d6a80b9b04d5bf228fa81df8089bc189ea8456f113a421e996896b9588b4165d2e11ffec380eed033d7c51a4e633b5568eb55284e
║  24b82581d06bf2e0859f474b9895fd662444122efaa4125394d56be4343d3de68c1079d146af458163e9229504896f773b5eb535a854cb317828a1a9f7eba366
║  3a69f69492ab6a94eb312761bdf261a569ecef0416c60171fbf792a9ebec653fb5519c746fcc64332dc086740caed48014a6099b85167ae578549a1691ef9011
║  2b3376c38ea8982a694fd5f26937153ac0700e38af2b749a0f4b0beb04f50d879b52b532f20afe4c8fc86da02de9b216ffa8f59fb696530642335bd0d3d60c84
║  9c8f10e73903fa4e8add3330157781378d90a70493f26897321ee678ffb3a3cbb6c9a81c91fa702ad4c33fe6a659ae970ea6565f51260ea2d23c17f43ad35358
║  700557562318ea8fbbc038d1110fc120ff8f07dfdd9aa44153a035a07de083d396dfb833c5b9c9e5184af72c93f5bb8b9d93a32f7ed6ed366056a779d21dbe7d
║  09bd9e8df6e7960806205bbfa2cec42ab9722b6373906d790eb600a6737f9f6e9ca8170174509b13b821f0db88916f4cfc4b76ad1619869b79b3abecf25b4404
║  7bd1dc6751037c7758a9961c4359567ce549aa076cd100aef525a43df3f54723c584947bfa742b8f7c4226be1cdae99b2229c0f4ca11f530c302023f0ec9376e
║  837a73569a67ceb8c20a0af97f5d9cdac373a74e1cae7e09b1ceb30ff97cd9818f1433aec8f52c2d90843b1e5a86c6157037b9f5f1c3394221e9dbe4cf53c341
║  c21cedfd339b68971257ee7bf96727e6762180d1ed864310390fb520e9be8071004d2d00a448abe528394816a27aaeace019d2a906ccad4e3d343053bbfaf933
║  cd24e222b2baae97b8e9450307dcaf1bf85d8ea7b1d102661eae1e1eca1061cd0dc5918113ae4505c94fd6ed945ecea2696f00a3ca06f09d9e83bd407f4e483e
║  1cf687a52d7dc13a1b88576a144e66d307a53542eacbabc6775e0c2ddac646f53f24299a19971419a109659d2516ab1d4dc44e64b39aac10068c884aa7ac047e
║  d8b22c05ac5ab24b023921b80700b80d839b57631cb52d9d8949593f0e53d3f128453ca7f78e6694c672581cdbf4386aea3b8d8d52cd4ad3b99de1b8663f51b6
║  3aed34d2649ca342a9aeaf9e7d672f570289364d6aeffe5ca2585dcfea6aee9ed523db627518b649edd37c569249e202e088954331cb68c3654d4741780e3fc3
║  59f0e4aafbb104ca95e479cda4ed145f7f6e8d8963dab77b0d67236968b604d557980bfe7459dd2dca42ece8df274fe8d779def5df7d74de46935e46e66fbaac
║  4c8d3a802f89938101abc6b6569d2dbf4376e02810c310ebafcd4b80a561a2e25f70f936bfd5bc8cb97295f09f814bf7eea166bc074b4d93172c6c0effc6d09c
║  61829c55ddaab40543b3370ac16741f2fa88341258fad984fa3cb3f88c66956f21e802a46547755cfdf2f6cf665d418bf8f84b1981f67d6d3f369a762f2c9713
║  933992c265add119d45b35a6ec245f0c82a25d7033cc6cc1fba179f65da0ddaff32050b1a710a44de1e4235b28ea934a768ef90fe26d09854c9a3c75beb4491b
║  76679785e38e83c546305956dfb9ba2fd8232443a581cf7e53cc9ac8fbe3e36986954c5014e6c5c3b620fe3c296f2169f7c1cce04cb319871bd8e042c2a6aacd
║  60b3ff7a0193caddde69050ce79d856b3730cde22edc139ea51011a26068eabd3418c277f6528ec381bbd63fecdb34cbf93de4169f60fcc452b3d5dee213aad7
║  04a1d14725c757a72d2d7f81d2ed0b08ca2eecf082802cb0887fbc92fe111060a4ed19591e05456be575904a8399bba77eab28f544e46f63976389815142f7b6
║  26b8f748af10dae61f78105f2bbd5267ed5b631538ad041fb2b86f3eaf5879043c1566b9b93860968ffce6ca767c1fba7525b72c0e940d1dab32a14a6d48311f
║  d728787adfc1b4e8b3a6189591fbe2914926bd56558d2fe2b4c98ee6d1f8f00cbd9ea35fb8c2ffaf7f76d4a1ebd31a840716b0204a4855cc45535d7c03dd2a1c
║  ffc73556b0d367b81321477f7c7c4150cd177384067a1f04ea5fec1ede85b8005e224b7fe14c9e51075365e59835646e9fca4beb1306565a4e2aaa54fe1950c9
║  bb531e87777e13f1af7aa6ab7d12637460ad83ac9629468015dafe752901ffe77b8f337ed5c17f33c78deff418774d6433a142edd8338999cb80257a161fbc6b
║  88d1c5cc0ba1283c806c9b58da4894b5c2b10a3a7913001b1f01b2ff299f561a2e968dea148d8aeaba42aef33c8ab74000ee5e76722d425da91d18c4e1609379
║  129fab56475cb1b9f03939767a804b9048025a2f63932eee0883ed030d1d625a9a7bb65f66173d3fdfb58d92f869afbfaa5bbd1a7063e50569b175c998df2d5b
║  3f141124d62fc549e8a6a64fcf4093228bcfe20474b266cf08ef22f54514314682ff926a56214fcb7a30900a753665312971b43f12172ee9e1adc71517deb4cf
║  e92e709e54ef02f1e7e59616aed4181fafae2fcb897309e2d69fce827f6ceccf1a0851e49dc88be80631a3427bf517e46ba0b2e3a2f255270a6ea7de60934e3d
║  13142e9dafc6f2080a2436505d5f62801c262d6d999ba1b1e7ec0b5f81859eafd016296b757987cdf8011d3740637ddeff121a2c99d8dde4ebf708222c465b6d
║  c50000000000000000000007101a2129313a41
╚═══ 1 ═══╝
*)
