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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3c0d342fc85940fe3ddef7f2e0426200c652df595ac4d1a7ad0c3c57468af385cb527dd6b94e8635ba6c3becc2b7a0510280bf100bdf0bac1d23469252cd0009
║
║  081f07f9db09a786e6cee697b530e5a21de372da2624b04bc8c4e1ab6fa862825cfed5a64a31762d113ba5da00f267632cedb90e68cda95fe1b26c8952cffc7c
║  7e44bb6f2385a8d4fbf4010f9d0b3a2d1535cc2d3f9bda7d0aa130163583d3029f2f807b1bb3015a3463768a215d6da47ff74695a3cc5815bb3077d79179fa24
║  efa528e3de0ec69b5cf54a9cbd1e65528acb4654cc0fedd33498fe3b9dc1f6d3d0a441ec096e0d6bbf5585e0445d128b7d68497777d6ecf3deda6586ef6e9277
║  382c710a1c610f706e1f32791ea3a9c2a86029eb32832784f45d9c2ef6315117821bb5d37fc4d9cee0b24690453677da9a6fd7e82eca047e2176b32add841f40
║  7ad7fc2cbcad05646759b96054762889f5bc849ab546dea4a600af75100b5963749f808f31e7b3cace720dd48bd4a24eeae99490fd4f0fa8fdcfd32b2f93abc8
║  46d515668db94ed31dd69758c7ed842e89894e3528d6a2420da868fbec4a85c9a9aeed95d284a8a154d66001b83d939936903023422dbfd59fb9bf65fedb4d50
║  3e0ed807f9b7a53aac263bb962821d808ec32dcf718c9092a3ad049e21e0c3e16c8868076a09f2012b6c288c5488d98b9f31a235421fc0d3864ef085b614c112
║  2f105b0411b753a808e4e1e8ab591cf0125bc412d8d7c8fb6de617cf4215216602dc07da7c8751eced346ececf6840912657ec25ca4825028bef41aa7222c387
║  9c3c79bc002d12e2813a0e4603322625986d4279ca8a3a066e1c76f1d36f66c956a29e2a3d7f241770e188b7feec29232c6b7ad9ee00bb15e45ee4e7ae229516
║  81353b21f43fcf82c328d7264c8d76865f51bf91eb82042e0251b6ce80c90f7dd4bbeb7faca4af37357a3fac9987f8a492166119f82b6236f80edaddc9d95102
║  c2ae5d2e13d0fb16e95006089a673d0c83a330dbef519d3e6552ff459119be0001a2b2be0fe628df71709c79696c571b236bec71589ee7bc6f837129a53d70d5
║  2cf272fbcace916fa0880bd86e2b0444960f6c6f8df70678ced6f2ff84f8810ce1f7e18ba357f053c3f773171db65281711d619dbcf81b05b5d1d882486f8a55
║  bc238cf07843db33258eb66eb5cff8497ac66a0f166290a771e7594a5a9ee9522db60115ac0239ebe63378edc488b4cb76b02c1e76b2ea13712e7f80d1e63aba
║  9e5a808b33695eecefdad65a63e7d7b9e40fad28581c64410ac76bbba31171a6e99f21a6bd45aba46abd2a5071d9bc549d2b7564e3e9e440e1e6f9bfe036e4b9
║  b8888a4f17a48c2a3dc8a8cd02c09fd7fa8ee947fc16cc030e11ce2fab3f153da9ddc5780caafee662f258c9ae17738235e49ec1eb82ec353864bbb66f231bca
║  27240187e81a3928fa91b6385cfa53407f7351c3569db5ce960809a1c48bacd8ae0e7406e43d0cfae77545e5766f9b99b255406dcf7f76466db65daf8f31df36
║  577bba11f0c6bd6fb2e23bebd9a6dc3fa6bd9012a8df18b805a0ca15802c5519e9f07180bcf2c747bd904b1778f5e8e8f498b4d9b2d7b70ef0e35af82e90cff0
║  00f8d5b4360e46008fbf6f6fac01105a73c8d39b269971e14e29ef047b0d5cd6fc98c2b4d8d0f434d23627c3e3c1c5634adbb600bb6fd37df976f97747b42b63
║  ab37e87274bd98980d6f171a1ff92c46c4e2c51b743281b6b59c30ea0c8e204ed9fc2f7649a073da82a102115907d143011065045288a19a8d9e47a8c269296e
║  c5029233c139312f46a1eb5af985faa881caf2cbf0a80341756095629bb015df921fe1ffc6dca604a662b19c7da15a238609b6993a9955d7ca0e53a3140b96ba
║  9a561394bc70a13eba35892ec5a673ba92a02ce4748c49bdb9e87262b0032de21a2ed550a745e57835cbcc88a78c76a523efe165b0ce8ae1b6745ac4d1c47d9c
║  79fdadbe78090d7623078e578e6ae1de2fbe4b8e6591741436003f8626330b5eb40feaba9e5bbbc077fc0a69cf44a729ccbc11019e16bb9cbe2f61d4ae0c55f5
║  9370dfcdc3f5066dedbc6a600be8f5800d36a29ea5867da2a97ffb3bcfb821ee3e83042d936a3d729af3c7219b894b516c106a2718d0083186c50e7168eee41a
║  cd2394dce136227032cfa2177ce38df238d05b602705cc971fe92c0ec4ea974a244689539657b2e6073da7d9f68e0058a6dcab2a2cfb26663744d48966da993d
║  06442baeee9c8f7a73a409d24cd00e131dee0d54da085b17b1301098a90520a08825396ca29c6227d1c887a46b7da7422bec7a269bc490e8fc92f4762bf66f0b
║  15603407ff3a48fb557638f1e6aff85071df7f003332c21cd02d950234d5f8e44b053d823d906e1c0a50fe809c33f1038abbfcaac71284067fdb7f0916bd354a
║  d142047b1b529b518f6642d45db135202ec93c7ad153d71d1a08cebd6a13a39c112ba4ccd53622f6fdbe4b76a50f84a17af96d84b6929dad2154c51a96640107
║  25e30741b3a83142552c32fa0a58f3c2b53c8bf8b9fc2acdf7586f1fb0c876846715f9d1e0417094392a26b2b83a32350f02f5a7b1031f299054da0cb657026d
║  37dd5a298503c9b85f08db264a4fd033d1d1ce23ecdf014c51afbd157d837c008777bcb0e384f982e0e38edabcee0b98261ae5e995348a3ea1b57a23c2869d30
║  0b1340e12ae098e4e52ea0ac3850a9fc1ce3331f30e44ce7143e096bd1b003b8afa89d45920b42dce0fc2c6437fa3ffca20d28b3cbdf4c433fc1bdb7bba14087
║  73dfbc1f1c7f3cd0d603b5009b45bcf42683b500be0e0f883dccccc2708532fb5305a149fdfa225c7e0897c4833187751736e186dd38bd1c75d1e45e1a93070e
║  814f264e1fc94f4dd3783cace8edc7bda4ad7af9a2f9f596ff63c66f3a69fb1f5b10bd7ec37044041b2ce88a3d18a8164921ebbab2e127e015d44ca1cea10fb4
║  ad9d00f513ff25d0441757c26861d105d9fb3fd3fa2d44c9104ff8a4a87f317153a5955d56c59e70d96eb0afe9b53717e129be3537aa94ffbbe80daba92fd920
║  1b38ac941b1ba5463ca49f3a0ee66f602c4466acb2642d7a41c0e8c7f0d4d742824e4e811a54f73b867b9367442c9b64f4df04f1d15b5bceecddada23f0f5281
║  c1cd3fa84ae6f6e1f1c1d363f3c5ffde106b03b61f9fe077073a462d3dc6ce070a6a750b94ca978056b2d94f955ed08de504eca00691847d42e9e87d5f8ab971
║  fe34742ff8ab85bcc8010b9b37212cac5cc8f6381b1ddb33f56fa5a21388b348eedd1c9a2dbc660116a125db8e02525b90a36fc131318cec91dca979be54ba5c
║  78220510215df9edae33f361dac91bd945d97fb533129c4fe82f7aa2645a7772668a545773b0c1c077ef3d125c81d0dd59d476c904d21d81ef85fb5ede3bc387
║  9dbae6c802e1f4d35774999167f692258049c8649268ce84093e2c0e5aa4d05a8233dd547f68b781b39346f1978846c7ef156ecb3ee6a9c7346c7a863b6cc280
║  383249bbc5c343f30ebb5c23801859667b2dc97669e8256d32210628cf530d4eff19e21f78df039a163c6595c5d3fa2c60da7898faed35cb1cfc471dfa67035b
║  1645d183ef56c80308e5a2e6541627fa088d3b9f7fcfaf7cd54731efdc68033b073f5f901468acac652032ac7c1ab008f1c156075c36dd78ea645f330d318080
║  bb4bb566f2685d110c1da11436c5ac471a305efcb7188b569fcb79a22f7b113b9e957066915eae236a2c6b330ec49afecfe9a948097aadad16b9732f37621b3b
║  35ed8984b9259584f3ad0ad9770240a3c0903d43f25b47410fab17ce7cd3f7b241522d10026c75d36fb4233904d1270efaa644378ae354766f866e2559a3a764
║  ed51af68d58a452a007b3d78e9546083d229c5e141de1ff19d3dc8600604363c1c394d26c7dcb4c3cba4ff7aec941baf840e99d277ab5d6decf46055bc158442
║  a4c78da8685acd0afc52088e49fdb7dd1c9c9b50685de853ead92e85b90a1dd15c165080eb4801024c3ac2463dbd84a4b647e8f42bf71779756f9f14b779fd5d
║  b6c2609c895d7bd326a445b621afa62319a6c0fb76c793cf674a464a862e4753d2556a2e290ab64d9b5281eeb8d7c9dd1cadbdd0c827d60d12d41851225c321c
║  ffd6adeb7aa5cb3d6c0f03c54da3152868ff691bc14b04a40290d8b1c2a3cbce4a01484d7054b5a32d4695804542a4fee51fcb8d2eb090c0a63581f3318fe023
║  84e10fa2b5810b5a3a8d91bee5e7e2d52d041b7f9fdc137951eb9b9b31300c8c8859b4edb639b507e66e117c33758418c7949aaeae1f63df074920bce22912ed
║  f55ce32692135f1e26859d7787d91408ca35a666b016288b34d8a903b76a482e41b9687d5e6a1b344fc915abf25cbfd26fc44a384717f1172a8764d5c788d7c4
║  fd107037d798f7b0f0ecc53e4255e9806e64923e3b17dba5025676a263ccc5d38824559bc8fcf1e0cbe8d4f8f6e781fb4f00bb65b38e94916cf93a4a114a3e60
║  b907a6a9b67f3b550117d784cf2445bd8a43ab44a38a1192256993ddda551f2da1b0f2458665472800b8fd37e6240f8ff939bd19e5207c39b1a833d303ce1338
║  89fe5f429444d17086deddf4e7ca53000654143aa0cff1a70ea9ba87926fde105245168f9aaa1b474bc42648f967a8c5c7f2cc075545b572c48b655776340b29
║  628394181920bb5f4012341188698ba305b8ebeb0ff64603a60d476aefcb4b795519444dfef106dcfa3b7efcc2f98ba99e1fab7447a483d32d7217eacd2ea6e7
║  5e353115ada0a288a0940809cbf213c46a5b80404024e875c1d503e3cac89d6d28a4921776dfb9522b2ff2b35b5ef757d780ff75ced180599dc1e508b8541090
║  9a47e9dabb6054a6e38140b46982989ea73b0b4dc1e2bd26b5cad3cd09da2f684c7416e6263b7fdf4c230da26bf787f0490df8966944d2cffa182e4f3c48ee15
║  cd40c0330e346df5caf6701d612bb203a7189d149859c1a08294949439b1c8b91e1d4b801fce388314a2996c6c3dd138a651bf3537b0aab3e81e599e637d4b2c
║  a4e333c1cadbf8b115ee7f4a77809a1a6cd0a1c8af425fa52903030f1d0cae75033c38a46f874dbf7611a1bf468099e5e1ad922559a3444027a571d144853d65
║  b75d3df640d56d2bf6ea1845cad31ba4b40371dd3dafade137819f06a735c22306d0c38fe6d54dbde14d3ae5ee4d545b4e82b9263225530c3e4a1380b0206f7a
║  be58453dbc7eda98721c6f57dd13acdf843c611e1a1b5694c4f2204bdbaad23fa604e9fd102c202ac8e4731b27edc8af45daf76c6e2997552d26b083bf3591aa
║  08227ec7b95f8b999c4d39d8dda7d8c787ac82fbabaa7602f0ccecd80b000f1d9cf02a3abe8dbbc356387275a97f7e6f5b5d5e26e0535fecb5464f367be886ba
║  82b06f931a22410f814f0bfcf73f791c1b9d010a420b84d298bd389227b956344f0d88c74caee7f63bd1909dff798f3ff2faa5e7402efca15fef876f9c392aa9
║  1f3765324596f594c0af62b47ee9e89ec7bbf4ccd7f9bcf682f9878ea1cf8557c725dfc77f97346b5bb1d385998a214d9220e63b984cc334b9f066a9ed7da4a6
║  d938b9caa5e519cdec77bcdfbcc187b3e4d062cd8ab26baf7a382b660ace67d9d7067eed0a252bfe6d8b0d6da874acb407506fb6ad457c9d00f9041c0f47f21d
║  4abdcafac873cd849e3907b50c978d2dd12e0b33a40c14f0d1587e1f963b1ccfc6b6ff269f3b9ba8061e5c9a4bdffbd9b4f2873bfceee0ffa9ea9e0d1a1e37ff
║  8dbe8e5d5f6487098312e59d31a5d4d74fca1d5f82c6f6f5e13354f497a71f75e490002a9e0723e7de77b25e5582be82a6fec5b0f92e74c8756f1209c448db1e
║  2e93e0d46863fbaf89c031cd0dd7480f93678c9cb4b87918daa0978c0b83f87981e7f87d988f0d946a3b4e2e3f41dde68a4c81b21d66acdab1e8d988fce8826f
║  b26c0f34faddca959e821e8b17d7d9d5b965d734f30459d206452d6c35182d446c9887a522d3b33bf1e1326a06a8e4f34d6f65f4144135293b30fb5d09e66e9d
║  136179f3d49b960b4e1609f67a8229f2c8222a8b4e27162ea28cbce160096195648b14b8618ceef9285179f75dd992796089d3f30992f2d935159ea5264cb1b2
║  0bfca41e5c84b33a8e815d48c62b3e16e5c0e99ca02eafba0394f53e2226be8276bd26ace250f7465505800cd997faff652b0ad7b2faff50bd674308a33982e9
║  9faffef16ac1a219d56da2a0786b577e9376e26b359fa77c372bd05a052f71607694f006088f15784bae9372b4abbd42e6de2c2ff19f95f8ae6ab1320ef146d8
║  5912e9155fc3ad479545909c0e1b3d698d7dbb5ebb5b2cedf1f0d045ccb34bd271eefd8e980c1f5eaef460a03c6f5fda15396c2532ceba4ec463dafda190b881
║  c133ec22cd22b91ccb6c24875ca18ff63ef28e8729eb3e6f33c4c2899d1ccc614d5add95437e880c8c82d93aa5a10301c80ffbe0d3a87f8afa242edc53ca487f
║  63b1b5e01f44abbbcdcfd7dee587d8fd2d40455a61dd062b4a60687cc3e2fb08314e515b777ba4a9d2ea18ac3144b3dde6eb0000000000000000000000000000
║  0000000000000000000000040d10161f2a2c32
╚═══ 1 ═══╝
*)
