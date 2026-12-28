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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f760bee63ee81c3c1fcdfea95c647a589d3cafdd440f9cd42f6fd9967b051760565b0a4967caa6e6b006566411358056a5b392acdfa805e01260de5ed973990b
║
║  2d028b4d28f0d03fde28f1970ed20814f00b0b26e9218fc76783935410df19b0ae480c3ff22b3dc63e109c234206d2cce3c60079bb9cb30d2df40f18eea5b81b
║  f6580efe5014bfc47baa4913338e6e7cd1fd49e4ec6f421935e4dc24ebeff2d003343db17dc2c0c04ad63404c2e8def2ed3101b5cf47e79a4e69c1fe22f38a5a
║  acf0337f54e5c052ba94c69693c12a75eccee035e5e61c48a3da217b8ae4bd69d4baf6e50326f7fdd3e7c54b655c4320d52b3a222d362a71e0309cbee3099ec7
║  2129b03a595a470cd7b2290dd640dd4bc113b8cca8c2761d92aeab93a79da9542565344a24c4a69c7909377e163b5da90fa1e89818800fd591e5e3e01077116c
║  097d30bea10bb98bc8f3f8a3782cac62978e70ff316154988de7b9aa5e89927a31430fa90d4105b41a8998e32e3da0f8625b01ec5a7f07ee4e01c52f5b32fb7e
║  cdf06a782bfaa3f4f08d170b99ebbe813aee9fce30d082808958a05b6e6d09ea3f612a38fcf6788560667288e51b926468b275a1e4bb97ebed89e8d32ffde210
║  5f0ef7a56ca3ebf4667fb66ffa72bfb567bc7635672e7b860194b8c4dcf856688d8902727a5698799b2089db7d0deae887a7196905df349c174d613c2f36c88d
║  95f6863afa85c04e6060410a71b68757a499f85cb17b4d800a80ed6a46fb916e0977ce3d334caf10c05f257fd8a5f8433c9ec77ebfb03bec9ea4372b29a87471
║  c2bdd8e51ec548b3e57beb3e87a382a99b0da423cc9c1b5500c238cf0ce731454d343c5d078dd87ea1b74a596c20bc4555fca0595ebc4cb93fda315147c33f7d
║  0cd6e5c7c460a9bc04f5d5fe8f1ece04d9456ef99ac16a1bc27f3674bb482334feb0dea732cbee9b985fcaceb6696fa1cded3136265d8ba73d89ea458a265b60
║  a2d3faf20fd60a59f69007f603d074bc8b3a0a3ef98f5572c5a08ca78b076818d79cd189d545a7a3a2eceaea4f8238fa57a2f01283cdacd53203616c25e24cee
║  7695653d0b7f81dfd87681335428b3df7b74f8c2afc1f6176fafd7c530217b262773817df058e18a12902a801700ef7482df85cc12ca35b578476b78fffc3f6b
║  8b1a2316b42fc3b8b3f0bfabcf086570c1fd344e96a4786f33615962b3f0916025cdca8d1842d9c3ec9e125b97360ddf38afc10b85642b9a6c7f6a593dd70010
║  ced9b11247a4b8365e822abec4b582c6c44d154eab354e7357bd505ea9400d45977dd40b67795b42dd6c6ddb463e9dba487952a361951b91c0b975a2ef43df96
║  ac7cf216b5f8dc8c16627c193e75d73a16d08f16ddf322dec4d83c5c0c170313e9331b5f41a482958d2574bfdf5d796ea7b2e1cac1604f1299c2803fa1a7edf4
║  97e65614901b401b6e2dc90d79b109e42b34ee94b8887bb6c126f20f7f19ad19922cfbab52daf0cab53ddfb68fa578d898b78c45c76b221831c80ad694285806
║  7e06af727b8d5688fb6231b8781434ea4af48adb53cac9940ed5f58a11b5431889aa19b1f230131a97571201fc8479a0b259a9e1c36e1db7d60481a9db909411
║  e1841e0d64ed87af2efdb53a7409e8ffc73443997efe58581d8cbabc229a8f10359d6ae4fe75ae74b3df6416c845916995a64f6e0a4142b4fe940b3812b7156e
║  f4fa9e8c50b1262501a141c95ed2745b78f8594a0ab9df96fa4bee50dde3bf10cc688a45e25e947fac25536eef242747976311d1f48c92115adc8fb627837f2a
║  2c5b871bb54873c3228408953a6c2055e525cf161c2a31c00c8b8f87fa972637912b01ff10519748d7ed0e7e801123c2aea6934ab41011b5a1f2c4a95d6556cd
║  f18a79ca8872f0696c50c56aa9538b2bdc93201953f42a2154f01b5cd9c2dd1812b9e40d7e5e59940511ea8ae44912044490a6e8062c58062b40b606deab5c42
║  dbe87d76eab4f0b633be507efafd07de4641c5ea3bbab92f06819c1f8e8808da51fde38590973c385370646c7c3c44eb2b3615c5138bb96eb20891d226ec4950
║  c9cf875a3750bdeb90576368ad9b2e218334dedfbfc27fe1997d6d7ee0c8f1e853370bbaef57f17a61612d14d12c238d4f7fb76b39a22edbec69abe6c2653fe0
║  c3b658377f7ad3c057b9f4e1c9453175dc026749f60b1a31b18a76136618b0f9dd7d6daa4dad4ad1bab497036a9a591f6c65111dc886e242785f214541326e2c
║  a515c37f142296fdc64877a71e176b0c8c6b3fe7a07c5211e86e60eb8153a95b0d805f9129b7857bd1cedb5db5a3a1ab48ca6cde30ef71fd08f7bb5e028ffd72
║  9335295eabec8b2b88d72d5ec9295cdce7536e9e877dc7bbf24874e9b4d1c8c2706e11506b1d9af8c12b39959ef2d8f28a86942eadf38165d1158b9121e66c8e
║  7d6dffaa4cc5b7d100cba949db140bd14f86d46da731c955c2df3448f5f7ac463294387577952044669e9eb3240dd8ca9411d3135172dc951ea7b8f189b29162
║  ca61522a9799815ce7528d8003e4e7f5770ba3645bc8ec01d1bf4ab28d1cd8d38ab6f7285c2a23b7f04064bd616db6cc8a3d608fbbf80591be1507e6c63c59cf
║  45415999f062c539af6d9f362426a0a7b16241ece0bcb05a46d015ff186f805cf2b79aa562e6d48e8e75f1c0b64d0bb8285450a8e1cc0e6f7d97e553f08f1883
║  f7129ccf8e487843704f56adc710d43933ded907866d5116a51e9a3d6e1d9e68ae24dd691f52d633e058eea4eaba75fd39486ab474152a3140f1f256f6fea050
║  0434bb248db9aad625fa15e9e18daf110c44acb7d12a7621298174d6b4f864fd1fc07e5f098f7e12a68cd26b6e37033d066b0b9cf29e9e7cf519db6a3cb44413
║  b0e6e85d8002985419b8f6712ea1e8ae731e75184c14e7a1beb2e088801b5b62b7c56ab6cc473cad8a4ad7f283fa2672243393cdf2c4faf133e8c7d412a8a74e
║  ad9043075a8479e2ba4198fd013c7461471d113cb450c0b0f582a0d4cc1e28930672056395c9ba8aae87cbe0b57b91c076a4b63ab73055ee3e73e347648d0f6e
║  7b1f86a0e37247b6afc867a2fef9b15b2f43cbff86ae6239bec49c5e072b551e263e87bfcafe8c5e3a25ae98bbd3c9259bf5f955627232d3cf421fcc46057081
║  00a1bfc12128b35ecab9868b425a47294016cdb0469b4e007abb825973759e537573ccd5ebe577e271d63ab18c5604ec443a495b70057bb251b99fb60fbfa06c
║  58f0487f383468d5b9a36677a4e60cfca2b9c6df7d25f1ab20026d318eb116a5f4ca700c002b6fddea480cd0f7c24b3f395435f62f3e4a88de9dd71ebfc00d33
║  84ef3916db03fea1096bead0c65e16552b02431f65a681623ea402f9308645032d6bf9b3ac965901accb62048412e0bdd3227dcc3f80cb24c8e40b711f4f5ce9
║  3c173dbdf4c24570da9ebb081f8f4e67586dfcb842191db00641868a855198b7b653241b18e2993cc9fce8e76577a34582aa44cc632a6bf5f86329ac0dcc7b4b
║  bc682d9783c61cb1fcf1213935d639e5a20c0d027ead981bc74822fa3e0ffe70911d2317f6e5a8d560fc3324445e69b635fd3761dae1a3ddfd395d7b4a6a590f
║  163270b36b23b243d959fd6bada51857fe8e8bc93e2cca3357df9d5f5ea5eb558ddb20d9e6248b6baa718574924a7ce68617e88b8109e988f85dc60cdebc1a98
║  61a72c4cbcb9c4d925dc059ccbfb3a5ada5f32de371bdba3fc76f6cc139fb91af157c3c741773ec6f2f69ae7c6ef460c9265c3aa804c489b01068e0d83125634
║  326018a9c03eea56302e5b4e54b253a79ca41fe6a1874f3877ddd5f3df35565c2923fb5ce15934edfa0eede8a63d4a831251f45b470caa343ca55511b0538cff
║  082a9a079e71c756bc3675dc026d4b03787402098b540e36171400d358507b8e3391f64602a13a7f545ab4b4247dc5b1fbbbc48aa1c37e70afb69b3244fce43c
║  17bd507aef428ea59058df5be1d70e3ef06a6b5c8b3699d4dc11cb0d1f542b00c8ff186c36b5fdbe32b27dba70d9b04e92aa6035981cbd30099de489445e36b2
║  aae8faae279de89c3d38f7d749014ec4e01d4951e22c9a05412191c904fec67c20957baa8719543fb048d3538f5b1da263bf51d7a7fcb0cde64340856422d771
║  97676cee37d8fc4e53980d67831ccf73a1af904dd093e2fd49d9cba10305a33b07c363423670d79cda19fb92f2da4a0d612015fff55d6c0d23cdabf61eedd047
║  0bd89c422e16f0f4a1b61020f75db431fbec50314dfc91a5f1ba99e2ac609203b56aa1fe103f9355eff2b5d2467037251f0c7bf94247a33928e763657f8de088
║  b759ae3ff6fcdf2ac1738789f81184cf3f8775c18ff03c84f3d6977131a32e2513c46f6cc99988b11752dd027df4e1b55f1b34b37c5086e754e07af41a1152da
║  3188c4b23b91ad1ad00d01b57328c3ad6ef29ceeac0dfff40b3b1e68a0a56c7a3d2d6bbfb29e9b9cf813701bef008ee83bf74a7c115a4ef83d9a1dea41b19fc5
║  2e8e5cb5d2fce4575ddffdeefe6ee2bf89769a241c78aff075145844ea4840a2e915f5a951fad533f653d0d1d0fb766b8c4663ed09a147869755247075f88ca7
║  3cef6959e6de7b1e51603fb615ad68b9c14eb912cad9b21ebc2a9911293afdfcf9802b0fb048ddb0ab1f1e640713413ceea7b5a22c1b37645a44cb5a766beceb
║  36bf807c12f96cb93d873c4ee0f033f7e5b2b27fe61f0f13450e77b485315bdbaff19ee540760331f6fc11248278ed686c0e5d0d95501d65556c83598ea34ffb
║  b9087b5fcf865f6cd5b3a7b358b2b9409bcc9300cde621a58acdf6f0cc0404264a332ab0a85d4347ca819afc490808f1d5f227f6c479bac568864ca992109193
║  4a1adb70f0defda633c223e484488561c52816912451129e17b3153187ab8ddeceaa04b39172e3d8d93c077f00a274878901c3537337d98b43fabce0895048a3
║  30ef3476acb41f2713d79521eda48b61317950e5ec4ac345c0fd56a8be9fa9675ea5ada9ee2b2f99f50c39e173183b3c4bc967ddb2772795347d6e2582639e68
║  1e4b442a8f0991b8d6feab58c191ae7a45db115cdd5b1bbcee6178a493ef8282ab76e0f1c24f455e11985c746ed5a8d9036f4315b37084d693071be4c460c627
║  7dc508f5b11abbe2ff470c31f9a9181c8e438aad8e665e2fae91abee930905447d0dce3632907c78cc554591bdb3c419242e70699b1872ca1fd1eedcd5009bc2
║  a36e1b75e6b9bc461e8e4b8b17efce47acd41661c529fd697dc19051712a12f0fce11bb6b8c41dadaafa167ce2f9cdb6683b7b1e4c68ef8a3c0768e1bcd94c7e
║  25b0f4062155c006a6122c5d325d3cf4c0f65a75d2d7f533fc1f8bb613026fb12821a0830594c05d1daf41da4a0e801a9649d4dd7f8c6d761b98df8003ef2efe
║  ca683e539e64145707dffb49b46cde885e264fe577d910544c15bc2a2d43334dddae24e40a1b1661a590f1e07e0d2b7c2ac385a7862a17b85c0b8615850479fc
║  f5e62e67ca470b832a7f9b6855626656fb21831e80e9cd79995969a3404e8559441087eeadc7b76e9338a8228f26b8cdd2ec3afed30e587d5929746f86e8521c
║  5f0402c23b6493dd9640b51a6298b33803fbe74034fbf490e0b9bad3e53bc626836ce2939584a4fb05cbe62037bd8b2033ced120243107e61b3ca0458e2bd355
║  3bfeff34a054a7dbafe30364eae489346c8975daf6300a9757b00e6080b9c2de9a2075f739ea1933ad425072ec4456505f9eabf2493b16ea6f547772e8319e16
║  cb29bd28127a3aa805cb6585435b6017938fb85fd51521cba7cc1c57ef71a32f9f54b9cd064afee1eae593b19823a3541259634e95d14a39f821174cd69c926f
║  52c391bc5c12eb41b001dcf9656ad2e4ad8dbc3b4a8ab7861bd23a7894f205e0ecaf721d38b3ef3aaaeb9e31ccbc1217ffa5d39307a0089383b656227fd0d51f
║  a1ed8b5df44533a1399588f52b86e8bcbec07bfc51eee158b7a5bf2eef709d41e0677c013e3cd1282ff77d3f45aff9833cac55322294f162df07755c087f383e
║  afdf6e56d1fa53aa1b4f4fe0ef88d87c21862625385169d4076941925a93d20e4f595a06b63a25d1b917a524ce15bb8751802e06eb533db14228cccc277c68e2
║  efc8517045e506af3697549639fbd6a15edabd665fcc9a08a60d4f02a97093272c15392a41502a98d048723105fa3faf8fb919d107729a007136ce01c606586c
║  d5f98bba056c1d3faa579a36bee8a469d25db9fc342b082090fa0b20b0ad8044e064218cbfd0fc11a3e18a8f73f9b5f6e09d28410665d319cb2ca900cc67203b
║  66553eb5bb594dfd64def9d9e45a3bafbffc55630789090931e49b0a37a1b28cda9c3e87689f9c81f5508a633dd41f70a534ffdd1cc44c2f2390793ae889c5e0
║  75efcc6d3be0044127fa991f56796cb96571497b0c16cf0d80b11bba6fb5e4b0de855327464c9b8bba8b5271e240b3d1dc57ec08d8a8aa95bdda7433b7050f3a
║  030f191a232e3573909dbecee2f760d0f3071039c7c8cbff2c3a3b6a7787c157878d9fc4ddfc4347aedaf5fb496eb9be10292f3748a5c0e80000000000000000
║  00000000000000000000000e11181f262c3038
╚═══ 1 ═══╝
*)
