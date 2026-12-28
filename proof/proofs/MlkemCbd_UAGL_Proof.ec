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
