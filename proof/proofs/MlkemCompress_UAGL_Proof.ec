(*
UAGL ─ MlkemCompress_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_poly_compress, mlkem_poly_decompress, mlkem_polyvec_compress,
   mlkem_polyvec_decompress against Compress_d, Decompress_d (Spec/GFq.ec)
   and ByteEncode_d, ByteDecode_d (Spec/Serialization.ec).

   poly_compress_h     bytes of r = ByteEncode d (Compress_d a),
                       d in {4, 5, 10, 11}, -q <= a[i] < q
   poly_decompress_h   r = Decompress_d (ByteDecode d a), 1 <= d <= 11
   polyvec_compress_h, polyvec_decompress_h
                       the polynomial result for each of the k polynomials

   Both loops move a bit stream through the accumulator acc: acb s acc p n
   states that acc holds exactly the bits p .. p+n-1 of the stream s. *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
require import BitEncoding.
(*---*) import BS2Int BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32 Array128 Array256 Array384.
require import NttTree.
from Spec require import GFq Rq NttRing Serialization Compress EncDec.
(*---*) import Zq Serialization.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof MlkemMul_UAGL_Proof.
require import MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* ByteEncode_d and ByteDecode_d as bit streams                               *)

lemma bits_enc (d : int) (f : int -> W8.t) (xs : int list) (n : int) :
  0 < d => 0 <= n => 8 * n = d * size xs =>
  (forall j, 0 <= j < 8 * n => bbit f j = ibit (nth 0 xs (j %/ d)) (j %% d)) =>
  mkseq f n = ByteEncode d xs.
proof.
move=> hd hn hs h; rewrite /ByteEncode -(BytesToBitsK (mkseq f n)); congr.
have ha: all (fun s => size s = d) (map (int2bs d) xs).
+ by rewrite allP => x /mapP [y [_ ->]] /=; rewrite size_int2bs /#.
have hz: size (flatten (map (int2bs d) xs)) = d * size xs.
+ by rewrite (EclibExtra.size_flatten' d) ?size_map //; smt(mapP size_int2bs).
apply (eq_from_nth false); first by rewrite size_BytesToBits size_mkseq hz /#.
move=> j; rewrite size_BytesToBits size_mkseq ler_maxr // => hj.
rewrite nth_bits 1:size_mkseq 1:/# nth_mkseq 1:/# /= -/(bbit f j) h //.
rewrite (nth_flatten false d) // (nth_map 0) 1:/#.
by rewrite /int2bs nth_mkseq 1:/#.
qed.

(* value i of ByteDecode_d, from the byte sequence f                         *)
op dcd (d : int) (f : int -> W8.t) (i : int) : int =
  bs2int (mkseq (fun j => bbit f (d * i + j)) d).

lemma dcd_nth (d : int) (f : int -> W8.t) (n i : int) :
  0 < d => 0 <= i => d * i + d <= 8 * n =>
  nth 0 (ByteDecode d (mkseq f n)) i = dcd d f i.
proof.
move=> hd hi hn; rewrite dec_nth // 1:size_mkseq 1:/# /dcd; congr.
by apply eq_in_mkseq => j hj /=; rewrite /bbit nth_mkseq //=; smt().
qed.

lemma dcd_bnd d f i : 0 <= d => 0 <= dcd d f i < 2 ^ d.
proof.
move=> hd; rewrite /dcd bs2int_ge0 /=.
by have := bs2int_le2Xs (mkseq (fun j => bbit f (d * i + j)) d); rewrite size_mkseq ler_maxr.
qed.

(* ------------------------------------------------------------------------- *)
(* Compress_d in the multiply-and-shift form of the code                      *)

op dset (d : int) = d = 4 \/ d = 5 \/ d = 10 \/ d = 11.

op cmul (d : int) : int =
  if d = 4 then 80635 else if d = 5 then 40318 else if d = 10 then 1290167 else 645084.
op cadd (d : int) : int = if d = 4 \/ d = 10 then 1665 else 1664.
op csh  (d : int) : int =
  if d = 4 then 28 else if d = 5 then 27 else if d = 10 then 32 else 31.

lemma compress_ms (d : int) (c : coeff) :
  dset d => ((asint c * 2 ^ d + cadd d) * cmul d) %/ 2 ^ csh d %% 2 ^ d = Compress d c.
proof.
rewrite /dset => [[->|[->|[->|->]]]]; rewrite /cadd /cmul /csh /=.
+ by rewrite -(compress_alt_compress c 4) // /compress_alt qE.
+ by rewrite -Compress1024.compress_alt_compress5 /Compress1024.compress_alt5 qE.
+ by rewrite -Compress768.compress_alt_compress_large /Compress768.compress_alt_large qE.
by rewrite -Compress1024.compress_alt_compress_large /Compress1024.compress_alt_large qE.
qed.

lemma compress_bnd (d : int) (c : coeff) : 0 <= d => 0 <= Compress d c < 2 ^ d.
proof. by move=> hd; rewrite /Compress; smt(expr_gt0). qed.

lemma compress_word (d : int) (w : W32.t) :
  dset d => -3329 <= W32.to_sint w < 3329 =>
  let t = u_add (u_sext32 w) (u_and (u_sar (u_sext32 w) (W64.of_int 63)) (W64.of_int 3329)) in
  u_and (u_shr (u_mul (u_add (u_shl t (W64.of_int d)) (W64.of_int (cadd d))) (W64.of_int (cmul d)))
               (W64.of_int (csh d)))
        (W64.of_int (2 ^ d - 1))
  = W64.of_int (Compress d (incoeff (W32.to_sint w))).
proof.
move=> hd hw /=; rewrite /u_sext32 canon1_of // -compress_ms // incoeffK qE.
pose x := W32.to_sint w %% 3329.
have hx: 0 <= x < 3329 by rewrite /x /#.
rewrite shl_of 1:/# /u_add -W64.of_intD /u_mul W64.of_intM'.
rewrite shr_of; 1,2: by move: hd; rewrite /dset /cadd /cmul /csh => [[->|[->|[->|->]]]] /=; smt().
rewrite and_of 2:/# //.
by move: hd; rewrite /dset /cadd /cmul /csh => [[->|[->|[->|->]]]] /=; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_compress                                                        *)

op cval (d : int) (A : wpoly) (i : int) : int = Compress d (incoeff (W32.to_sint A.[i])).
op cs   (d : int) (A : wpoly) (j : int) : bool = ibit (cval d A (j %/ d)) (j %% d).
op cby  (d : int) (A : wpoly) (l : int) : W8.t = W8.init (fun b => cs d A (8 * l + b)).

(* the 32 d bytes at p encode Compress_d A                                   *)
op enc_at (d : int) (m : global_mem_t) (p : int) (A : wpoly) =
  forall l, 0 <= l < 32 * d => bat m p l = cby d A l.

lemma cs_val d A i b :
  0 < d => 0 <= b < d => cs d A (d * i + b) = ibit (cval d A i) b.
proof.
move=> hd hb; rewrite /cs.
have ->: (d * i + b) %/ d = i by rewrite mulrC divzMDl 1:/# divz_small /#.
by have ->: (d * i + b) %% d = b by rewrite mulrC modzMDl pmod_small.
qed.

op [opaque] cpinv (d r a : int) (m0 m : global_mem_t) (o : int) =
     frameN m0 m r (32 * d) /\ disjN r (32 * d) a 1024
  /\ (forall l, 0 <= l < o => bat m r l = cby d (coefs_at m0 a) l).

lemma cpinv0 d r a m0 : disjN r (32 * d) a 1024 => cpinv d r a m0 m0 0.
proof. by move=> hd; rewrite /cpinv /frameN hd /=; smt(). qed.

lemma cpinv_rd d r a m0 m o j :
  cpinv d r a m0 m o => 0 <= j < 256 => loadW32 m (a + 4 * j) = (coefs_at m0 a).[j].
proof.
by rewrite /cpinv => [#] hf hd _ hj; rewrite coefs_load // (coefs_frameN _ _ _ _ _ hf).
qed.

lemma cpinvS d r a m0 m o :
  cpinv d r a m0 m o => 0 <= o < 32 * d =>
  cpinv d r a m0 (storeW8 m (r + o) (cby d (coefs_at m0 a) o)) (o + 1).
proof.
rewrite /cpinv => [#] hf hd h ho; do! split => //.
+ by apply frameN_store8; last by smt().
by move=> l hl; rewrite bat_store; case: (l = o) => [->> // | hne]; apply h; smt().
qed.

lemma cpinv_end d r a m0 m :
  cpinv d r a m0 m (32 * d) => enc_at d m r (coefs_at m0 a) /\ frameN m0 m r (32 * d).
proof. by rewrite /cpinv /enc_at => [#] hf _ h; split. qed.

lemma enc_at_list d m p A :
  0 < d => enc_at d m p A =>
  mkseq (bat m p) (32 * d) = ByteEncode d (to_list (compress_poly d (liftw A))).
proof.
move=> hd h; apply bits_enc => //; 1: smt().
+ by rewrite Array256.size_to_list /#.
move=> j hj; have hi: 0 <= j %/ d < 256.
+ by rewrite divz_ge0 // ltz_divLR // /#.
rewrite /bbit h 1:/# /cby W8.initiE 1:/# /= /cs.
have ->: 8 * (j %/ 8) + j %% 8 = j by smt().
congr; rewrite /to_list nth_mkseq //= /compress_poly Array256.mapiE //= liftwE //.
qed.

(* one coefficient enters, one byte leaves                                   *)
lemma cs_push d A acc (J : W64.t) p n i :
  0 < d <= 12 => acb (cs d A) acc p n => 0 <= n < 8 => p + n = d * i => to_uint J = n =>
  acb (cs d A) (u_or acc (u_shl (W64.of_int (cval d A i)) J)) p (n + d).
proof.
move=> hd h hn hp hJ; apply acb_or => //; 1..4: smt().
+ by rewrite /cval; apply compress_bnd; smt().
by move=> b hb; rewrite hp cs_val 1:/# //.
qed.

lemma cs_pop d A acc o n :
  acb (cs d A) acc (8 * o) n => 8 <= n <= 64 =>
     u_trunc8 (u_and acc (W64.of_int 255)) = cby d A o
  /\ acb (cs d A) (u_shr acc (W64.of_int 8)) (8 * (o + 1)) (n - 8).
proof.
move=> h hn; split; first by rewrite (acb_byte _ _ _ _ h) 1:/#.
have ->: 8 * (o + 1) = 8 * o + 8 by ring.
by apply acb_shr => //; smt().
qed.

hoare poly_compress_h (_r _a : W64.t) (_d : int) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_compress :
    v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ dset _d /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 * _d <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) (32 * _d) (to_uint _a) 1024 /\ rngq (coefs_at _m (to_uint _a))
    ==>
    enc_at _d Glob.mem (to_uint _r) (coefs_at _m (to_uint _a)) /\
    frameN _m Glob.mem (to_uint _r) (32 * _d) /\ UGhost.safe.
proof.
proc.
seq 16 : (v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ dset _d /\ UGhost.safe /\
       to_uint _r + 32 * _d <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rngq (coefs_at _m (to_uint _a)) /\
       v_mul = W64.of_int (cmul _d) /\ v_add = W64.of_int (cadd _d) /\ v_sh = W64.of_int (csh _d) /\
       v_dmask = W64.of_int (2 ^ _d - 1) /\
       0 <= to_uint v_i <= 256 /\ 0 <= to_uint v_nb < 8 /\ to_uint v_o <= 32 * _d /\
       8 * to_uint v_o + to_uint v_nb = _d * to_uint v_i /\
       acb (cs _d (coefs_at _m (to_uint _a))) v_acc (8 * to_uint v_o) (to_uint v_nb) /\
       cpinv _d (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_o)); last first.
while (v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ dset _d /\ UGhost.safe /\
       to_uint _r + 32 * _d <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rngq (coefs_at _m (to_uint _a)) /\
       v_mul = W64.of_int (cmul _d) /\ v_add = W64.of_int (cadd _d) /\ v_sh = W64.of_int (csh _d) /\
       v_dmask = W64.of_int (2 ^ _d - 1) /\
       0 <= to_uint v_i <= 256 /\ 0 <= to_uint v_nb < 8 /\ to_uint v_o <= 32 * _d /\
       8 * to_uint v_o + to_uint v_nb = _d * to_uint v_i /\
       acb (cs _d (coefs_at _m (to_uint _a))) v_acc (8 * to_uint v_o) (to_uint v_nb) /\
       cpinv _d (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_o)).
- wp; while (v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ dset _d /\ UGhost.safe /\
       to_uint _r + 32 * _d <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       0 <= to_uint v_i < 256 /\ 0 <= to_uint v_nb <= 18 /\ to_uint v_o <= 32 * _d /\
       8 * to_uint v_o + to_uint v_nb = _d * (to_uint v_i + 1) /\
       acb (cs _d (coefs_at _m (to_uint _a))) v_acc (8 * to_uint v_o) (to_uint v_nb) /\
       cpinv _d (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_o)).
  + auto => /> &hr hd hsafe hr ha hi0 hi1 hn0 hn1 ho he hacc hinv hge.
    have hn8: 8 <= to_uint v_nb{hr} by move: hge; rewrite gec //; smt().
    have ho': to_uint v_o{hr} < 32 * _d by move: hd; rewrite /dset; smt().
    have hd64: to_uint (W64.of_int _d) = _d by rewrite to_uint_small //; smt().
    have eo: to_uint (u_add v_o{hr} W64.one) = to_uint v_o{hr} + 1 by rewrite uaddc //; smt().
    have en: to_uint (u_sub v_nb{hr} (W64.of_int 8)) = to_uint v_nb{hr} - 8.
    + by rewrite usubv to_uint_small.
    have [e8 hacc'] := cs_pop _ _ _ _ _ hacc _; 1: smt().
    rewrite hd64 addr8 1:/# eo en e8.
    split; first by smt(W64.to_uint_cmp).
    split; first by smt().
    split; first by smt().
    split; first by smt().
    split => //.
    by apply cpinvS => //; smt(W64.to_uint_cmp).
  auto => /> &hr hd hsafe hr ha hq hi0 hi1 hn0 hn1 ho he hacc hinv hlt.
  have hi: to_uint v_i{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have en: to_uint (u_add v_nb{hr} (W64.of_int _d)) = to_uint v_nb{hr} + _d by rewrite uaddc //; smt().
  rewrite addr32 1,2:/# (cpinv_rd _ _ _ _ _ _ _ hinv) 1:/# compress_word //; first by apply hq; smt().
  rewrite en ei -/(cval _d (coefs_at _m (to_uint _a)) (to_uint v_i{hr})); split.
  + split; first by smt().
    split; first by smt().
    split; first by smt().
    split; first by rewrite mulrDr /= -he; ring.
    by apply cs_push => //; smt().
  move=> mem safe acc nb o hn hsf _ hn0' hn1' ho' he' hacc' hinv'.
  have hn8: to_uint nb < 8 by move: hn; rewrite gec //; smt().
  by smt().
+ skip => /> &hr hd hsafe hr ha hq hi0 hi1 hn0 hn1 ho he hacc hinv mem safe acc i nb o
             hn hsf hi0' hi1' hn0' hn1' ho' he' _ hinv'.
  have ei: to_uint i = 256 by move: hn; rewrite ltc //; smt().
  have eo: to_uint o = 32 * _d by smt().
  by move: hinv'; rewrite eo; apply cpinv_end.
auto => /> &hr hd hsafe hr ha hdj hq.
have hd64: 0 <= _d < 18446744073709551616 by smt().
have hc := cpinv0 _ _ _ _m hdj; have h0 := acb0 (cs _d (coefs_at _m (to_uint _a))) 0.
rewrite !(ueq_of _d) // mask_of 1:/#.
move: hd; rewrite /dset => [[->>|[->>|[->>|->>]]]] /=; rewrite /cmul /cadd /csh /=; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_decompress                                                      *)

(* Decompress_d on integers; the value is below q for d <= 11                *)
op dval (d x : int) : int = (x * 3329 + 2 ^ (d - 1)) %/ 2 ^ d.

lemma pow_pred (d : int) : 1 <= d <= 11 => 2 ^ d = 2 * 2 ^ (d - 1) /\ 1 <= 2 ^ (d - 1) <= 1024.
proof.
move=> hd; split; first by rewrite -exprS 1:/#; congr; ring.
by have := ler_weexpn2l 2 _ 0 (d - 1) _; have := ler_weexpn2l 2 _ (d - 1) 10 _; smt(expr0).
qed.

lemma dval_bnd (d x : int) : 1 <= d <= 11 => 0 <= x < 2 ^ d => 0 <= dval d x < 3329.
proof.
move=> hd hx; have [e hp] := pow_pred d hd; rewrite /dval.
have h0: 0 < 2 ^ d by smt().
rewrite divz_ge0 // ltz_divLR //; split; first by smt().
move=> _; move: hx; rewrite e; pose p := 2 ^ (d - 1); move=> hx.
by have := ler_wpmul2r 3329 _ x (2 * p - 1) _; smt().
qed.

lemma dval_sem (d x : int) : 1 <= d <= 11 => incoeff (dval d x) = Decompress d x.
proof. by move=> hd; rewrite -decompress_alt_decompress 1,2:/# /decompress_alt /dval qE. qed.

op [opaque] dpinv (d r a : int) (m0 m : global_mem_t) (n : int) =
     frame32 m0 m r /\ disjN r 1024 a (32 * d)
  /\ (forall j, 0 <= j < n =>
        (coefs_at m r).[j] = W32.of_int (dval d (dcd d (bat m0 a) j))).

lemma dpinv0 d r a m0 : disjN r 1024 a (32 * d) => dpinv d r a m0 m0 0.
proof. by move=> hd; rewrite /dpinv /frame32 hd /=; smt(). qed.

lemma dpinv_rd d r a m0 m n j :
  dpinv d r a m0 m n => 0 <= j < 32 * d => loadW8 m (a + j) = bat m0 a j.
proof. by rewrite /dpinv => [#] hf hd _ hj; rewrite /bat /loadW8 hf //; smt(). qed.

lemma dpinvS d r a m0 m n :
  dpinv d r a m0 m n => 0 <= n < 256 =>
  dpinv d r a m0 (storeW32 m (r + 4 * n) (W32.of_int (dval d (dcd d (bat m0 a) n)))) (n + 1).
proof.
rewrite /dpinv => [#] hf hd h hn; do! split => //.
+ by apply frame32_store; last by smt().
move=> j hj; rewrite coefs_store 1:/# Array256.get_setE 1:/#.
by case: (j = n) => [->> // | hne]; apply h; smt().
qed.

(* the coefficients written by poly_decompress                               *)
op dec_at (d : int) (m : global_mem_t) (p : int) (f : int -> W8.t) =
  forall j, 0 <= j < 256 => (coefs_at m p).[j] = W32.of_int (dval d (dcd d f j)).

lemma dpinv_end d r a m0 m :
  dpinv d r a m0 m 256 => dec_at d m r (bat m0 a) /\ frame32 m0 m r.
proof. by rewrite /dpinv /dec_at => [#] hf _ h; split. qed.

lemma dec_at_coefs d m p f :
  1 <= d <= 11 => dec_at d m p f =>
     (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at m p).[j] < 3329)
  /\ liftw (coefs_at m p)
     = decompress_poly d (Array256.of_list 0 (ByteDecode d (mkseq f (32 * d)))).
proof.
move=> hd h.
have hv: forall j, 0 <= j < 256 =>
           W32.to_sint (coefs_at m p).[j] = dval d (dcd d f j) /\ 0 <= dval d (dcd d f j) < 3329.
+ move=> j hj; have hb := dval_bnd d (dcd d f j) hd _; first by apply dcd_bnd => /#.
  split => //; rewrite h // W32.of_sintK /W32.smod /=.
  by rewrite (pmod_small _ 4294967296) 1:/# ifF 1:/#.
split => [j hj | ]; first by smt().
apply Array256.tP => j hj; rewrite liftwE //; have [-> _] := hv j hj.
rewrite dval_sem // /decompress_poly Array256.mapiE //= Array256.get_of_list //.
by rewrite dcd_nth //; smt(ler_wpmul2l).
qed.

(* the lowest d bits of the accumulator are one value                         *)
lemma bb_pop d f acc (D : W64.t) i n :
  1 <= d <= 11 => acb (bbit f) acc (d * i) n => d <= n <= 64 => to_uint D = d =>
     u_and acc (W64.of_int (2 ^ d - 1)) = W64.of_int (dcd d f i)
  /\ acb (bbit f) (u_shr acc D) (d * (i + 1)) (n - d).
proof.
move=> hd h hn hD; split.
+ have h0 := W64.to_uint_cmp acc; have h1 := and_of (to_uint acc) d _ _; 1,2: smt(modulusE).
  move: h1; rewrite W64.to_uintK => ->; congr.
  by rewrite (acb_val _ _ _ _ _ h) 1:/#.
have ->: d * (i + 1) = d * i + d by ring.
by apply acb_shr => //; smt().
qed.

lemma dval_word (d x : int) :
  1 <= d <= 11 => 0 <= x < 2 ^ d =>
  u_trunc32 (u_shr (u_add (u_mul (W64.of_int x) (W64.of_int 3329)) (W64.of_int (2 ^ (d - 1))))
                   (W64.of_int d))
  = W32.of_int (dval d x).
proof.
move=> hd hx; have [e hp] := pow_pred d hd.
rewrite /u_mul W64.of_intM' /u_add -W64.of_intD shr_of 2:/#; first by smt().
by rewrite trunc_of.
qed.

hoare poly_decompress_h (_r _a : W64.t) (_d : int) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_decompress :
    v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ 1 <= _d <= 11 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 * _d <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) (32 * _d)
    ==>
    dec_at _d Glob.mem (to_uint _r) (bat _m (to_uint _a)) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ 1 <= _d <= 11 /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _a + 32 * _d <= 18446744073709551616 /\
       v_dmask = W64.of_int (2 ^ _d - 1) /\ v_half = W64.of_int (2 ^ (_d - 1)) /\
       0 <= to_uint v_i <= 256 /\ 0 <= to_uint v_nb < 8 /\ to_uint v_ib <= 32 * _d /\
       8 * to_uint v_ib = _d * to_uint v_i + to_uint v_nb /\
       acb (bbit (bat _m (to_uint _a))) v_acc (_d * to_uint v_i) (to_uint v_nb) /\
       dpinv _d (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
- wp; while (v_a = _a /\ v_d = W64.of_int _d /\ 1 <= _d <= 11 /\ UGhost.safe /\
       to_uint _a + 32 * _d <= 18446744073709551616 /\
       0 <= to_uint v_i < 256 /\ 0 <= to_uint v_nb < _d + 8 /\ to_uint v_ib <= 32 * _d /\
       8 * to_uint v_ib = _d * to_uint v_i + to_uint v_nb /\
       acb (bbit (bat _m (to_uint _a))) v_acc (_d * to_uint v_i) (to_uint v_nb) /\
       dpinv _d (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
  + auto => /> &hr hd0 hd1 hsafe ha hi0 hi1 hn0 hn1 ho he hacc hinv hlt.
    have hd64: to_uint (W64.of_int _d) = _d by rewrite to_uint_small //; smt().
    have hnd: to_uint v_nb{hr} < _d by move: hlt; rewrite ltc //; smt().
    have hm: _d * to_uint v_i{hr} + _d <= _d * 256.
    + by have := ler_wpmul2l _d _ (to_uint v_i{hr} + 1) 256 _; smt().
    have ho': to_uint v_ib{hr} < 32 * _d by smt().
    have eo: to_uint (u_add v_ib{hr} W64.one) = to_uint v_ib{hr} + 1 by rewrite uaddc //; smt().
    have en: to_uint (u_add v_nb{hr} (W64.of_int 8)) = to_uint v_nb{hr} + 8 by rewrite uaddc //; smt().
    rewrite hd64 addr8 1:/# (dpinv_rd _ _ _ _ _ _ _ hinv) 1:/# eo en.
    split; first by smt(W64.to_uint_cmp).
    split; first by smt().
    split; first by smt().
    split; first by smt().
    by apply (bb_push (bat _m (to_uint _a)) _ _ _ _ (to_uint v_ib{hr})) => //; smt().
  auto => /> &hr hd0 hd1 hsafe hr ha hi0 hi1 hn0 hn1 ho he hacc hinv hlt.
  have hd64: to_uint (W64.of_int _d) = _d by rewrite to_uint_small //; smt().
  have hi: to_uint v_i{hr} < 256 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  split; first by smt().
  move=> safe acc ib nb hn hsf _ hn0' hn1' ho' he' hacc'.
  have hnd: _d <= to_uint nb by move: hn; rewrite ltc //; smt().
  have en: to_uint (u_sub nb (W64.of_int _d)) = to_uint nb - _d by rewrite usubv hd64.
  have [ev hacc''] := bb_pop _d _ _ (W64.of_int _d) _ _ _ hacc' _ hd64; 1,2: smt().
  rewrite addr32 1,2:/# ev en ei dval_word //; first by apply dcd_bnd => /#.
  split; first by smt().
  split; first by smt().
  split; first by rewrite he'; ring.
  by split => //; apply dpinvS.
auto => /> &hr hd0 hd1 hsafe hr ha hdj.
have hd64: to_uint (W64.of_int _d) = _d by rewrite to_uint_small //; smt().
rewrite mask_of 1:/# /=; split.
+ split.
  + have ->: u_sub (W64.of_int _d) W64.one = W64.of_int (_d - 1).
    + by rewrite /u_sub W64.of_intD W64.of_intN.
    by rewrite shl_of 1:/#.
  split; first by smt().
  by split; [apply acb0 | apply dpinv0].
move=> mem safe acc i ib nb hn hsf _ hi0 hi1 hn0 hn1 ho he hacc hinv.
have ei: to_uint i = 256 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite ei; apply dpinv_end.
qed.

(* ------------------------------------------------------------------------- *)
(* Termination, probability 1 versions                                        *)

lemma poly_compress_ll : islossless UMlkem.f_mlkem_poly_compress.
proof.
proc; while (0 <= to_uint v_i <= 256) (256 - to_uint v_i).
+ move=> z; wp; while (0 <= to_uint v_i < 256) (to_sint v_nb).
  + move=> z'; auto => /> &hr h0 h1; rewrite /u_ge => hge.
    have h8: to_sint (W64.of_int 8) = 8 by rewrite sint_small.
    have /= hb := W64.to_sint_cmp v_nb{hr}.
    have ->: to_sint (u_sub v_nb{hr} (W64.of_int 8)) = to_sint v_nb{hr} - 8.
    + have e: W64.of_int (to_sint v_nb{hr} - 8) = u_sub v_nb{hr} (W64.of_int 8).
      + by rewrite W64.of_intD W64.of_intN sintK.
      by rewrite -e sint_small //; smt().
    by smt().
  auto => /> &hr h0 h1 hlt; have h := step_ok v_i{hr} 256 _ _ hlt; 1,2: smt().
  have hi: to_uint v_i{hr} < 256 by move: hlt; rewrite ltc //; smt().
  split => // nb; split; last by smt().
  by move=> _ hn; rewrite /u_ge sint_small //; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

phoare poly_decompress_ll (_d : int) :
  [ UMlkem.f_mlkem_poly_decompress : v_d = W64.of_int _d /\ 1 <= _d <= 11 ==> true ] = 1%r.
proof.
proc; while (v_d = W64.of_int _d /\ 1 <= _d <= 11 /\ 0 <= to_uint v_i <= 256 /\ 0 <= to_uint v_nb < 8)
            (256 - to_uint v_i).
+ move=> z; wp; while (v_d = W64.of_int _d /\ 1 <= _d <= 11 /\ 0 <= to_uint v_nb < _d + 8)
                      (_d + 8 - to_uint v_nb).
  + move=> z'; auto => /> &hr hd0 hd1 h0 h1 hlt.
    have hnd: to_uint v_nb{hr} < _d by move: hlt; rewrite ltc //; smt().
    by rewrite uaddc //; smt().
  auto => /> &hr hd0 hd1 h0 h1 h2 h3 hlt; have h := step_ok v_i{hr} 256 _ _ hlt; 1,2: smt().
  split; first by smt().
  move=> nb; split; first by move=> hn h4 h5; rewrite ltc //; smt().
  move=> hn h4 h5; have hnd: _d <= to_uint nb by move: hn; rewrite ltc //; smt().
  have hd64: to_uint (W64.of_int _d) = _d by rewrite to_uint_small //; smt().
  by rewrite usubv hd64 //; smt().
by auto => /> &hr hd0 hd1 i nb hn h0 h1; rewrite ltc //; smt().
qed.

phoare poly_compress_ph (_r _a : W64.t) (_d : int) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_compress :
    v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ dset _d /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 * _d <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) (32 * _d) (to_uint _a) 1024 /\ rngq (coefs_at _m (to_uint _a))
    ==>
    mkseq (bat Glob.mem (to_uint _r)) (32 * _d)
      = ByteEncode _d (to_list (compress_poly _d (liftw (coefs_at _m (to_uint _a))))) /\
    frameN _m Glob.mem (to_uint _r) (32 * _d) /\ UGhost.safe ] = 1%r.
proof.
conseq poly_compress_ll (: _ ==> _) => //.
conseq (poly_compress_h _r _a _d _m) => />.
by move=> &hr _ hd hsafe hr ha hdj hq mem safe h hf hs; apply enc_at_list => //; smt().
qed.

phoare poly_decompress_ph (_r _a : W64.t) (_d : int) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_decompress :
    v_r = _r /\ v_a = _a /\ v_d = W64.of_int _d /\ 1 <= _d <= 11 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 * _d <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) (32 * _d)
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = decompress_poly _d (Array256.of_list 0
          (ByteDecode _d (mkseq (bat _m (to_uint _a)) (32 * _d)))) /\
    (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j] < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof.
conseq (poly_decompress_ll _d) (: _ ==> _) => //.
conseq (poly_decompress_h _r _a _d _m) => />.
move=> &hr _ hd0 hd1 hsafe hr ha hdj mem safe h hf hs.
have [hb hl] := dec_at_coefs _ _ _ _ _ h => //.
by split => // j h0 h1; have := hb j _; smt().
qed.

(* Compress_d (Decompress_d y) = y on d-bit values                           *)
lemma compressK (d y : int) :
  1 <= d <= 11 => 0 <= y < 2 ^ d => Compress d (Decompress d y) = y.
proof.
move=> hd hy; have hb := dval_bnd d y hd hy; have [e hp] := pow_pred d hd.
rewrite -dval_sem // compress_alt_nice incoeffK qE (pmod_small _ 3329) //.
have h0: 0 < 2 ^ d by smt().
have hm := divz_eq (y * 3329 + 2 ^ (d - 1)) (2 ^ d); have hr := ltz_pmod (y * 3329 + 2 ^ (d - 1)) _ h0.
have hr' := modz_ge0 (y * 3329 + 2 ^ (d - 1)) (2 ^ d) _; 1: smt().
have ->: (dval d y * 2 ^ d + 3329 %/ 2) %/ 3329 = y; last by rewrite pmod_small.
by move: hm; rewrite -/(dval d y) /=; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_polyvec_compress, mlkem_polyvec_decompress                           *)

lemma enc_at_frame d m m' p n q A :
  frameN m m' p n => disjN p n q (32 * d) => enc_at d m q A => enc_at d m' q A.
proof.
move=> hf hd h l hl; rewrite -(h l hl) /bat /loadW8 hf //; smt().
qed.

op [opaque] vcinv (r a k d : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r (32 * d * k) /\ disjN r (32 * d * k) a (1024 * k)
  /\ (forall j, 0 <= j < n => enc_at d m (r + 32 * d * j) (vec_at m0 a j)).

lemma vcinv0 r a k d m0 : disjN r (32 * d * k) a (1024 * k) => vcinv r a k d m0 m0 0.
proof. by move=> hd; rewrite /vcinv /frameN hd /=; smt(). qed.

lemma vcinv_rd r a k d m0 m n :
  vcinv r a k d m0 m n => 0 <= n < k => coefs_at m (a + 1024 * n) = vec_at m0 a n.
proof.
rewrite /vcinv => [#] hf hd _ hn.
by rewrite (coefs_frameN _ _ _ _ _ hf) //; smt().
qed.

lemma vcinvS r a k d m0 m m' n :
  vcinv r a k d m0 m n => 0 <= n < k => 0 <= d =>
  enc_at d m' (r + 32 * d * n) (vec_at m0 a n) =>
  frameN m m' (r + 32 * d * n) (32 * d) => vcinv r a k d m0 m' (n + 1).
proof.
rewrite /vcinv => [#] hf hdj h hn hd he hf'; do! split => //.
+ have [b0 b1] := block_le (32 * d) n k _ hn; 1: smt().
  by move=> x hx; rewrite hf' 1:/#; apply hf.
move=> j hj; case: (j = n) => [->> // | hne].
apply (enc_at_frame _ _ _ _ _ _ _ hf'); last by apply h; smt().
have [b0 b1] := block_le (32 * d) j n _ _; 1,2: smt().
by smt().
qed.

lemma vcinv_end r a k d m0 m :
  vcinv r a k d m0 m k =>
  (forall j, 0 <= j < k => enc_at d m (r + 32 * d * j) (vec_at m0 a j)) /\
  frameN m0 m r (32 * d * k).
proof. by rewrite /vcinv => [#] hf _ h; split. qed.

hoare polyvec_compress_h (_r _a _k : W64.t) (_d : int) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_compress :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ v_du = W64.of_int _d /\ dset _d /\
    Glob.mem = _m /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
    to_uint _r + 32 * _d * to_uint _k <= W64.modulus /\
    to_uint _a + 1024 * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) (32 * _d * to_uint _k) (to_uint _a) (1024 * to_uint _k) /\
    (forall j, 0 <= j < to_uint _k => rngq (vec_at _m (to_uint _a) j))
    ==>
    (forall j, 0 <= j < to_uint _k =>
       enc_at _d Glob.mem (to_uint _r + 32 * _d * j) (vec_at _m (to_uint _a) j)) /\
    frameN _m Glob.mem (to_uint _r) (32 * _d * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_k = _k /\ v_du = W64.of_int _d /\ dset _d /\ UGhost.safe /\
       v_bs = W64.of_int (32 * _d) /\ to_uint _k < 9223372036854775808 /\
       to_uint _r + 32 * _d * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 1024 * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) (32 * _d * to_uint _k) (to_uint _a) (1024 * to_uint _k) /\
       (forall j, 0 <= j < to_uint _k => rngq (vec_at _m (to_uint _a) j)) /\
       0 <= to_uint v_i <= to_uint _k /\
       vcinv (to_uint _r) (to_uint _a) (to_uint _k) _d _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_compress_h v_pb v_pp _d Glob.mem).
  auto => /> &hr hd hsafe hk hr ha hdj hq hi0 hi1 hinv hlt.
  have hd0: 0 < _d <= 11 by smt().
  have hd64: to_uint (W64.of_int _d) = _d by rewrite to_uint_small //; smt().
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [a1 a2] := lea_poly _a v_i{hr} (to_uint _k) ha _; 1: smt().
  have [r0 [r1 r2]] := lea_bytes _r v_i{hr} (32 * _d) (to_uint _k) _ hr _; 1,2: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vcinv_rd _ _ _ _ _ _ _ hinv _; 1: smt().
  rewrite hd64 a1 a2 r1 r2 ei hc.
  split; first by have := hq (to_uint v_i{hr}) _; smt().
  move=> _ _ _ _ _ _ _ _ mem safe he hf hs; split; first by smt().
  by apply (vcinvS _ _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hd hsafe hk hr ha hdj hq; split.
+ by split; [smt(W64.to_uint_cmp) | apply vcinv0].
move=> mem safe i hn hsf _ hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vcinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

lemma polyvec_compress_ll : islossless UMlkem.f_mlkem_polyvec_compress.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_compress_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma dcd_ext d f g i :
  0 < d => 0 <= i < 256 => (forall l, 0 <= l < 32 * d => f l = g l) => dcd d f i = dcd d g i.
proof.
move=> hd hi h; rewrite /dcd; congr; apply eq_in_mkseq => j hj /=.
have [b0 b1] := block_le d i 256 _ hi; 1: smt().
by rewrite /bbit h //; smt().
qed.

op [opaque] vdinv (r a k d : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r (1024 * k) /\ disjN r (1024 * k) a (32 * d * k)
  /\ (forall j, 0 <= j < n => dec_at d m (r + 1024 * j) (bat m0 (a + 32 * d * j))).

lemma vdinv0 r a k d m0 : disjN r (1024 * k) a (32 * d * k) => vdinv r a k d m0 m0 0.
proof. by move=> hd; rewrite /vdinv /frameN hd /=; smt(). qed.

(* poly_decompress reads block n of the input as it was at entry             *)
lemma vdinv_rd r a k d m0 m m' n :
  vdinv r a k d m0 m n => 0 <= n < k => 0 < d =>
  dec_at d m' (r + 1024 * n) (bat m (a + 32 * d * n)) =>
  dec_at d m' (r + 1024 * n) (bat m0 (a + 32 * d * n)).
proof.
rewrite /vdinv => [#] hf hdj _ hn hd h j hj; rewrite h //; congr; congr.
apply dcd_ext => // l hl; rewrite /bat /loadW8 hf //.
have [b0 b1] := block_le (32 * d) n k _ hn; 1: smt().
by smt().
qed.

lemma vdinvS r a k d m0 m m' n :
  vdinv r a k d m0 m n => 0 <= n < k =>
  dec_at d m' (r + 1024 * n) (bat m0 (a + 32 * d * n)) =>
  frame32 m m' (r + 1024 * n) => vdinv r a k d m0 m' (n + 1).
proof.
rewrite /vdinv => [#] hf hdj h hn he hf'; do! split => //.
+ by move=> x hx; rewrite hf' 1:/#; apply hf.
move=> j hj; case: (j = n) => [->> // | hne]; rewrite /dec_at => l hl.
have := vec_frame32 m m' r n k j hf' hn _ hne; 1: smt().
by rewrite /vec_at => ->; apply h; smt().
qed.

lemma vdinv_end r a k d m0 m :
  vdinv r a k d m0 m k =>
  (forall j, 0 <= j < k => dec_at d m (r + 1024 * j) (bat m0 (a + 32 * d * j))) /\
  frameN m0 m r (1024 * k).
proof. by rewrite /vdinv => [#] hf _ h; split. qed.

hoare polyvec_decompress_h (_r _a _k : W64.t) (_d : int) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_decompress :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ v_du = W64.of_int _d /\ 1 <= _d <= 11 /\
    Glob.mem = _m /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
    to_uint _r + 1024 * to_uint _k <= W64.modulus /\
    to_uint _a + 32 * _d * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) (1024 * to_uint _k) (to_uint _a) (32 * _d * to_uint _k)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       dec_at _d Glob.mem (to_uint _r + 1024 * j) (bat _m (to_uint _a + 32 * _d * j))) /\
    frameN _m Glob.mem (to_uint _r) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_k = _k /\ v_du = W64.of_int _d /\ 1 <= _d <= 11 /\ UGhost.safe /\
       v_bs = W64.of_int (32 * _d) /\ to_uint _k < 9223372036854775808 /\
       to_uint _r + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 32 * _d * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) (1024 * to_uint _k) (to_uint _a) (32 * _d * to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\
       vdinv (to_uint _r) (to_uint _a) (to_uint _k) _d _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_decompress_h v_pp v_pb _d Glob.mem).
  auto => /> &hr hd0 hd1 hsafe hk hr ha hdj hi0 hi1 hinv hlt.
  have hd64: to_uint (W64.of_int _d) = _d by rewrite to_uint_small //; smt().
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [r1 r2] := lea_poly _r v_i{hr} (to_uint _k) hr _; 1: smt().
  have [a0 [a1 a2]] := lea_bytes _a v_i{hr} (32 * _d) (to_uint _k) _ ha _; 1,2: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  rewrite hd64 a1 a2 r1 r2 ei.
  split; first by smt().
  move=> _ _ _ _ _ _ _ mem safe he hf hs; split; first by smt().
  apply (vdinvS _ _ _ _ _ _ _ _ hinv _ _ hf); first by smt().
  by apply (vdinv_rd _ _ _ _ _ _ _ _ hinv _ _ he); smt().
auto => /> &hr hd0 hd1 hsafe hk hr ha hdj; split.
+ by split; [smt(W64.to_uint_cmp) | apply vdinv0].
move=> mem safe i hn hsf _ hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vdinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

phoare polyvec_decompress_ll (_d : int) :
  [ UMlkem.f_mlkem_polyvec_decompress : v_du = W64.of_int _d /\ 1 <= _d <= 11 ==> true ] = 1%r.
proof.
proc; while (v_du = W64.of_int _d /\ 1 <= _d <= 11) (to_sint v_k - to_sint v_i); last by auto; smt().
move=> z; wp; call (poly_decompress_ll _d).
by auto => /> &hr hd0 hd1 h; rewrite (sadd1 _ _ h) /#.
qed.

(* ------------------------------------------------------------------------- *)
(* k blocks of 32 d bytes as one ByteEncode_d / ByteDecode_d                  *)

lemma cs_block (d : int) (A : int -> wpoly) (j : int) :
  0 < d => 0 <= j =>
  cs d (A (j %/ (256 * d))) (j %% (256 * d))
  = ibit (cval d (A (j %/ d %/ 256)) (j %/ d %% 256)) (j %% d).
proof.
move=> hd hj; rewrite /cs.
have e1: j %/ d %/ 256 = j %/ (256 * d) by rewrite -divz_mul 1:/# mulrC.
have e: j = (j %/ (256 * d)) * (256 * d) + j %% (256 * d) by apply divz_eq.
pose q := j %/ (256 * d); pose x := j %% (256 * d).
have hx: 0 <= x < 256 * d by smt().
have e2: j %/ d = 256 * q + x %/ d.
+ rewrite {1}e -/q -/x; have ->: q * (256 * d) + x = (256 * q) * d + x by ring.
  by rewrite divzMDl 1:/#.
have e3: j %% d = x %% d.
+ rewrite {1}e -/q -/x; have ->: q * (256 * d) + x = (256 * q) * d + x by ring.
  by rewrite modzMDl.
have hxd: 0 <= x %/ d < 256 by rewrite divz_ge0 // ltz_divLR // /#.
by rewrite e1 -/q e3 e2; congr; congr; smt().
qed.

lemma enc_vec_list (d k : int) (m : global_mem_t) (p : int) (A : int -> wpoly) :
  0 < d => 0 <= k =>
  (forall i, 0 <= i < k => enc_at d m (p + 32 * d * i) (A i)) =>
  mkseq (bat m p) (32 * d * k)
  = ByteEncode d (mkseq (fun l => cval d (A (l %/ 256)) (l %% 256)) (256 * k)).
proof.
move=> hd hk h; apply bits_enc => //; 1: smt().
+ by rewrite size_mkseq ler_maxr 1:/#; ring.
move=> j hj; have hl: 0 <= j %/ d < 256 * k.
+ by rewrite divz_ge0 // ltz_divLR // /#.
rewrite nth_mkseq //= -(cs_block d A j) 1,2:/#.
have e: j = (j %/ (256 * d)) * (256 * d) + j %% (256 * d) by apply divz_eq.
move: e; pose q := j %/ (256 * d); pose x := j %% (256 * d); move=> e.
have hx: 0 <= x < 256 * d by smt().
have hq: 0 <= q < k by rewrite /q divz_ge0 1:/# ltz_divLR /#.
rewrite /bbit.
have ->: j %/ 8 = 32 * d * q + x %/ 8.
+ rewrite {1}e; have ->: q * (256 * d) + x = (32 * d * q) * 8 + x by ring.
  by rewrite divzMDl.
have ->: j %% 8 = x %% 8.
+ rewrite {1}e; have ->: q * (256 * d) + x = (32 * d * q) * 8 + x by ring.
  by rewrite modzMDl.
have ->: bat m p (32 * d * q + x %/ 8) = bat m (p + 32 * d * q) (x %/ 8) by rewrite /bat addrA.
rewrite h // 1:/# /cby W8.initiE 1:/# /=.
by congr; smt().
qed.

lemma dcd_block (d : int) (m : global_mem_t) (p i j : int) :
  0 < d => dcd d (bat m (p + 32 * d * i)) j = dcd d (bat m p) (256 * i + j).
proof.
move=> hd; rewrite /dcd; congr; apply eq_in_mkseq => b hb /=; rewrite /bbit.
have e: d * (256 * i + j) + b = (32 * d * i) * 8 + (d * j + b) by ring.
by rewrite e divzMDl // modzMDl /bat addrA.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemCompress_UAGL_Proof.ec ◇
║  kapsam ─ 36902 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  618b150ff1bb19f9e098f2d090fc2e1b09affed0ab396ab6162cf944251f1e4a661f9ecf27cc8983ceed55df9b46a2e24199b2a7a126f27e6e8f35e44933310e
║
║  4bd43a3c7476eb572f1e780e571969349fb8e0743305a4627b5830e92164eadbe05b289712a8f1be2cfba55843cfdd26acb3c69d790b9ddd4a3586694f43fe16
║  3c77a206bfde655d8e8914ce8eceb098fad5c245a4834d9876a8a47ea019690909a1de03683d03fc2e6cd211e0b26da8803fd06ed089259ac98328a9a5cd39cd
║  a172bce5a3808e052a0932e92f2ae831f39a62b2d53be259f870cfabfb8fd036eba4c3216223657719e96636e48143d4755677ddf23087a9a095db4eb7c63f12
║  e21b894929c1751ea47950fec6b8ae7a62976b7496b7c56a7c70eac57c5aa66879521f9a06c703a4a25396c1cd6ec17430a35e36b56a01a2f9fdb89449b2a1ad
║  e8867f70c6a3f62f97fc03ff6efdfd1140a7a3cda7253e786057ecd61f5e11c3f67643dd8b42da74e090205c0e3ca98052e8d8ce59ab9c9c89ae5a7c0b89c062
║  6ddbdd314630ac81e839af51f1dece8be8072f4b882113f59a6c90a8c9efd4ff605100369951d43ea0c71aec44362c5450b6b06553522ee448148fa984a448c3
║  ade7c3fd85d86b366151e65656cc6eecf2ebefd18015cbc6072a3c9e78b2ed91c4b5ad4bf3b3d4286e1034c28f3dcdc8ddb1ee3842d75c82931fd56ed889032f
║  99e3880f857ea460e9b52681e23e77ca1b49a65f160d8060a57b25592b7ea74f477e3258e240b686a04b5e6d1f8eb985972a7a230dab942f2774a7cc2adda85e
║  fa63f920109d0c7927f3afa6f9233891b1d43ed9fc76dbd9a440a0929b5abecfbcd721b320dbd2cf97c05b0ffe328d0206f560af65913c3380a684f14be1751a
║  13d1af0beb63fcb07ac000a0c2d86bf74032024ebc7fe407b805fe958c0eb7d0f5f7f4a9a3076e8432c5201314e14a3f685ebda43ed7045ae5b983206efbdf12
║  1080b8859a1b85abd42c35dbe7942800a5a85531997b09b5fb697f1e30c4d233412a3de844522261e61fbd591437748ef2bf643c8eb1c2eed3d9bea03a6cf0c1
║  e92deec1df7cb74b179290fa94e6acc974913b27c1aeb32931b924c06f7d6360dc0450d25f3ceeea96bf7df032673bd5f4a0b3540ee3b77cd3f945de58b03035
║  e919a3ed66161d6949e09b04dc8b4715adefc8a7e301293ea9dd43aa4d0ec5fb48b7cccc95489bb17e3b84927316fe30e9c5da5c17fa53e36055c05f9631ad2b
║  090337e708ec98db2e2b921461144ed991d6ade22480b599cb30660f1ba43a1098899d0a2dc3fdbeb2a9f860b53852f8dfb367e9162297eefc4b4ef71b5bfb4a
║  e3861c030d80b08f562222b0ec04d836e8d87b0be0bbdb9ed18d886b0eee03e597cc013486a2cb9cb63244ed1b8fe37978b5b57c6a39154a711e99544b605f1a
║  dcf6a497e53186c044956060353d2cc18d49f09f2490a207a9ab8e11ab8f5db7d24a4029b10802757c92ad469d00a4e9b361ec71253457a75707fd4bd0b784de
║  b0ccd6113cc3f791c6c9d0190f6d905d748b9e8cfb0fdaf447d8595ec88e5021ced3d1f9193e6681eafc86b8561cd05842c76988a532cce1c35d4ea2685882e5
║  010c7b2e2c4a7632873f2d6e76898911a8f7c8f7d281897a1a81fc220bc2f0803ade41a084abefdde74cb17dc0acb8d48f00c89e0465020bda49dafcec36ae1d
║  e20fad415273ff60bb82e5bb7fcb48903ef0e82d6f85fd404ef5ca8364809e86ed553a4635e0da302a7afe519e0ad4739ae464263d2fde47a12497d672cc200a
║  689d66bda2c405d4f4cefb89733bc73e8c8297055f8382815c1af7fe794bccce3c02d0e7f41083bfe553b4cda268e34a40e9dd10cf4a16b52335f269f599fdd9
║  791cbe1cf4f8dd85a6dec496bed95a9d9347007b3d0e0eaef1d5d025dd0e22cbf765adbc9e6121cf1d12cbdd084c96da9a681571d5fba43609f673723796b411
║  34a9f9f01b080f78b477b60e6a5a8b9c2fdbf25864376bf13311c82a177e384320329c0306e94b30f5944e31c00747722c583f0721ba3a913c7afb35ee38fe1c
║  bf448b86367db60271bb512f2460216ba5cd3c17a72ef3657b26213b187ea4cfc9f292f2b87acc5c772fe2ca968ef4c48353f4a420da7ef15a3ad34481654bac
║  5682d3399b15f1b91cbee5f23673be4f72b69db0a9a97268183d42be65286231d6476b791082834d58e8678a208f67a64db016cf771b3662440c6793386a7e32
║  ba485bddcedc36afed2e87db958ad242d92a78d582bd2b273243b9391a208bd53652f1d2afd653877ba7d1de266883cae2f1435df819ef840cac714aceeb614b
║  13ef49d7e746dd13a473eb216658a5f7528568f2d4a014a6b971e59889d7855c5dfeb8d34bdfca337b2e4146780cf11a9a084a5d9014cfe34e1629478a604913
║  c156ad4ebfaa9dc2eecddd46564f774ecc990f7db43c2d65b1037b5921e269f517c3164fe2311e92321e87a4214c36b7f69a3542782d6850b5a61454b06d164f
║  d06a96af8a598282deb8f57bdba7f0be5d0815f6e92a1087569633781264ad44cd8e770f3defc782e8a5cc77a4ad9ab6f1ed8fcf52c484141fd04a559e1276b0
║  c5aa0be05c7ce842dd940f5d0e1fdcd9654724895011f8a35fa1c9abe44cb29616a9d3f120fbf7db107046636cde71cc1bb8eff32bcf0be511a31e0c2c459b24
║  5c78d3608dc74b7c89ae88a9485bc8e2c7a45c9d785711843e8ab2b94dddf64352f8c850b25b106d688988e60215446842665de6eaa60ddb79916b0df74a0ea8
║  356865d043465443db5f736d17e1b8a6089205310dcbd08b4719753a3ff826ad170851ddbaea33fd25c6fc72daf44554a812630d3460dd9474ec208f0a6275c0
║  c7c43190ab2e81f6c757907a7237d842f15b0b75aa479746cb9744b67d9e68938e51521a195fcc3601607e36be524056df719673e286c606a2503a9a42474fb9
║  7b315c6999e955ae717119b695c64b2230c3c64b45504eb5a0361a77171600d3a3ecd6a5cff5004bf3a42341e18314c6fdbe4305e05c01120cfa806430d2ec29
║  9af5e33ae409c44ac600edb4dcd141ed9c3d44ac408ba467488e891b6717855e7aff80afdc8f9ab77e05c18132a714ca9285ee6a3655a6a226a287366b650358
║  2a170e7fb9e1f7d4156886d29bb4181cef55c148cfec057795f44a7697d9f15c49b7c160a8c59a79e778a899f542706f541c825593ab9040684679b5298fbbae
║  21f8004e9a3a3f280e9c1ac48a0ec05cc936acf1944f79dbc39c452db83214c1387f938946934e14096b423a54b3343693f933eb600d2bdb0b0c5c15fb03c4e2
║  0da47ae139ad278976aedca50ed2fe0ee61a52b50f9fa376c025d18a936177756e6fe93443643c4a42a548851bae9c8bc164d4873843b9c68603b92b24d02dc6
║  efd1f8bde0d983cf68912a780d18444eeca9e4c72c6c22ba5e2dd03162db30d29dcc622f8cb88583ed2d8d35c6f64c938bfc92b5bb836f5af8e22dd8b0bc711c
║  00b5075ebc3051525afec5f7edbf7786e9f658d860e35aaff936aa7e0ec03775a84be43b231e6bbc1e0badd8b1fbf1a4e9e9259e7a1bff94bafcf984dc0fa495
║  9a4ff40fc1d10716c111010f50fcc3939a1a0b3e3969aaed41cd1b23fa687dd602cc2d2ae00228328a187c1536f0c4c3b4d5fd2aa9fae07b101ded50f7225c79
║  70eea493055c45bff46190509bf9944bf71a7b06eabba646108c45ea1c8a7df5a6a0156904928e531c575d4988eff39df43f6616b3329cb4d13b7734b55df04c
║  9db4630c43bd0bef430e78f27ed4e315c72d3c7d1a2c662cfce047b1120a958fa9fedf42ec8bd98339e97ccd3ba54d8da7d3616c8ec116123acd428827847fcb
║  c42f43d6bb7b321396ff17b5ae1c4a1a97f2c928dbffec689698b9a6d6c39d6cf22452d8fec21502641e50c0de8aa799e2e2db6066894b25f37e282d341d49fa
║  e2db156e2b4483fa78bfb2623a3b90cbd11c6114fc0b4047f5e5f2c2d739279b8fcb9c439a708778a2a3b810291d7ece45498e58c862a7d3850a8920538a7c25
║  14947291de24032f5f2b4f3d46bca59686664a9285a2aeb409e1e22f6afa802b3a8c901089cf74cd6c94fa512a42ca7527dbdbcdd227ee4f2db85dcfe7f0d744
║  e58ed453407b583738d90fe176ab05f33cf79ed9d1e7be858a6802d82000329e6ac6ccc6a740d6bae994b1081bc3f860a38397135dcfbb0562f206aa4c0e01e9
║  b4bc6c2c1b7ef04dc3c56d0aaba3572664c5a810562a639cec805f18224f035e063cb8c79166948bd9f6bcb1d6f967cbe395b85cda3b8c0c20b04f6b1d96e5a7
║  0e3ef1f46d19054bc59e1a7a66e10d3e8e1ae79c1adc8d71e5ebfa3d06972d6dce7cbf511fc2e568192b826e746c3530dd16ac587b4f44e566deca38414a6ac0
║  60ea12ce352c48e6b687d793abf6e95f6baab916a065c0c1669e1794d5952da7dd8e41a42762b37aa1743a5cdddfadbc644ed02b63ac3e7148382d9c8b4428a3
║  96d7ae5c66deba474328a80d85da74a51a0709dc9c81a061073292f4e55b2e2835181187c2b1aec166022388d2b166d0603d71299189ffee1201538abfaed78f
║  1286bd90899c994a8e300b39152a5c7f3fc7a80c1d44642173bce3bc40ab4d97dd9913943ee7d0f3a02a4ffaa68d24869460ab9183ddddbc9ee9f200c75e3381
║  f1132bff980992c3eec37f224acc702be4a22c3b4e9e1f19abc8e65b1ae5fcb1e457446ba376743b34725ee79c69566140070bc62510031302a4fcd3bcc2bef5
║  3a62ebda27e2fa2276db96031e50ad81dc70f73c4903f9eaff4c0dca73d388afeea3e0fa9fc9b27364f261e302229564a55dcea30835640c74a110022f7c2349
║  9072f7fe015c7f9cbb567edcb0401e278036181b86ff779a2bb60c1c89744616542f66a46640189d71049f9807de12ecf7645691d6e169dc8a003b55fc6ec864
║  6072649ac05659d235c9eabb455023924bd3b51607461b80d648c1c1fb1757210abfb0eb444f11d2cfab6090172d1d4e6f59657250ecf68b80a210eec1b0432c
║  a2e14b37eccd53fdb83b95eb13243adfce0bd3ca7ae4c41f5238505ffac9161051c40511da2b2f16bc4affb7b4d702b0078fdd019687daf13d53c3349280504b
║  840abf854f2eadf41a59464bf9ab973a41e34605b45c9249beec23ebc948f75b77a44f9809cbbbd28b36c6725ef693df850e973855baabe0e93692f2ebcfdcb7
║  ac1d7864335c45495a3fb7fe79161caaeb62e6255f0f263ad59897a518440f06a62200a58e879b4d6d66652c30369b04334006e2368dcb4f57b49cd957b6c0f5
║  e29bb4d9e531c005430a0be90bd79f9f732311171bd5ceded1e9f1bc3366df80fc6951f43e11cde53759fea95329d64ba8d61d70a769b8c6a77f65038b3f4e48
║  28335566f7777ae2dd0278c8f095160550959be42ac30035196c32bcf1a5e6936c7e470658048238d3f008ea50e5b2d1a064404ff5803074d6eb8dc7d57c44ce
║  08da73b4d9b3d72820cd37149757c4635e05ea46f92452cef729dc76b61bff274983be204e8df5543ffe280aba62abe30defa874d361f6655e54e4d89688cbe7
║  17191c38cd0b41b142236c5c658171360be1de7b1cab6d31de7c3c73b0eb212c7d73c544d60d6abed1e828df2a339646aa77e6dad28665844a32daa359eb21b3
║  ea4ad9b9e513686ebb4fdb32ef676ba0049522be169657560c70fb5026083133e81e7683c917b1dfa5fa78523ec2239ebdec7a0f01382cf74dddf31747103ab5
║  409a493f40bd1db5cd015b433f404df22bbf816c2b7a117971f845c26ec343797822d09be6538cd913dc77f14af2de6d1386cc7c8760ec4696d94beb5e5e03d8
║  84687a9e855a27f9c4f1c4f8e07ad84ed44bba7d0110f604c37f13fd36fcd540634fbe7051ad1605a623f6fe52079fd0c793a6900b068739f2f64bc6c4d6d06f
║  77455d2642cf5fbe9b4af04684829c63e0baff1b694e836d1801dad5150112008c57b2be9bd2169307623f472321bbb40557b7cfa616b099944d79dd51e267f1
║  4f6a44ce42e031d3fa2b977de4fee14435904eb1e0c94906d53acd3913a0940a50e4f8c830f84895cde8dd2cbbd5bf524e38db41823d160917a0cf7406c32496
║  3000bf5acd4ce149cc14bb753725ba4323dad2fffed5476668de73ea5390581dc141fbcefabb526cecb3ce05fa4645da67cb1d05114bb4ab80609a13adc89c2d
║  4b712a55e22c6edc151d1e7e792bb52fdc1605c61915712dc231c58121e8c645230013421d57665c856315106b92f07fc58a06b428c2d1d8096e4422708803ef
║  b29ef7348afba0b369e4825c8fd97cdab5d64174a98431a3f50e3a43b28638304911299eb243b91933e437bf0ccaebc8afc9cfed927987ed895835cc3b52df9e
║  f595f9f970e4d21819ff12ab98a09e8f2cdf4fab670db528f8821b48b1ee0202966b6b9a4f430f8741c763ee993c861ff76618ad5298531561257ef040927932
║  21868d8fc7de1c3134bcf40b1e29edf269959a9ec6f6272f343a3d4676adb1e7f6051225717cb81f2126415dd0f0010f115d6785000000000000000000000000
║  0000000000000000000000060b101621272e34
╚═══ 1 ═══╝
*)
