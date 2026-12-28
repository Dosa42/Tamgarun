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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  20d6822cb7a924de46c6e02ff33050f0d80a71e585e74cb911c4c1ae0a241f350d80ef007b596b95e4dfac5c15161ef838a611acabee99e8041c023059d46e0d
║
║  c66a75f76c366df1ba6d80436ce451e19e8ea78955fcba82484e5f954c2882d35a4bf6bfc725d0d3eb6ff5228ccfeacb3455ba8e69f36a982ff1ac868b5fc029
║  c171ef52981301e3c67943b3b767e97184b8ef5416b293b634a4679b4c23bd2926e95ca85ee28af8082b329441e1750b225773d124bfa8a2682ca7a697ceb6d0
║  6c9884a1615ff4aea3063ba10c59a2d6c0b47afda82575af3921627ebe0186ff7bf03273e815928fff4c05e33afd2c6da740c4361df4f99c169c441120f80c62
║  88c8aec42b6cf92a6a594c194f209cdd90e828f55d7b639497dbc2f722483df9686acbcdeb4255f0505333d16587459e431a150480956192da9754be2d3a47d3
║  10011cf6c962739fa53cbb34bc862987216578fd7ce4e7ac0434c8da06ad015a9c265876c8c7d93ba5be0f5df183f25a6cffd88e5409b65a52912296f2c32aad
║  ad138c19aa7692bf764a62c671aecdd6bee7372378deb31e0cfc3a9d2076ac814306ef6f86b0bf095a447acd7a367baf38c4e02bebc8a3af71b5fa88f45ade28
║  1ad434498b97be84c816b017c22165c3252f6fbdf2d9f36d118491e4f1089e6800ff86d650020b10068533dbafc5880573e357094d9d7447730fa63ccc42ceee
║  468ec71ef6c9e4733c35ef6c753106510c8bfd7d699864e38de7e322b7d6a95c2f99905a5df932ac1395a7b1ea25757eebf665d6414ea28a9c4aec006239db46
║  f1c62f9da541261858e9d729f9c3d5a72bc2fdd5e8d01be5d0316628dda81f3eb5bc33aed49daf0faad760251b89b0b612f4e49c9431b0566c09f6bcbfac0fce
║  8c59956e4decedebe84b4e1daad788a1d742a0307a0c364248064afd5962c83bb2c6796b906b94c93365563830169f1adc8f298bfa4f57d9278fe1c4bdc903b3
║  70f947d05200f7a6e518f8f27a5388804a474eefefa14354cc3eaf431fcb44f2c453deb086ee3069a7b2344b0598a42c8c3c264785f60ed4e7a2f8ce80b6c4b3
║  7df5cabe15851f032be59956734e32d893d10d7e1f94c67f2bd24ae15a014cb6a9415b735c08127fe4b195c18da05dc7912aac752aa9d297c22b6df28d17abd2
║  9382131154d5a349298426c62472707288b88d5fc3e153f9e3f8f0e02693fd571c3cbb512c4c0b205514b23a5a345fb9588df43a35167477fc72414b07fa22d9
║  329105a04f95a659dd7fcdf98dfa5856fb529f9579d9c60ce062c1f275108789b00b69a18c65fd93e57eedb25523e862d5dac968e1e11d29cf7598a393a38738
║  08e1ad8fefc06d4cbc7f44c16a2feedf13370037cbabe17d05e90f14680265256220e90c1af122743b860d0b02f2efdeff76d6bf71566fe0bad5beed87566ca0
║  27951771ce4c53bf67b9d6acedf45bd8fa380281e4a5435ab3bf66eefddbd141fcd0d1d2fab22bc2b5702ce3702319a6fccf14b97ff5bfcee1369e24ad651c85
║  becbcf401989cd58367323f7f8441cbff0cea25308bd582e903066741d4f715308d5aa993fe1612e4c437f39eedd1d9dd7478c4fee52ad8381a991a9de5c619a
║  650a2664e8db695d42ecdca47f27dcc1b5d6eb6d7673adb64df4c0924238087a15e5258327354a20e0577abd28d973f48cca025133572dd53a05a4604710c7de
║  50c9cc81496f42045408593e5af1de93724b2604396f894f952f2fb3b84ba81640faf9d9bf8447d030cbd0dc5f60fb1bf700e3c911f4aa49d49036b4dd9b2d61
║  db9886726a66d8d2a562ecab308aa409f6e6b7f34234465bb768bc50081e3b4be9deb17bc2258bb2610407bfb13084c585073541fb13e453b3fb1544f992b591
║  4668724bd951e4f6f92b047c752654d72da16fa231036cc80e183c3bb78fb457294c11a2b613cfeb00b6fb1de91e5db452b19308720227e3e7759adf4d7330fa
║  f16033eacdb34ef552346860f6a6845f5dd2f23b11168810de7aefca2836a005d5e6a8c0a579cdb427ffa8e79ef55dfa21d13fb39c25f0d708e6ad8ae81cbfde
║  4d9b73fea9fb82e706fbce26b9151034d9a8ee5c4e0b3d8d6e1410e743991eb24ed382cd4b12f6b498fdc3639ca2a2bcf0f9c0991c76ff8eea8496e60d1ece79
║  5c2991c0ccaa8231b64797feda4df648f7ac77bf22a5ab6fad13b16c8bea5ce05e339e2c2385fa38359831c01b6c3ea3c02dda6fa2b148c6e26647bb3a7f4f73
║  6a060709fd6ec8ecdc3caaabc5966ff4cea587b3346c6c7a038ad9ac45cfe51b49e7dac279de92538aee7847b22a36f3f1e1706f2301be784242e5cce1b29875
║  ec634be7dc8f3f98fa7778f98401f307f801c63c4f364b8dc289f1f9204f6143d20698d6ec3833f68f1b559111dbf2f0e2828e4e794af17253b6d4f3f900d60d
║  f3135cfd75818658956f9e117301801f6f9f4960a518f82db097d628822da6ece3c6040e7f588e477ae7e9ccf9ca84b400cd7d3e97f3b7d85bc7a7379d7d4f12
║  c7237772839bf0fd555227e8e45dd5f6a84a3f00a7b7c85168fac1c50dc75f25bab83df08a1e7398f0116216d65e19933a9b5e7920d0b34f157168e9e03c3066
║  bcbc4dd199335ba0eceb77062f99790dfb7501a40ccc62b18d3a9ddeffa8633f724965e80f865852be44ac7cc4b8d1d5e71d86aa090190d74965386c2c318212
║  7d72d5b7e2975d239995ccea4e0f4a92464b665edd01b0876f565cae0cbaeacda4cd184307ce1829b98ef23be3d0a436b10d4983ba0c34a34aadc7fc819cf562
║  8937bbd647d1383b766b72cf29e858958deee51d000776c3eb49785a994f1c7275fa94eef8a4c02c956044ee935355c7c18f08b2603b03407dbe70aed16f7794
║  eb82d15a9f2c6d0f5bd9762cbc02f29c64763892991e9ac5156683275f5ac624d85a6cd1f03133b5bb78bcd318d3d5db769562e236ed333c28a7f9ae02e3f07f
║  92b577e8f4e733da69cb64349b9ce60fe016b9b46f84e439a6c08d8f79afd4b96e06ba8ddd0d5eabb7cb96796272aea3f927c583043320bdd7f810fdb923c8f5
║  d1a42a9f925a9ba458576fae867cf6d440c576ab605df14b5f92050c6009223ff03b8ca748e69915778fd1e7dca78cc8f470e9f6599d60d98649bad2241b30ae
║  c456a0a8d80f84abc624fe87ec6ba35e18898a60340819d77557fbe3e6badf2414a31b6724a6609aa473f661808f4f6b88bd10e5db0e6654598c15b8cc87cbcc
║  1650cc341414c5d3302618a30245dfe57306cad53fb4b903c7d15010e61365fb84e7f874304949fcda8d1985c70a192fd32e6ef60bff9305e541ec519b7ef1a5
║  ad104986ed7a5bdcc0962ab55a2dfff964114d3f821d8215570910d72bcc7b8709964f09c3e3098b97ef8600faf9aeaf4c64066f89b98a25a4fd668cdfc63ddb
║  1edcaa2aa8e60eeae3711aa7ac083838607641c3597d631492b7430c0e811716a5cb86f62ceaf03c5453c9b84449a8825fb02acd27e9ef5274d1f2c16df13647
║  a3e63f3f6da6948fd98981b3386ed04b12f4ac37970ec510dcfabff19ed8d7b2f8c7712c52323fad5354e8d420effa9f5984428010393d9040dcdbfc5b226c8d
║  b4165a00c6ef9113db25da73b08be256f0251b5f35db84a2ce9be4cf5360f8ef9f88f553f05a721df97b096f3119d4c2ebb68e7355b4835ca6dfb1b31766d0f1
║  8b1fd2e210b0e5d9972ebd9431eef4eedba2f11c440667d5979b911c0861e1c0343676dd1b40e9d654f3e5fff788508b2cace278e046b9237294270aeeb26dfd
║  586796923d8720cff3777d26c39a627343fb3fcf90a6acb727321d2c24c542edc754eee5aec29731fa9abd94cb0f6817d26b918211dbba9293257d943529ae4c
║  ccba2992454b3835e3dc5ebbb6df369da2111defa8fcd430c8c118e7ebec8d35334ce4d9d4677774a4705ee1727d2f4fde3c935cf0a45700b5e279b23b5e9c40
║  9957a468fc2a6e485fda0af760e61cfb1779d60e295e19c42a1acedac8d5d89ec3df3f27598961987851ad67c716c5fc1d35748a9e87d8d78f418d5fcf3a3188
║  74e4ecce862ce853125d69a364eff82994cebc9aae17c37f5588e00972c74efff86c1e2833dddf1f824f211124023a057fca91286107bf586691ae5e58124262
║  a4042d1900b097d6880a52721307dc3484e11faa0fbe8ee72c53c0cbca6d87770be69ff7533b6ec835fb55fee4d3b2693fb4293a996805aba9e346a7908ab9be
║  4c60e41e5a2898e44bedee75e5b7f9f53ba91eb5166f535e6ceef48c60026a14d3c40dc6754f9796f05a8641ed494fb21a1a7249d04c29253ae6455a0114e2c6
║  bc9f7476f72b3c3cce820bf7350a0a5d96761aae6a210ccdb490363cb2cf828208f1475c0f778c86360f20b69dd1a8d9d33c82b3b29dcfc8f5cf744168721e48
║  8ebff95f3b28e7f4b1e2c62a1af53d6840c43f5c4b0c8b1489d6a7970b7db8a8925ad917c484ff47cd1968af87258f971786159e8b1126dc1fb2ec185a0239f3
║  09924b5c6834ba0efd8afc918e3635b5497a003d4ca2ac098fcd27fd32ba80947b181e0e5b293246944c1085fa11e89b1fec4fe719b48ba0a959e859e52e5fcc
║  7ff319ddc148d7cb6069c2f01fc1613d08c2e23e28cc20f4b6016825a6421fa2aa081e3962279e2ac1a680138dbfa6cd5d559e2b6fbad43dfe2683e1afee61ee
║  08b33c9b8b7602ff46ece36473c0eff32c89ae611e017ef52d5c1d3d55c51463deacdcfe32a8d19744d0892e383a388b1b8fce97fc9bb5186bc62387959ff175
║  89eb20b42a8932a2b39588fb572d517e7a153bc3e3c9415d0986be4e6c0d60c3c123c3981f2315a7bdf93cf6370486e85eea9614b9b7b074674c16f02d6b4176
║  36adb45813b3b41fb9a95c01971796fe85ffd1cd65634dee6368a7575d16d853d3c397a6b85f595f99ed3fe95762d978c828883730252063a84bceeafc050c71
║  980601af38d4e3fcd8793f2c85b32b08a93ec009329f94486defc8793751452201526e5244cef8687ca4d199b7d0eaca9b182ba8d493fea2cf81bacef9b6fc2d
║  d4db9a3f5c1023e9a5a4c17bb35658b7dd01ca8f8ac5e58b06923ab89b499e9e3156021a40f134c5773c62fcb52d75efa96af7de90c23790cea024b19cf2d359
║  839802465e18cd472ce1578699c343a0fa66ac52f8c655e6dfb53349404ff81afc25bd8ce41efeb8759a1426fe955c3fb92e90a31fad3d9d4a0fd5a60a8e88e8
║  08534b7cf871cbc12a64dff25e78f825f2ba3da7c95f47c1f958e57e963ba49167d80ba973b074258e112c05c51dfc3a22571b3c2228fd4ce986e69a1c05ebba
║  840c568df90e320332208fde29a94ee267f22f4009449ec3fbece51a24c68868f07d49c7761e8370abd5eb07b625f6644150820d2f1c8af69596d6560c91a337
║  79cb4fae538056ca3eea3c22af0932c584fccd1904ceb496a7fc929eb05d4876d9045121d3262eef3bd9ebf01bdf1e18412884f6eeeffdabb24e708671f2d8a6
║  1f017bb68d2c398e41e17b93fd751f5f617fe0c829204db3cec356c56afc9ea5d19f78d8acf04623150139349f83520656c23fee0a74f3aea1b84badd192cb01
║  8bd8142c3ed845d4bd0b2ffba3abe46f37d2e06fe640d0ca0c5c1671357ce0da6bb684ba8fb14d1aedf157de2e33d2211d0b0c38d26b393dea996d0aa63e2002
║  38e0cd4c93a13beaf6d11dad78848f54a0884376ae9c9fd590870bb9d67188e1c7053b848e795363acb95aa5a4f461fe9e490998c237e0eba4d1fe493a03d9a5
║  629ee0974b4132721d2dde193672048465e21d02f8f549e3082667e34663e90ab8d3e43639e53a6eeef57b332a421a5c49354eba1bdacc5131b95e019c9be0f6
║  b8a6e3df83ebc28358f5bc5faf3aae323ba50d22a28ec022ae5812cb04445edd432f2ec7a4973299ec67a21c206c7a1c80c688ecbd006af7140414b24422e1e5
║  9200bc253f57003986fbbd83d7d462b398d120265ea0a087b3829d599c8768046e24422e3c7bdfddf8803e4a42f2574cecc7f2292049de98c63f5e932bbf4fd3
║  dc582992596634515ef6db028c8350788786366c024e1c9710543ddf451f85c792634d54e7bc5a3c961ddd5cc8313658e970a8153b62130a6537cefc0317bcbc
║  a5d5c69d9a17e79a5436b7e16ad65ca8523a1e4a3299924fd534b58047bc1dfc2457997c886e2ba05777e1dac0fef810ec75a7c3e9081b1d6eb2a64127b59e09
║  76f9de024d71ba8c2c773421f6c3f32e3f66ff5cd2e9c3cbbd2ce988dbfcf94b67baef314d12c3c2ed4cafd17bdb41395d531b292a948eab1be21241678bc2a0
║  53f020cd76df767f87efa1f8ed78eae43f2f006515bbe3750e12cb120eb29c6616818fa4e5ee5d42d18e6f02e87e2b8c69b207537e387f9406c2c13511187e11
║  7fd6ec1a4b19bf9902924afb862d633d48076e323ad0bce1ae1739cf97254fdcf097ff9d80ce1a7a69127a5373d3ec8be0f9f2c8fae558f6c9f5bcbbf1e3d56c
║  466180cbe1e3010d38759bcae0060e668c9398b9bcc2005c759cf9184a6a7e86959bc85063b6b9e25d7981858c93a7bae5eef6f8fd0f1741446280f200000000
║  0000000000000000000000060d161b2328353c
╚═══ 1 ═══╝
*)
