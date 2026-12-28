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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ad2c3e346382ece7f3fbc9ee42a25daccd3c2515a1455515f4d21a029409952306ab9c5650b70262397481fed983c8a4c9c58c2e89cf01ed93afdd1734955d03
║
║  47d6d1fa1e0151978ddfc11c0660258390c9a8195c48936fc076b30dcc10046859bd49bc3739794de6abe3d952e2695f8dc3d38df0a5aa6e36dc5203bc73c8ab
║  26f6866fecf653845c79c5de64a4adc9dff4d45085ca480e65630ae28a4dc7205f3e842726b618c1d5c18d6ce514a995e25db10f629215645339c7c6735cee9b
║  c1c995148734d338688a3c302da379ff8a7d927a4b3bdb3806d12b67f403c72885d4e70cabef8928252d842922a42771c0995cb951a3c6add2fe6657e2fab66d
║  2636e20839e7e7a653cbfc20f9b640d7902bb2e6b6544cb5f1e7942485ca4082a4ca55e761416f2b1bc6298fd9c003828401f848671462e1bdbf229cc329e84a
║  7ea44730de04bd190612ca37ea12cc2e287cb404b35a0600342f64b0b92812c40ef200190ca8290a2e7dc97d65e928f00c8679da8f6330b4176ffa2b4ddc11b8
║  4619db8b44fffcecc143ab54ea1f2ae4a1700832fc1982d38dfb054d14dec7351a8f3deaf58887bf5d6c640234b1d2d0929c8d081f855df1de993c6f13addbf6
║  a6c4a59ec04c0fbfbb951c457fe4912aad33093129891ebba563ea1ce1393bc898150fd81a2ba3894e174dc79ff3e7558b847ca1b06e7c4bf69144294a71587d
║  f10fa05468c2edc0a145b128be2cdacb06557d2d5fb303fa6733db9b0703f6d5e41f37d7c034bf1c58425035cb5c2da6d729116a559fa90fe5beff122fa5701c
║  099b7f6f198b12c3de789384b503151b055bd12b514ace052fbfa2418533bf5496057b0e4ca34ba263de5100a129b245f5b072a7434b64dff8dc7c3c5a22879c
║  64fec08b92f7fda6f262ecff75226cd98b248f6cbaeb08706cded20862c7fa52745f5384ee9cd5eeb1827acde0af8596154c1aae0c3c1b67b490c3b880930047
║  3a6093ff3c8ff2c6a336c490c17f2efd0643ee87d249f4720588a270bcec1712535691576477f73e2c87d3cee9183796a028c94286f59ac1912cdac60be1f011
║  22dd457ba2c3d6053bf979dffaddb56b75121a2258e310061e0f01856364f076cb4aab1b7124eb752e68f55642fa4df6ca36512c4ad89417dcda82b1078e4b35
║  2b101299afc12d122938a13c654673d348ec637cac319627600283c4ec2aba29e4139ba62bec53477c065cfed000c17127f3cc9f5a9f3d508239c9d2b1f58bd1
║  3a32e27356f27460097d2693ee170bb2ffecf64d24291c53917d87de5b51b00ab38c9bf658a2563315c226bf09969248e11289cc68a80ed04deb139afb905b1c
║  4ea7b8c7436326a7aec751d0a4d08d9df1b796c0f7b3808c42a0f834c4ef2cb79edc2612a0def0e4a27675d2674e2fce55b68e79b8345ef3b02f662f38686cbf
║  f6af7f3e4dc59568ecab32f1d72e25a047fc423c3e734b68fdd88443c188820d71667d5c8eb2746a8fe841d0e057617743e9eaf2aa151009d38708f4ec491a1e
║  c5eaeef2abd26a064e974f8e3ca72b2f35b11a2182d4db1a368d4288f46c50c9d311b0734e6fa19f21ce4164617e8c9c9d391b6cb8971303ba797fdba9729089
║  dbc0b89549b3ce9a3ff3a3ba9b3cf81557e6d60bdeca24981b9e7068e065b92e8f0cc911a2d572c7a18d12876a72bf608e79a98ea866e4b875a6b4968dedf3aa
║  858ba91ca706c42fe15755cdfe5340b67956938ea89f15c9dc1f84d1f9d5f337e045dc34b468a4ac718002f531f830b4f72b57ade25ff15e249f95ea18d4181c
║  f3d37ad42737611a35a2bf62a67d296f8f1451f0635e38dcfb6045014acdb1f35cbaa57eb594dccd6326505832642ad27797bed189b61f2cb7510134affa67c6
║  34b29c87ba1e9c448cf6360bbf09a71de526dc091c69e165bb746cce7b8b9f46f69fb2404e699307e09f9f201b0fd81300cb9069f8951c40267c5be2814a97fc
║  401537eb24612cf04b6057be457065f7d242436ddea59015f73e495dd60a3ea73e9fa59bf44575c19f7806fc1c1a54e1c566907d2f9a3a007408535b4e0ec5c8
║  1e6dc98afd3b52fb145d0e9093416ec6505baf9fb13d9b5b720fec9a72e25d635b3492642fb8393eaf553c46cff9a923e7258117d8e518434b684efbf0d10acf
║  925aa316e07db69ebafe24a1caaaf4ab47a85abe2bc930762c409e3c9489808067c80fbd1d14d1f2e5a71a4cac1614a2589d178c28e279d470185f3fe0b17308
║  54656d179ed9983b527851bb1e73b6837f698a30401d449476624d67b41a156136d1309a39ee49d11598f1f9b3df1405be7c7f35e6f3c195210b6e1722aa2747
║  ad1d30079b929f9917c33d431e8100f2e8b50a74a08983a45508bcc2d062a347f064a1c2ce8113564098969f9f8dfe56f918eaa8a3711e764f564943065543fc
║  beec93b0d33b12b66decbc59e297f1b50467e0d5cc97d025473368f6d10de3621c882eb803f005957d848dad78c2ac1c23f7c8c6dfa6dcbd4c2d4c3eb6e9c4d4
║  c1120a8120d08ad0edfef6c08b4b9f79631fbae6f19371635ae739a841bfb0a16ed40b8d88f6c7ba515ea23ecc125bf0c476cae1e464926cc82d9a049e6cc830
║  42559e812c5aa1fd1660da70492ef6be157e1bc8718085024672dc2a3b964913b18f1038a955f48d87f559f55abab48b17fd6800ca96474d45e550d0cbf18e6d
║  aa70241acde5f0068b54c21a7d232865c6b81deaad7854c174fe396f600e29cd5d442c54da7b43898413adc2f010dfd8fe6f80b0b93b63a4d2da752c01750471
║  2d82ebaadacf91ff58b7eeb41a6c5d7b6d78151c34e007e33f40b14529cb438faaf4c7e3aeb86fc4d7c700a17a1c51cedcd7c6813f3ed7b1d82aefc77338dd7c
║  dfaddc9bc80aaacb141fa811ec92cfe72ec4df94e3deb7fc3be859bc4264b80da49c9b8a9833e142c09fa70701728f578ca737e5791b40eedebd9e7d36009680
║  06d7070ae295f6a2231843e847e63865234e060f08387d29558ebb456deb95939d5634c6211da6aad2a4e26a291c24778e444c80dbf2012e56a189de8a61f009
║  740866b03009a12eed412958699a9916e02fba62467b036517f01ae790227105dced6e05db63461ecb46f619c309c5afbc8e0e0cfbd33cce22554a07fead6dc4
║  cdf7b26b20ee3f9f5a6b6b600edb02d03a520a0a2a2bb019484e97178318dc4a03beea03f59b2d7df92740da3b8ad128f77230a145414a1abcce6cee15065dc7
║  bd42997ac66ac5d0df42168bbe8daa35fb85dc5fd98ea5671058c2f873338845db5278f7a02451bfa2d69368b661ec15d58495015eb90df940f10767c90c59cd
║  3b58d1b671f03f1721523d1b5d35c1259fa4d5e712b38a37fe60876dfdddec2b2cfdf08ba571108ccc5c306cd4e15dabf5d616bb442f1a0fb4a6a214846296ca
║  b9eea273fc7dc894064f029d30295d8fbe0328f4be2c3b4ef82c294699bd629a9429cc401906d4d213a59f53b58606b87558f09d1d0ffd461084c6f79ab42641
║  038772508898ac471b97505f0b92ca5a271b55359c6d2ea624bbda5237e791a8e81cf74b1550e7d5a85bc12fbd0c9cfc9d75beae781738969912593b7e97e2a4
║  ab3130555748da1da266a6bc816df08c8e59edd90103a6054dbddc3e53d47c4df0db7d317d95aab2a02920275504ab1cb680267fe5d2b848f5b9c25bee2d0b97
║  31a62ea38a2ecc3ec6755d56091336410969946bdee79bc73ce7267b07dfcc185c87104a248ca239039591b4aab5b62abf0d32808bfc6d68d756c6578c6d75ac
║  679f0ec5d620b8c2b19c44e8cc4097695cc4b7c3704875a480028e1ce2aa02eee1a59c1920e30ce35f8a4c8a53ff3c7646e2fb384adf64ef92edd281971f3bc9
║  e1f3047c1b9d14b6cc68603530b8861344b6e39498ef7b36fcefdec7f86f70d4078b97398b351581b92c82120df8a03eda72528325c1622ac46e8924388b88e0
║  88aff2e288c4f1a5c7c91e37817067d073ef1c18f7f4101b92b40e4ab3791e8e48a417b890f3675157496592422b6157dab42cd4bcf6d2bb86cab41cfae48b20
║  f0da42bda7fef18ae55aa3352f3460936a995ec7bf8b0b6c780d05b5e34719c8318c43b30c6089173f031b653a1a037764725af4e238566d5d297b8ab43c7d6a
║  0ea0a53ab734be1b5251ba1c2228d2451bf3b337929518771b94c4f9b54cde3edf53e07b8b4d796c2f0cdd421beadec63911574dafca6cb34015d374ae288363
║  0328f02704f7c137794fc509c6ec08fe5c13b0255f2eae1a5cd469dda5ba9c698ffcde3724979c166ccd6c6afcaa724b0a86f1e97ad440ab060d48dd6ef8da52
║  1ad7da429ce48639a011b20a24c98a0fa7e58cad3243769c9f4c19feaca6e974f9d73dd20214bea3353667ce6db69bde7932421d20691fa45646c9e19ad41f8c
║  a2d76940dc578df48da851a71cb9e661a4195bcd116f3c786103c15159c64ece39113416cfde350c5f7e937c68ed92024232df6c12061282b96f5c553d479bc8
║  2f0070eb9a76d0ed9c8bd1c380f131bb44733ddb35792ca9a855ffa845a7b773b0caa2e7dd453dda7acffe2f430fd5e1f2e05c0040752f4e640a312a0302a61e
║  17ef0602d3b4e57b31b77244c5976ae782fd8ff610576077c9c2fcd9d08fe1fb7a95560f0fdcee22e3eab87da15aa84f29cc3c1f132fe35cdf1ab4099089cab5
║  f731d268464ac273117aad2af255556cc82579a1c149d11b2b44a196217e4cff37d663af0d247c036b97e41906d0c9aab8f87f375110a94892175129e3eb7b47
║  1b4ac047ac28144da824ee4c49461defe357b0d508db08d19234a4a6ab9b4e1ddeda24eec011b34c16e896f119e3efe2403d428c6fc0d9ccd11d430d32e51ab0
║  c6fc50fefd56507ca3285cf270f2eb7da029bc04bb568ebc18345fa9edd4aa3d0da67061495167d9c52de2e6544e49221e1268145fb72cceb3fbce9c3ce33fed
║  77ec0ed51559ffb0a88e95d444d8e1446d75114b6115d7b4a02828a3010c7f134106085b53336b02cfe2d61fc01fbea2bcea96e15a5730acfd7989fd8c2dc17b
║  f9cdcd23fcfdeab00acd796ae1fcebf2e629ee24f6a0fc1c25e66b02c7e3367bfd54dbd317079377a44ff7acfee2f92dffd33eba80edd286aca15c365edc5787
║  6f69dbe778b95ec7ce8edfd9675af052fbf1ecf178e05e7cdc42645421f4d036223667c00d8b3cd622d88c26c65f6ba5f580be27f08b8f82184c26b49c5a5f27
║  044b7c9bc7a9af9fdca0e2205b5e9f3644df94675aa4ab360541eca47a93cd4fd4c7e3482148cdb3f444290a0392328a2f46447fd680436237bce7b5939dbf7b
║  ec7f252835424a059d3396037191f1f411dc3b747201970dd790103c9355e2fc18fba0a35ff6e46c1a89c51b14664d420437720c60497de5d38846358722a035
║  40c9f302fd8f60cb0d7068515d86f9a3ff901e4a109305c49de85db71819a19bb8487883c0ddcc546a1a9c7b867ada2f399b3c65fd829492f262883965cf4d43
║  0f5215797ea6765d06e76ceed332df8e1088e8e6e59a16e3e1fe6fd72f11703943d46c94381af654f587be14e6b369d6e0e077fccd62d3adf099291dc4e68b12
║  8085066cba51f7ae90715ab31fb4644e1a11715d2c7f6401186c10f1cce1d50e2a032c0bac12d806c136cb4cc2d64060b8b29bd715f60a7e5c4fd844ecdabbf1
║  af8d2bd5374e7bae073f6fb563552b3e8c7360508270e52e7237021e61161d5c48177b26c21de5bed173fd45c1d74c247f07d9a2c35f796534dea05359efa6a6
║  6967feb97c5577b8b3ae977fae91dd23b2e17cd6605043a596b85b9b8b3f1af2163b3f2a85613bf0393e9838740b62d3eb24f7c23c1569103100cd7a14d56f3e
║  c251ba4e12c9852b1c5a13b56d6ad9060bee5100fbf4af76a616f6aaefa448c4ee38636fd2f0b79d7cbf5a96c72fa2cdbc772e512c9540f93d412bb8c29f3bc3
║  7473ec0adbe0f9aa352100dcc986ed18f4244aa4f862a682bce306bd3fb184260225ab7d50aa081b0f0fea45e4dd26a1f9208e5e6de0656968935a3af441a8f6
║  3f25a124efc2de2aa9588ed8aa63faea591156107c25d8d7b4dc5ca092e843bb7a99f5605e17ec89077e10bf0814a6046e829fe60d14c53459a091c3e2b274f5
║  698a43d45680e5cd13d1a72bb98878612a3f899a2d4a8a92155aa84fbb76d24e95fde8881199a5db1475bbf75d4303bd2c3eef3c7b0960f3eee92fc29b71105a
║  4833ef076351d793bb6d7569219987ec5e26f26f1cb45541d8324aed17bdbe8f550a804985667e50bcdbfa58af97b12fd9af24e39d69135869f3a5c1d40511a0
║  8c86e49590c68fac16700993a7df269ed7c867a7471ad8e247bf795773c8ea6e1796ee0e3a2937bdda30991c2114943010984fda94aaf6ead097180071bf8f79
║  0c9ed64049502497e281b1f5490e0644f5a76d882253453175328968d78171c43dbf9698d5b0959c3af06dc93dd1f5b62fb36a9c0dd4c42a53a8baf57bffa65e
║  4b4f53c4c7ea1d3d46536063739fc9cee2e3ecf01f262d304352616be7f81c5894d6f901095254657b9ac0c9d01773a4bfd3e2343f545bc2cbf30821236d7ea8
║  eef4fc000000000000000006141e232d333a43
╚═══ 1 ═══╝
*)
