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
