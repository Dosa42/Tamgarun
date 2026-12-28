(*
UAGL ─ Sha512Kat_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The SHA-512 specification (theories/SHA512_Spec.ec) evaluated by EasyCrypt on
   two examples of FIPS 180-2, Appendix C.  No program occurs in this file.
   The list W holds W_0 ... W_79 of a block; A and E hold the working variables:
   before step t the variables a, b, c, d are A[t+3], ..., A[t] and e, f, g, h
   are E[t+3], ..., E[t].  EasyCrypt recomputes every entry of W, A and E.     *)
require import AllCore IntDiv List Bool StdOrder Ring BitEncoding.
(*---*) import IntOrder BS2Int.
from Jasmin require import JWord JUtils.
require import SHA512_Spec.

(* ------------------------------------------------------------------------- *)
(* Words as lists of 64 bits, element i with the weight 2^i, and functions on
   lists that EasyCrypt evaluates                                             *)

type wl = bool list.

op wd (l : wl) : W64.t = W64.init (fun i => nth false l i).

op hd1 (l : wl) : bool = with l = [] => false with l = x :: q => x.
op tl1 (l : wl) : wl = with l = [] => [] with l = x :: q => q.

op lxor3 (a b c : wl) : wl =
  with a = [] => []
  with a = x :: q => ((x ^^ hd1 b) ^^ hd1 c) :: lxor3 q (tl1 b) (tl1 c).

op lch (a b c : wl) : wl =
  with a = [] => []
  with a = x :: q => (if x then hd1 b else hd1 c) :: lch q (tl1 b) (tl1 c).

op lmaj (a b c : wl) : wl =
  with a = [] => []
  with a = x :: q => (if x then hd1 b \/ hd1 c else hd1 b /\ hd1 c) :: lmaj q (tl1 b) (tl1 c).

op lrot (n : int) (a : wl) : wl = drop n a ++ take n a.
op lshr (n : int) (z a : wl) : wl = drop n a ++ take n z.

op val (l : wl) : int =
  with l = [] => 0
  with l = x :: q => (if x then 1 else 0) + 2 * val q.

op z64 : wl =
  [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
   false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
   false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
   false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false].

lemma z64_size : size z64 = 64.
proof. by rewrite /z64. qed.

lemma wdE l i : 0 <= i < 64 => (wd l).[i] = nth false l i.
proof. by move=> h; rewrite /wd W64.initiE. qed.

lemma nth_hd (l : wl) : nth false l 0 = hd1 l.
proof. by case: l. qed.

lemma nth_tl (l : wl) i : 0 < i => nth false l i = nth false (tl1 l) (i - 1).
proof. by case: l => //= x q h; rewrite ifF 1:/#. qed.

lemma tl_size (l : wl) : size (tl1 l) = max 0 (size l - 1).
proof. by case: l => [| x q] /=; smt(size_ge0). qed.

lemma lxor3_nth a b c i : 0 <= i < size a => nth false (lxor3 a b c) i = ((nth false a i ^^ nth false b i) ^^ nth false c i).
proof.
elim: a b c i => /=; first by smt().
move=> x q ih b c i hi; case: (i = 0) => [-> | h0]; first by rewrite !nth_hd.
by rewrite ih 1:/# (nth_tl b i) 1:/# (nth_tl c i) 1:/#.
qed.

lemma lch_nth a b c i : 0 <= i < size a => nth false (lch a b c) i = if nth false a i then nth false b i else nth false c i.
proof.
elim: a b c i => /=; first by smt().
move=> x q ih b c i hi; case: (i = 0) => [-> | h0]; first by rewrite !nth_hd.
by rewrite ih 1:/# (nth_tl b i) 1:/# (nth_tl c i) 1:/#.
qed.

lemma lmaj_nth a b c i : 0 <= i < size a =>
  nth false (lmaj a b c) i = if nth false a i then nth false b i \/ nth false c i else nth false b i /\ nth false c i.
proof.
elim: a b c i => /=; first by smt().
move=> x q ih b c i hi; case: (i = 0) => [-> | h0]; first by rewrite !nth_hd.
by rewrite ih 1:/# (nth_tl b i) 1:/# (nth_tl c i) 1:/#.
qed.

lemma lxor3_size a b c : size (lxor3 a b c) = size a.
proof. by elim: a b c => //= q ih b c; rewrite ih. qed.
lemma lch_size a b c : size (lch a b c) = size a.
proof. by elim: a b c => //= q ih b c; rewrite ih. qed.
lemma lmaj_size a b c : size (lmaj a b c) = size a.
proof. by elim: a b c => //= q ih b c; rewrite ih. qed.
lemma lrot_size n a : 0 <= n <= size a => size (lrot n a) = size a.
proof. by move=> h; rewrite /lrot size_cat size_drop 1:/# size_take 1:/#; smt(). qed.
lemma lshr_size n a : 0 <= n <= 64 => size a = 64 => size (lshr n z64 a) = 64.
proof. by move=> h ha; rewrite /lshr size_cat size_drop 1:/# size_take 1:/# z64_size ha; smt(). qed.
lemma pow_cons ['a] (q : 'a list) : 2 ^ (1 + size q) = 2 * 2 ^ size q.
proof. by rewrite (IntID.addrC 1) IntID.exprS 1:size_ge0. qed.

lemma val_bnd l : 0 <= val l < 2 ^ size l.
proof. by elim: l => //= x q ih; rewrite pow_cons; smt(). qed.

lemma val_bs l : val l = bs2int l.
proof. by elim: l => //= [| x q ih]; [rewrite bs2int_nil | rewrite bs2int_cons ih /b2i]. qed.

lemma wd_val l : size l = 64 => to_uint (wd l) = val l.
proof.
move=> h; rewrite val_bs W64.to_uintE; congr; apply (eq_from_nth false); first by rewrite W64.size_w2bits h.
by rewrite W64.size_w2bits => i hi; rewrite -(wdE l i hi) W64.get_w2bits.
qed.

lemma wd_rotr n a : 0 < n < 64 => size a = 64 => wd (lrot n a) = ROTR n (wd a).
proof.
move=> hn ha; apply W64.wordP => i hi; rewrite wdE // /ROTR W64.orwE W64.shrwE W64.shlwE hi /=.
rewrite /lrot nth_cat size_drop 1:/# ha; case: (i < 64 - n) => hin.
+ rewrite ifT 1:/# nth_drop 1,2:/# wdE 1:/# (W64.get_out _ (i - (64 - n))) 1:/# /=.
  by congr; ring.
rewrite ifF 1:/# nth_take 1,2:/# (W64.get_out _ (i + n)) 1:/# wdE 1:/# /=.
by congr; smt().
qed.

lemma z64_nth i : nth false z64 i = false.
proof. by rewrite /z64 /=; smt(). qed.

lemma wd_shr n a : 0 < n < 64 => size a = 64 => wd (lshr n z64 a) = SHR n (wd a).
proof.
move=> hn ha; apply W64.wordP => i hi; rewrite wdE // /SHR W64.shrwE hi /=.
rewrite /lshr nth_cat size_drop 1:/# ha; case: (i < 64 - n) => hin.
+ by rewrite ifT 1:/# nth_drop 1,2:/# wdE 1:/#; congr; ring.
by rewrite ifF 1:/# nth_take 1,2:/# z64_nth (W64.get_out _ (i + n)) 1:/#.
qed.

lemma wd_ch a b c : size a = 64 => wd (lch a b c) = Ch (wd a) (wd b) (wd c).
proof.
move=> ha; apply W64.wordP => i hi; rewrite wdE // lch_nth 1:ha // /Ch W64.xorwE !W64.andwE W64.invwE hi !wdE //=.
by case: (nth false a i); case: (nth false b i); case: (nth false c i).
qed.

lemma wd_maj a b c : size a = 64 => wd (lmaj a b c) = Maj (wd a) (wd b) (wd c).
proof.
move=> ha; apply W64.wordP => i hi; rewrite wdE // lmaj_nth 1:ha // /Maj !W64.xorwE !W64.andwE !wdE //=.
by case: (nth false a i); case: (nth false b i); case: (nth false c i).
qed.

lemma wd_xor3 a b c : size a = 64 => wd (lxor3 a b c) = wd a `^` wd b `^` wd c.
proof. by move=> ha; apply W64.wordP => i hi; rewrite wdE // lxor3_nth 1:ha // !W64.xorwE !wdE. qed.

op lS0 (a : wl) : wl = lxor3 (lrot 28 a) (lrot 34 a) (lrot 39 a).
op lS1 (a : wl) : wl = lxor3 (lrot 14 a) (lrot 18 a) (lrot 41 a).
op ls0 (a : wl) : wl = lxor3 (lrot 1 a) (lrot 8 a) (lshr 7 z64 a).
op ls1 (a : wl) : wl = lxor3 (lrot 19 a) (lrot 61 a) (lshr 6 z64 a).

lemma wd_sig a : size a = 64 =>
  wd (lS0 a) = Sigma0 (wd a) /\ wd (lS1 a) = Sigma1 (wd a) /\ wd (ls0 a) = sigma0 (wd a) /\ wd (ls1 a) = sigma1 (wd a).
proof.
move=> ha; rewrite /lS0 /lS1 /ls0 /ls1 !wd_xor3 ?lrot_size ?ha // !wd_rotr // !wd_shr //.
qed.

lemma sig_size a : size a = 64 => size (lS0 a) = 64 /\ size (lS1 a) = 64 /\ size (ls0 a) = 64 /\ size (ls1 a) = 64.
proof. by move=> ha; rewrite /lS0 /lS1 /ls0 /ls1 !lxor3_size !lrot_size ?ha. qed.

(* ------------------------------------------------------------------------- *)
(* The functions of 4.1.3 on integers                                        *)

abbrev M64 = 18446744073709551616.
op u64 (x : int) : bool = 0 <= x < M64.
op pow64 : int list =
  [1; 2; 4; 8; 16; 32;
   64; 128; 256; 512; 1024; 2048;
   4096; 8192; 16384; 32768; 65536; 131072;
   262144; 524288; 1048576; 2097152; 4194304; 8388608;
   16777216; 33554432; 67108864; 134217728; 268435456; 536870912;
   1073741824; 2147483648; 4294967296; 8589934592; 17179869184; 34359738368;
   68719476736; 137438953472; 274877906944; 549755813888; 1099511627776; 2199023255552;
   4398046511104; 8796093022208; 17592186044416; 35184372088832; 70368744177664; 140737488355328;
   281474976710656; 562949953421312; 1125899906842624; 2251799813685248; 4503599627370496; 9007199254740992;
   18014398509481984; 36028797018963968; 72057594037927936; 144115188075855872; 288230376151711744; 576460752303423488;
   1152921504606846976; 2305843009213693952; 4611686018427387904; 9223372036854775808].
op bl (x : int) : wl = map (fun q => x %/ q %% 2 = 1) (map (fun i => 2 ^ i) (iota_ 0 64)).
op iS0 (x : int) : int = val (lS0 (bl x)).
op iS1 (x : int) : int = val (lS1 (bl x)).
op is0 (x : int) : int = val (ls0 (bl x)).
op is1 (x : int) : int = val (ls1 (bl x)).
op iCh (x y z : int) : int = val (lch (bl x) (bl y) (bl z)).
op iMaj (x y z : int) : int = val (lmaj (bl x) (bl y) (bl z)).

lemma bl_size x : size (bl x) = 64.
proof. by rewrite /bl !size_map size_iota. qed.

lemma bl_wd x : u64 x => wd (bl x) = W64.of_int x.
proof.
move=> h; apply W64.wordP => i hi; rewrite wdE // W64.get_to_uint hi /= W64.of_uintK (modz_small x) //.
by rewrite /bl (nth_map 0) 1:size_map 1:size_iota // (nth_map 0) 1:size_iota // nth_iota //= /#.
qed.

lemma blE : bl = fun x => map (fun q => x %/ q %% 2 = 1) pow64.
proof. by apply fun_ext => x; rewrite /bl /pow64 -iotaredE. qed.

lemma val_wd l : size l = 64 => W64.of_int (val l) = wd l.
proof. by move=> h; rewrite -wd_val // W64.to_uintK. qed.

lemma i_sig x : u64 x =>
  Sigma0 (W64.of_int x) = W64.of_int (iS0 x) /\ Sigma1 (W64.of_int x) = W64.of_int (iS1 x) /\
  sigma0 (W64.of_int x) = W64.of_int (is0 x) /\ sigma1 (W64.of_int x) = W64.of_int (is1 x).
proof.
move=> h; have [h1 [h2 [h3 h4]]] := wd_sig (bl x) (bl_size x); have [s1 [s2 [s3 s4]]] := sig_size (bl x) (bl_size x).
by rewrite -(bl_wd x h) -h1 -h2 -h3 -h4 /iS0 /iS1 /is0 /is1 !val_wd.
qed.

lemma i_ch x y z : u64 x => u64 y => u64 z =>
  Ch (W64.of_int x) (W64.of_int y) (W64.of_int z) = W64.of_int (iCh x y z) /\
  Maj (W64.of_int x) (W64.of_int y) (W64.of_int z) = W64.of_int (iMaj x y z).
proof.
move=> hx hy hz; rewrite -(bl_wd x hx) -(bl_wd y hy) -(bl_wd z hz) /iCh /iMaj !val_wd ?lch_size ?lmaj_size ?bl_size //.
by rewrite wd_ch ?bl_size // wd_maj ?bl_size.
qed.

(* ------------------------------------------------------------------------- *)
(* The tests of the lists W, A and E                                         *)

abbrev "_.[_]" (l : int list) (i : int) = nth 0 l i.

op [opaque] wrow (w2 w7 w15 w16 w : int) : bool = w = (is1 w2 + w7 + is0 w15 + w16) %% M64.
op [opaque] srow (a b c d e f g h k w a' e' : int) : bool =
  a' = (h + iS1 e + iCh e f g + k + w + (iS0 a + iMaj a b c)) %% M64 /\ e' = (d + (h + iS1 e + iCh e f g + k + w)) %% M64.
op wchk (W : int list) (t : int) : bool = wrow W.[t - 2] W.[t - 7] W.[t - 15] W.[t - 16] W.[t].
op schk (W A E : int list) (t : int) : bool =
  srow A.[t + 3] A.[t + 2] A.[t + 1] A.[t] E.[t + 3] E.[t + 2] E.[t + 1] E.[t] K512.[t] W.[t] A.[t + 4] E.[t + 4].

op [opaque] hvi (h : int list) : hv = hv_of (map W64.of_int h).
op [opaque] st (A E : int list) (t : int) : int list = [A.[t + 3]; A.[t + 2]; A.[t + 1]; A.[t]; E.[t + 3]; E.[t + 2]; E.[t + 1]; E.[t]].

lemma of_mod x : W64.of_int (x %% M64) = W64.of_int x.
proof. by apply W64.to_uint_eq; rewrite !W64.of_uintK /= modz_mod. qed.

lemma nth_u64 (l : int list) i : all u64 l => u64 l.[i].
proof.
move=> h; case: (0 <= i < size l) => hi; last by rewrite nth_out.
by move: h; rewrite List.allP => /(_ l.[i] _) //; apply mem_nth.
qed.

lemma iteri_cert ['a] (f : int -> 'a -> 'a) (S : int -> 'a) n :
  0 <= n => (forall t, 0 <= t < n => f t (S t) = S (t + 1)) => iteri n f (S 0) = S n.
proof.
elim: n => [| n hn ih] h; first by rewrite iteri0.
by rewrite iteriS // ih /= 1:/# h /#.
qed.

lemma sched_cert (M : int -> W64.t) (W : int list) :
  size W = 80 => all u64 W => (forall t, 0 <= t < 16 => M t = W64.of_int W.[t]) => (forall t, 16 <= t < 80 => wchk W t) =>
  sched M 80 = map W64.of_int W.
proof.
move=> hs hu h1 h2; rewrite /sched.
have -> : [] = map W64.of_int (take 0 W) by rewrite take0.
rewrite (iteri_cert _ (fun t => map W64.of_int (take t W)) 80) //=; last by rewrite -hs take_size.
move=> t ht; have hn : forall j, 0 <= j < t => nth W64.zero (map W64.of_int (take t W)) j = W64.of_int W.[j].
+ by move=> j hj; rewrite (nth_map 0) 1:size_take 1:/# 1:/# nth_take /#.
rewrite (take_nth 0) 1:/# map_rcons; congr; case: (t < 16) => h16; first by apply h1 => /#.
have := h2 t _; first by smt().
have [_ [_ [_ e1]]] := i_sig W.[t - 2] (nth_u64 W (t - 2) hu); have [_ [_ [e0 _]]] := i_sig W.[t - 15] (nth_u64 W (t - 15) hu).
by rewrite /wchk /wrow !hn 1..4:/# e1 e0 => ->; rewrite of_mod !W64.of_intD.
qed.

lemma round_cert (W A E : int list) t : size W = 80 => all u64 A => all u64 E => 0 <= t < 80 => schk W A E t =>
  round (map W64.of_int W) t (hvi (st A E t)) = hvi (st A E (t + 1)).
proof.
move=> hs hA hE ht; rewrite /schk /round; move: (nth 0 K512 t) => k; rewrite /srow => -[ea ee].
have [_ [e1 _]] := i_sig E.[t + 3] (nth_u64 E (t + 3) hE); have [e0 _] := i_sig A.[t + 3] (nth_u64 A (t + 3) hA).
have [ec _] := i_ch E.[t + 3] E.[t + 2] E.[t + 1] (nth_u64 E (t + 3) hE) (nth_u64 E (t + 2) hE) (nth_u64 E (t + 1) hE).
have [_ em] := i_ch A.[t + 3] A.[t + 2] A.[t + 1] (nth_u64 A (t + 3) hA) (nth_u64 A (t + 2) hA) (nth_u64 A (t + 1) hA).
rewrite /hvi /st /hv_of /= (nth_map 0) 1:hs // e1 e0 ec em.
by rewrite ea ee !of_mod !W64.of_intD.
qed.

op bchk (W A E : int list) (H D : int list) : bool =
  size W = 80 /\ all u64 W /\ all u64 A /\ all u64 E /\ st A E 0 = H /\
  D = map (fun i => ((st A E 80).[i] + H.[i]) %% M64) [0; 1; 2; 3; 4; 5; 6; 7].

lemma block_cert (M : int -> W64.t) (W A E H D : int list) :
  bchk W A E H D => (forall t, 0 <= t < 16 => M t = W64.of_int W.[t]) =>
  (forall t, 16 <= t < 80 => wchk W t) => (forall t, 0 <= t < 80 => schk W A E t) =>
  compress (hvi H) M = hvi D.
proof.
rewrite /bchk => -[#] hs hW hA hE eH -> h1 h2 h3; rewrite /compress (sched_cert M W) // -eH.
rewrite (iteri_cert _ (fun t => hvi (st A E t)) 80) 1://.
+ by move=> t ht /=; apply round_cert => //; apply h3.
by rewrite /= /addhv /hvi /st /hv_of /= !of_mod !W64.of_intD.
qed.

(* ------------------------------------------------------------------------- *)
(* A message m, given by the integers of its bytes, and the padded message p  *)

lemma nseqE ['a] (n : int) (x : 'a) : nseq n x = map (fun _ => x) (iota_ 0 n).
proof.
case: (0 <= n) => h; last by rewrite nseq0_le 1:/# iota0 /#.
apply (eq_from_nth witness); first by rewrite size_map size_iota size_nseq.
by rewrite size_nseq => i hi; rewrite nth_nseq 1:/# (nth_map 0) ?size_iota /#.
qed.

op bv (q : int list) : int = foldl (fun a b => 256 * a + b) 0 q.

lemma bv_word (q : int list) : all (fun b => 0 <= b < 256) q => be_word (map W8.of_int q) = W64.of_int (bv q).
proof.
move=> hq; rewrite /be_word /bv; congr.
have : forall a, foldl (fun a b => 256 * a + W8.to_uint b) a (map W8.of_int q) = foldl (fun a b => 256 * a + b) a q; last by move=> ->.
elim: q hq => //= b l ih [hb hl] a; rewrite ih // W8.of_uintK /= (modz_small b) //; smt().
qed.

op [opaque] mchk (p W : int list) (i t : int) : bool = W.[t] = bv (take 8 (drop (128 * i + 8 * t) p)).

lemma mchkP (p W : int list) i t : all (fun b => 0 <= b < 256) p => mchk p W i t => msgw (map W8.of_int p) i t = W64.of_int W.[t].
proof.
move=> hp; rewrite /mchk /msgw -map_drop -map_take => ->; apply bv_word.
by apply/List.allP => x /mem_take /mem_drop hx; move: hp; rewrite List.allP => /(_ x hx).
qed.

lemma all_iota (P : int -> bool) a n t : all P (iota_ a n) => a <= t < a + n => P t.
proof. by rewrite List.allP => h ht; apply h; rewrite mem_iota /#. qed.

op blk (p W A E H D : int list) (i : int) : bool =
  bchk W A E H D /\ all (mchk p W i) (iota_ 0 16) /\ all (wchk W) (iota_ 16 64) /\ all (schk W A E) (iota_ 0 80).

lemma blkP p W A E H D i : all (fun b => 0 <= b < 256) p => blk p W A E H D i => compress (hvi H) (msgw (map W8.of_int p) i) = hvi D.
proof.
move=> hp [h0 [h1 [h2 h3]]]; apply (block_cert _ W A E) => // t ht.
+ by apply mchkP => //; have := all_iota _ _ _ t h1 ht.
+ by have := all_iota _ 16 64 t h2 _; first by smt().
by have := all_iota _ 0 80 t h3 _; first by smt().
qed.

lemma hv_bytes_ints (D : int list) : size D = 8 => all u64 D => hv_bytes (hvi D) = flatten (map (be_bytes 8) D).
proof.
move=> hs hD; have h : forall i, 0 <= i < 8 => to_uint (nth W64.zero (map W64.of_int D) i) = D.[i].
+ by move=> i hi; rewrite (nth_map 0) 1:hs // of_uintK modz_small //; apply (nth_u64 D i hD).
rewrite /hv_bytes /hvi /hv_of /= !h //; congr.
by rewrite -{9}(mkseq_nth 0 D) hs /mkseq -iotaredE.
qed.

(* ------------------------------------------------------------------------- *)
(* C.1: the message "abc", one block *)

op m_abc : int list =
  [97; 98; 99].
op p_abc : int list =
  [97; 98; 99; 128; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 24].
op W0_abc : int list =
  [0x6162638000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000000;
   0x0000000000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000000;
   0x0000000000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000000;
   0x0000000000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000018;
   0x6162638000000000; 0x00030000000000c0; 0x0a9699a24c700003; 0x00000c0060000603;
   0x549ef62639858996; 0x00c0003300003c00; 0x1497007a8a0e9dbc; 0x62e56500cc0780f0;
   0x7760dd475a538797; 0xf1554b711c1c0003; 0xca2993a4345d9ff2; 0x5e0e66b5c783dd32;
   0xe25a625d00494b62; 0x9f44486fb1e4fbd2; 0xb31b8c2b06085f2f; 0x0e987660934142f6;
   0xa4af2cfd09fbb924; 0xad289e2e0bd53186; 0x3c74563aa2f9673e; 0x6ccdcd14cc14b53f;
   0xc3f925b337f22bde; 0x5bcc77a75ad95b54; 0x3ec2257adca09a52; 0x28246960001fc5eb;
   0x04e33a75ce2be88a; 0x7d5314b3c359e0e7; 0xaef7a285ff251266; 0x0b8472581deea04f;
   0xb174e26eddc7b033; 0x5d63bae58ddd88de; 0x4c044007b744ccbb; 0xe6a9aa4d74dc7d43;
   0xebeaf1237248019c; 0x361e80b2d00f3193; 0x2e9839125df3b175; 0x3319629293ad5363;
   0x9cbc5d89ac1b89d5; 0x275e23ffeeca50b7; 0x3b80d680bf69ef58; 0x0d0696933945a125;
   0x7533eabcb786ff00; 0xb89826cee6fbf0e5; 0x249b4fbcad623e9f; 0x4aea9df2b02d6f1e;
   0x2cc57475a55e8d8f; 0xb2574ae938d8be89; 0xc1b35a57b16d6aea; 0xcc4918b5949206bb;
   0x5099c3add79f90ec; 0x5ea81d78e7660bf1; 0xebee6267405ac2a9; 0xb01f21926108a4ab;
   0x786433dd2fe65556; 0xc54a6eaa24a0552c; 0xb3c8f1530bdbaa9e; 0xbb8abfe56f469338;
   0xf63d4265cc1c5a78; 0xbe8355ea73129afb; 0x49e2db8ebdcfbeb5; 0x82269d4a883a3d99;
   0xfdf53df3011f362b; 0x464af5671d71c12e; 0xe449b68198ec611c; 0x92aeeed1a7bcf7d2].
op A0_abc : int list =
  [0xa54ff53a5f1d36f1; 0x3c6ef372fe94f82b; 0xbb67ae8584caa73b; 0x6a09e667f3bcc908;
   0xf6afceb8bcfcddf5; 0x1320f8c9fb872cc0; 0xebcffc07203d91f3; 0x5a83cb3e80050e82;
   0xb680953951604860; 0xaf573b02403e89cd; 0xc4875b0c7abc076b; 0x8093d195e0054fa3;
   0xf1eca5544cb89225; 0x81782d4a5db48f03; 0x69854c4aa0f25b59; 0xdb0a9963f80c2eaa;
   0x5e41214388186c14; 0x44249631255d2ca0; 0xfa967eed85a08028; 0x0ae07c86b1181c75;
   0xcaf81a425d800537; 0x4725be249ad19e6b; 0x3c4b4104168e3edb; 0x9a3fb4d38ab6cf06;
   0x8dc5ae65569d3855; 0xda34d6673d452dcf; 0x3e2644567b709a78; 0x4f6877b58fe55484;
   0x9aff71163fa3a940; 0x0bc5f791f8e6816b; 0x884c3bc27bc4f941; 0xeab4a9e5771b8d09;
   0xe62349090f47d30a; 0x74bf40f869094c63; 0x4c4fbbb75f1873a6; 0xff4d3f1f0d46a736;
   0xa0509015ca08c8d4; 0x60d4e6995ed91fe6; 0x2c59ec7743632621; 0x1a081afc59fdbc2c;
   0x88df85b0bbe77514; 0x002bb8e4cd989567; 0xb3bb8542b3376de5; 0x8e01e125b855d225;
   0xb01521dd6a6be12c; 0xe96f89dd48cbd851; 0xbc05ba8de5d3c480; 0x35d7e7f41defcbd5;
   0xc47c9d5c7ea8a234; 0x021fbadbabab5ac6; 0xf61e672694de2d67; 0x6b69fc1bb482feac;
   0x571f323d96b3a047; 0xca9bd862c5050918; 0x813a43dd2c502043; 0xd43f83727325dd77;
   0x03df11b32d42e203; 0xd63f68037ddf06aa; 0xf650857b5babda4d; 0x63b460e42748817e;
   0x7a52912943d52b05; 0x4b81c3aec976ea4b; 0x581ecb3355dcd9b8; 0x2c074484ef1eac8c;
   0x3857dfd2fc37d3ba; 0xcfcd928c5424e2b6; 0xa81dedbb9f19e643; 0xab44e86276478d85;
   0x5a806d7e9821a501; 0xeeb9c21bb0102598; 0x46c4210ab2cc155d; 0x54ba35cf56a0340e;
   0x181839d609c79748; 0xfb6aaae5d0b6a447; 0x7652c579cb60f19c; 0xf15e9664b2803575;
   0x358406d165aee9ab; 0x20878dcd29cdfaf5; 0x33d48dabb5521de2; 0xc8960e6be864b916;
   0x654ef9abec389ca9; 0xd67806db8b148677; 0x10d9c4c4295599f6; 0x73a54f399fa4b1b2].
op E0_abc : int list =
  [0x5be0cd19137e2179; 0x1f83d9abfb41bd6b; 0x9b05688c2b3e6c1f; 0x510e527fade682d1;
   0x58cb02347ab51f91; 0xc3d4ebfd48650ffa; 0xdfa9b239f2697812; 0x0b47b4bb1928990e;
   0x745aca4a342ed2e2; 0x96f60209b6dc35ba; 0x5a6c781f54dcc00c; 0x86f67263a0f0ec0a;
   0xd0403c398fc40002; 0x00091f460be46c52; 0xd375471bde1ba3f4; 0x475975b91a7a462c;
   0xcdf3bff2883fc9d9; 0x860acf9effba6f61; 0x874bfe5f6aae9f2f; 0xa77b7c035dd4c161;
   0x2deecc6b39d64d78; 0xf47e8353f8047455; 0x29695fd88d81dbd0; 0xf14998dd5f70767e;
   0x4bb9e66d1145bfdc; 0x8e30ff09ad488753; 0x0ac2b11da8f571c6; 0xc66005f87db55233;
   0xd3ecf13769180e6f; 0x6ddf1fd7edcce336; 0xe6e48c9a8e948365; 0x09068a4e255a0dac;
   0x0fcdf99710f21584; 0xf0aec2fe1437f085; 0x73e025d91b9efea3; 0x3cd388e119e8162e;
   0xe1034573654a106f; 0xefabbd8bf47c041a; 0x0fbae670fa780fd3; 0xf098082f502b44cd;
   0x8fbfd0162bbf4675; 0x66adcfa249ac7bbd; 0xb49596c20feba7de; 0x0c710a47ba6a567b;
   0x169008b3a4bb170b; 0xf0996439e7b50cb1; 0x639cb938e14dc190; 0xcc5100997f5710f2;
   0x858d832ae0e8911c; 0xe95c2a57572d64d9; 0xc6bc35740d8daa9a; 0x35264334c03ac8ad;
   0x271580ed6c3e5650; 0xdfe091dab182e645; 0x07a0d8ef821c5e1a; 0x483f80a82eaee23e;
   0x504f94e40591cffa; 0xa6781efe1aa1ce02; 0x9ccfb31a86df0f86; 0xc6b4dd2a9931c509;
   0xd2e89bbd91e00be0; 0x70505988124351ac; 0x6a3c9b0f71c8bf36; 0x4797cde4ed370692;
   0xa6af4e9c9f807e51; 0x09aee5bda1644de5; 0x84058865d60a05fa; 0xcd881ee59ca6bc53;
   0xaa84b086688a5c45; 0x3b5fed0d6a1f96e1; 0x29fab5a7bff53366; 0x1c66f46d95690bcf;
   0x0ada78ba2d446140; 0xe3711cb6564d112d; 0xaff62c9665ff80fa; 0x947c3dfafee570ef;
   0x8c7b5fd91a794ca0; 0x054d3536539948d0; 0x2ba18245b50de4cf; 0x995019a6ff3ba3de;
   0xceb9fc3691ce8326; 0x25c96a7768fb2aa3; 0x9bb4d39778c07f9e; 0xd08446aa79693ed7].
op D0_abc : int list =
  [0xddaf35a193617aba; 0xcc417349ae204131; 0x12e6fa4e89a97ea2; 0x0a9eeee64b55d39a;
   0x2192992a274fc1a8; 0x36ba3c23a3feebbd; 0x454d4423643ce80e; 0x2a9ac94fa54ca49f].

lemma blk0_abc : blk p_abc W0_abc A0_abc E0_abc H512 D0_abc 0.
proof.
rewrite /blk -!iotaredE; split; first by rewrite /bchk /st; cbv.
split; first by rewrite /mchk; cbv.
split; first by cbv; rewrite /wchk /W0_abc /=; rewrite /wrow /is0 /is1 blE; cbv.
by cbv; rewrite /schk /K512 /W0_abc /A0_abc /E0_abc /=; rewrite /srow /iS0 /iS1 /iCh /iMaj blE; cbv.
qed.

lemma sha512_abc : SHA512 (map W8.of_int m_abc) =
  be_bytes 64 0xddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f.
proof.
have hp : pad (map W8.of_int m_abc) = map W8.of_int p_abc.
+ by rewrite /pad /m_abc /p_abc nseqE /= -iotaredE /be_bytes /mkseq -iotaredE.
have hb : all (fun b => 0 <= b < 256) p_abc by cbv.
have hs : size (map W8.of_int p_abc) %/ 128 = 1 by rewrite size_map; cbv.
rewrite /SHA512 /= hp hs /hblocks -/(hvi H512) (iteriS 0) // iteri0 //=.
rewrite (blkP _ _ _ _ _ _ _ hb blk0_abc).
rewrite hv_bytes_ints 1,2:/D0_abc //.
by rewrite /D0_abc /be_bytes /mkseq -!iotaredE.
qed.

(* ------------------------------------------------------------------------- *)
(* C.2: the 896-bit message "abcdefghbcdefghi...nopqrstu", two blocks *)

op m_abcdefgh : int list =
  [97; 98; 99; 100; 101; 102; 103; 104; 98; 99; 100; 101; 102; 103; 104; 105; 99; 100; 101; 102;
   103; 104; 105; 106; 100; 101; 102; 103; 104; 105; 106; 107; 101; 102; 103; 104; 105; 106; 107; 108;
   102; 103; 104; 105; 106; 107; 108; 109; 103; 104; 105; 106; 107; 108; 109; 110; 104; 105; 106; 107;
   108; 109; 110; 111; 105; 106; 107; 108; 109; 110; 111; 112; 106; 107; 108; 109; 110; 111; 112; 113;
   107; 108; 109; 110; 111; 112; 113; 114; 108; 109; 110; 111; 112; 113; 114; 115; 109; 110; 111; 112;
   113; 114; 115; 116; 110; 111; 112; 113; 114; 115; 116; 117].
op p_abcdefgh : int list =
  [97; 98; 99; 100; 101; 102; 103; 104; 98; 99; 100; 101; 102; 103; 104; 105; 99; 100; 101; 102;
   103; 104; 105; 106; 100; 101; 102; 103; 104; 105; 106; 107; 101; 102; 103; 104; 105; 106; 107; 108;
   102; 103; 104; 105; 106; 107; 108; 109; 103; 104; 105; 106; 107; 108; 109; 110; 104; 105; 106; 107;
   108; 109; 110; 111; 105; 106; 107; 108; 109; 110; 111; 112; 106; 107; 108; 109; 110; 111; 112; 113;
   107; 108; 109; 110; 111; 112; 113; 114; 108; 109; 110; 111; 112; 113; 114; 115; 109; 110; 111; 112;
   113; 114; 115; 116; 110; 111; 112; 113; 114; 115; 116; 117; 128; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 3; 128].
op W0_abcdefgh : int list =
  [0x6162636465666768; 0x6263646566676869; 0x636465666768696a; 0x6465666768696a6b;
   0x65666768696a6b6c; 0x666768696a6b6c6d; 0x6768696a6b6c6d6e; 0x68696a6b6c6d6e6f;
   0x696a6b6c6d6e6f70; 0x6a6b6c6d6e6f7071; 0x6b6c6d6e6f707172; 0x6c6d6e6f70717273;
   0x6d6e6f7071727374; 0x6e6f707172737475; 0x8000000000000000; 0x0000000000000000;
   0xa664f76ff06ef569; 0x28e76ff06ef565e9; 0x98830cdd97c1d8fd; 0x1b163615c1d95fea;
   0xafd4cf3594335dda; 0x36a59f8c94861081; 0x5a96f760651aff17; 0xcac339b5046ff7bc;
   0xe11bf26b54987ee6; 0xf5bf53621b93944d; 0x508bc4b9b2cef86a; 0x3ae89b996b6e2ec8;
   0xc0aa597338d38285; 0x1cfce1ca053e5723; 0xc0c4149e45c134fa; 0xca6567623a9f4974;
   0x3cebd5d30959a2cd; 0x63876fe6c0197e3a; 0x8f06701a5e30dda3; 0x9a4cd94e058a29a2;
   0x4896bb58d06d9d1a; 0x474a1f30fbd83b08; 0xf370018c343bd8fc; 0xdb8abdbd8443da4e;
   0xdeb71ca051d729bd; 0x6bec5df9112d0ec4; 0xd409950ec2cde295; 0xe6a9fd072b9061e4;
   0xd49e230eb1022272; 0xe679fce13936b511; 0x90a828defbb9e1e8; 0xe34196cff0fb042f;
   0x6f7e6651090d7de4; 0x15a783df0fa3d3f6; 0x3a2b6ded1b12c627; 0x84922502292eb549;
   0xe3f4af8d37cca137; 0x4cca28eb8b4512c3; 0x8167ac1d492fa436; 0x637b81eb0684390f;
   0xe366e910aefb2425; 0xc200a94f866834a7; 0x6b592de370f1f08e; 0xf96b110fc7210f9b;
   0x69f487372c07643b; 0xf315f02c056b9422; 0x762d3b41d71883dd; 0x839eba253ce061b2;
   0xcf36f9328f270621; 0x4e2a78b5dfee446b; 0x58aa4f816142fc2f; 0x6f4afbf8c90f40b2;
   0xd87027e67cda4251; 0xce249ce8d9cb5b47; 0x4bc9775cc0374ad0; 0x21bde7c2fadacb18;
   0x2f164d64fef91e4d; 0x29c74417e75a87e2; 0x9d29f781db7a9fec; 0x7f7d0fa0a13eb782;
   0x4b7f729c5ed664a3; 0xd252194a1a1d9a46; 0x207922292cc456c2; 0x9d10879c078a5135].
op A0_abcdefgh : int list =
  [0xa54ff53a5f1d36f1; 0x3c6ef372fe94f82b; 0xbb67ae8584caa73b; 0x6a09e667f3bcc908;
   0xf6afce9d2263455d; 0x0b7056a534ae5f62; 0x2ca82233760c9942; 0xa023f17ce52cda7b;
   0x8f0a67d9d591a1a7; 0xb466267371acc493; 0x658269f1a312fccd; 0x65e3519c5b88181b;
   0x56604fbb4b6393ec; 0xc4562769a37d02c0; 0x27c0b4c9186e1736; 0xf17f52fb02f4eb74;
   0xf2c245ac903d4a35; 0x9b04175ea8090daa; 0x481b8a6ee5e07031; 0x9356ac3ec3e51459;
   0xb889ed34abd7aa37; 0xbf537b1f3edc7381; 0xd4e44d54e8242ad8; 0x05f3fba454e5de3d;
   0xcdb73772dc0248bf; 0x1d47a3268ff677ed; 0xaf4e23eb622d0df4; 0xbe50606778de14a6;
   0x821e44f6678ac478; 0x0c852b1359a77c18; 0xebb574fad4b7a7e4; 0xa092821c3cdf08da;
   0x82ba2e1a2df2a4f1; 0x1959ad991c63d06a; 0x9b32d4cacd9a625b; 0xdc55339f4d841965;
   0xfdebb1283b12514f; 0xb44c7975a83e3334; 0x0bac61bfc53d18b7; 0x392893c22e75856a;
   0x824408631432e09b; 0xa64162f151a8c1cb; 0x922537abad1e95a1; 0xb80591f6fbfadcde;
   0x08f151f4b8d0fa2e; 0x12b5fcc2b68f65c0; 0xa71bf5bd64289948; 0x890c2cd670c4aea3;
   0xca61990b43297ffc; 0x7196e8fa538ba4bf; 0x1f0720944dbeb6a4; 0xd6d4f8608b8ab199;
   0x88761eb67845978e; 0x7d40e6be47d85702; 0x7d0d988df5768598; 0x48a8b60575b37f31;
   0x6bc425af294bbf79; 0x307a456158ee8849; 0xaf36382c8fd716be; 0x810ebee951c64ca1;
   0x2dd7659f1b4d13cd; 0x5ac712acff4b98be; 0xc1af358833cb03c0; 0x88a306074d388c7d;
   0xf11bfd0cf67d3040; 0x1f065e7828ed4e1b; 0xaebde39f2bc42ec1; 0xd35a94706e3e5df2;
   0xd72d727c53e09ab9; 0x3a7235e5a4051d94; 0xf7f510fe73ef7e76; 0x23c2acfb393523e9;
   0x0307d241a1ed7121; 0x191814d82f0a16fb; 0x0a1ed41b6da18c01; 0x8a3f07db93f6c827;
   0x002744d87ef80d28; 0x778dc7880a4a2aa0; 0xa3f11de5ede05b11; 0x629c8ae6ecd8af4b;
   0xc9a8c1e2d063ce94; 0xc517cba6a09bb26a; 0x11e3570e06e3b74e; 0xd90f1b1237b3a561].
op E0_abcdefgh : int list =
  [0x5be0cd19137e2179; 0x1f83d9abfb41bd6b; 0x9b05688c2b3e6c1f; 0x510e527fade682d1;
   0x58cb0218e01b86f9; 0xf8c7198fe39e4c8c; 0x303eccccd65953de; 0xffdee5eedcc9ca42;
   0xcb4cfbb166505f2f; 0x73d6c84c54d399ee; 0xcdc40314975fb275; 0xa657850ab3970c5a;
   0xe8b3be22fbe64df7; 0x0062e70a1ef705c1; 0xbc9740477a18ae2d; 0xbe58522cb9590ee1;
   0x49d5fa3a16dcd502; 0xec9c5e98ff98760d; 0xe4d35b613a5ac420; 0x701f17d27582443b;
   0x1d05d9ba779a1a78; 0xc362ff9cf932951d; 0x459e4e6888919f36; 0xcaed4b5fa322b984;
   0xdc8049afa6acd502; 0x8407818e9b28cc12; 0x64b5ae5424598428; 0x0a5d727cc92e7adb;
   0xf367e596d0a038a5; 0x6dec8a3396a80c3f; 0xa241e7efc1eb6ff9; 0xc84e849917a7c08e;
   0x61845f6924789851; 0x231faf24910a891a; 0x533066919d608799; 0xe2517f359998a58d;
   0xb1989170a183c661; 0x009ad175b8d588a4; 0xa7d5416d690557b8; 0x7a7c9eb7bc813248;
   0x5e696a9fda56d6bf; 0x0f57062401dc680b; 0x4f4c193d435ff721; 0x00f4407c0f37237e;
   0xec8b96fe402094cd; 0xd688101dfd24a148; 0xe052bfb7a6945939; 0xdd13e4edeeff00e7;
   0x139aa55c51d9ee5f; 0x046735513cdd14d3; 0xa41eb7e5a27588e3; 0x24b9c216f915da60;
   0x9fe22e39448d50ed; 0xd9c900e01968c33e; 0x2ec2e522a7c7d12c; 0x7059f9bc8c88a373;
   0x6a8143b1716ee33d; 0x4372e85c16ee4440; 0xa8f8b0033187a916; 0x16a64f5997b9cca6;
   0x5da6793bb7286a4b; 0x91f6395b301adbfd; 0xd4883c0c21dda190; 0x9fc52468b897f9c8;
   0x47efb6407f74d318; 0x7481899904a4ce23; 0x62ab526ff177a988; 0x53f92b648d5d815c;
   0x10746426ba9824f4; 0xafe455daec5c2b00; 0xf1202c0bb7c4583f; 0xa0bc2a61044ac12e;
   0xfad5f38f1e0aea12; 0x39d325086e66e200; 0xb3d3521e166e5df1; 0x6b370074be040ed7;
   0x8c5a245de2d72fe6; 0x45a375b466e5e342; 0xf5bbf52f1ab7cc05; 0x5a8fe5919d3cf136;
   0xaacd089bfae8faf9; 0xe1682bd33c8f8e23; 0x075aabbade34fd01; 0x867983f69d3a3ad1].
op D0_abcdefgh : int list =
  [0x4319017a2b706e69; 0xcd4b05938bae5e89; 0x0186bf199f30aa95; 0x6ef8b71d2f810585;
   0xd787d6764b20bda2; 0xa260144709736920; 0x00ec057f37d14b8e; 0x06add5b50e671c72].

lemma blk0_abcdefgh : blk p_abcdefgh W0_abcdefgh A0_abcdefgh E0_abcdefgh H512 D0_abcdefgh 0.
proof.
rewrite /blk -!iotaredE; split; first by rewrite /bchk /st; cbv.
split; first by rewrite /mchk; cbv.
split; first by cbv; rewrite /wchk /W0_abcdefgh /=; rewrite /wrow /is0 /is1 blE; cbv.
by cbv; rewrite /schk /K512 /W0_abcdefgh /A0_abcdefgh /E0_abcdefgh /=; rewrite /srow /iS0 /iS1 /iCh /iMaj blE; cbv.
qed.
op W1_abcdefgh : int list =
  [0x0000000000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000000;
   0x0000000000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000000;
   0x0000000000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000000;
   0x0000000000000000; 0x0000000000000000; 0x0000000000000000; 0x0000000000000380;
   0x0000000000000000; 0x0070000000001c0e; 0x0000000000000000; 0x0000000e0000e000;
   0x0000000000000000; 0x1c0000703806c380; 0x0000000000000380; 0x3800000000d8000e;
   0x00e000000000381c; 0xc0e1c70006c3606a; 0x0000002a0002a000; 0x6800e7000ee00e0f;
   0x700001c0e0170e00; 0x4066d69c6bdbf51f; 0x1800000003d8320b; 0x7d74c7b5f5a385f1;
   0x953bba0025925f78; 0x9b5dc149e23edb36; 0x486713557c25353a; 0x73e5aff06e6f0c9f;
   0xb34926bf4edaf225; 0x337107b0431ecc53; 0x567d6ebfa54c04b6; 0x2c7c79f31f768d97;
   0xd993cd9b5ecce9f0; 0xbc29b65bb9e1c2e5; 0x82645ba25883ebac; 0x2fbbb2232609a560;
   0xcfc3a5d77a908abd; 0x67dbbf82dda1d47d; 0x0030125a45f2deae; 0x8ff86532f8a0884c;
   0x25be09e04f77c807; 0xa9a297877e9a5bf5; 0x72f012130573a8eb; 0x45e7214e0b960671;
   0xc96835a18391f575; 0xc04609401c132c38; 0x5e8b415dd4bd4668; 0x5494209b9334a654;
   0x1bf43354c83585e6; 0x4d082878fdf87017; 0xaf6b1bcdef6f1a9d; 0xbc4d0891779f0e5b;
   0xf9062a06b01694a1; 0x75d1611cd6cab330; 0x7871e4e963b5541f; 0x3ad8a34ab16db423;
   0xfbdeeeab08f81511; 0x0ca6ec18db80f902; 0xe23506028b209a3c; 0x4a02a8c541e3b43b;
   0x9a04ddc51c724ef8; 0xa818515fdaee6c8b; 0xb3ad7ef457b526bc; 0xcc3cb3fed7a27e94;
   0x1560ffdf5eda1b0c; 0xa7895404fad1ee5c; 0x6684178dcdfa50ee; 0xb5f9175ad7d17946;
   0x2b3c9f74b337df08; 0x4f66c89fb03e2509; 0xa57adde89b59f0db; 0xfcc7adc3afcef8bf].
op A1_abcdefgh : int list =
  [0x6ef8b71d2f810585; 0x0186bf199f30aa95; 0xcd4b05938bae5e89; 0x4319017a2b706e69;
   0xb8fdb92bdfb187e8; 0x6eb90718369c5cd7; 0xc83451f2335d5144; 0x28ec1deb2a9ee6e3;
   0x806abd86c0479e5b; 0x234788f8a54aed38; 0x01264f18257b5e2c; 0x5b14f38104dde991;
   0xf522574a41b2aac6; 0x6ec258b855afae5a; 0x9364214ba48b416c; 0x082ba62147ecbbd5;
   0x5790f6ba82bba809; 0xa6b8aefd086d33ce; 0xbf2324a9a363abe7; 0x00e8e32076a61aff;
   0xf0376dff66fff4a7; 0x2fad194272cda857; 0x9ae56936e95325ac; 0xd94ccb853f53433b;
   0x837f8075d2945995; 0x786bde689f7aa62d; 0x276457f01812aa6f; 0x0de519f5d6c2c298;
   0x54314dff825e2b22; 0x5d3f98dd7b29c363; 0x5e9da426aa7d4a58; 0x3b62dd973298ea43;
   0xfd258ff809b2253d; 0xb462a20846af417d; 0xd5471e3dc7171224; 0x9ace856ba1290e6e;
   0x80a0d154506b37c4; 0xfb90a8a76dea1bfe; 0xf517b690d940a294; 0xb70883992932880d;
   0xb2a2be77b0fcf3bf; 0x8575839b0f08472b; 0x4405d2765de0adfc; 0xeec6fca5aa657661;
   0xbb3fcd7585b59e32; 0x0e109efc47927341; 0x55c0dba83bcdc6e0; 0xf5756f847bfaef67;
   0xf1438c9cf271c06e; 0xa7dcaffdbefb9d4a; 0x985ba373680b8e94; 0x807f45784852303f;
   0xd9c523173b1a1e05; 0xb6df019ca515cafb; 0x427a642921b2e645; 0x7aab58dbe1b9df7b;
   0x974ddd552aec16ce; 0x55e0b99d4404f6ca; 0x901f632579ee1eee; 0xf90db9f292a60463;
   0x9b906a7df1007357; 0x71a0a998fb48c0fc; 0xc25e798e50752535; 0x1ce4f2591812e6ae;
   0xc1700e250dc6ffed; 0xf8e6924412fd0c64; 0xd53e0a39eee47528; 0x3960545ab926c0d5;
   0xb2c164d71abb92fe; 0x4d979e985b067e75; 0x59d0238ce137abd7; 0xbf8d9453b9876b0a;
   0xc45dd4a2d2fea059; 0xe08471946c17b0b6; 0xb4838c1c28fee7bc; 0x851cf60a77f6e6d1;
   0xf53d23c50249af2d; 0xb81e85d427045550; 0xae70c7d11ea84a83; 0x5c54592e13c76135;
   0x03a0f79087078a93; 0x8df0baad4c6ed50c; 0xbfa9f194894db5b6; 0x4b7c99fbaf72a571].
op E1_abcdefgh : int list =
  [0x06add5b50e671c72; 0x00ec057f37d14b8e; 0xa260144709736920; 0xd787d6764b20bda2;
   0x1d5f4d5ad031b8e6; 0x4b9b4877d987b0fe; 0xd6b67350e0781e99; 0x25e3136be5999b8c;
   0x1b8f7670eab1cf89; 0x4fabe51c67d5d156; 0x1c3506096b99de50; 0x13f8bfdc4001c362;
   0x63a5f09617622ed2; 0x211e271d92770b36; 0xd64dcb6ec0fe5bac; 0x34fe78473b61266e;
   0xd491e309141dcaa3; 0x044943c2992cc0f0; 0x0cf5f4bde5977c54; 0x43bf4eb269a2650c;
   0x69fa5896969e85b8; 0xddb519d663b7b6ec; 0x04ceb04676619057; 0xdcdc0f45813fb5a2;
   0x272b5f79a91419d8; 0x566586e69ad3f487; 0xe78fb8b0dfbbc62f; 0x5ca3e5cd1a30b954;
   0xb81a51e0c96ccf77; 0x95d49494f5a0d14a; 0xd22cccad2e391cd4; 0xaceb5d06101e514e;
   0x26c991e85352da6f; 0x291eee54c034c326; 0x0aaf99c59e7fadbd; 0x658f0bea63804d05;
   0xbbe6e3b3bb7fefab; 0x65234d5b5049e665; 0xe4dd663f44d313bc; 0xdc5dd7c12b1cb6e3;
   0x50fca57291e19874; 0xbd7176bd099bb2f2; 0x7ca4916f2cd8db10; 0x7be0b7e70bdabe53;
   0x2201c7cbd34e31fe; 0xd43e5686506fa05d; 0x5b634502f1671535; 0xe2d307fd94f4818a;
   0xad8ac1ed966b2dc6; 0x9e46e9f915099c34; 0x7d4c0abc676b1a8b; 0x082ee70d3f352aac;
   0xe301dca32c44ca05; 0x754b3a461a665640; 0x08a30fefe981f2ec; 0x2749c52d0b3d1225;
   0xa9e6cbfb416a591f; 0x6c24ad697b41b1b9; 0x4ee99476db1bb7a9; 0x5401644992a1f8b8;
   0xf5e402ee21db8915; 0x96bece755cd203cb; 0x9d548440d8e110f2; 0xb27252537a83cf27;
   0x970088839126bda5; 0xd50cf4f73910e3ee; 0x1b6d7234ace15d7d; 0x9eabb5618b4fcd13;
   0xf1736fbbfb6ebe72; 0xd1fb300f35992350; 0x5f3c64b7546e2cec; 0x6c27893a31b0e07e;
   0x48253e21b26d8cf9; 0x714e2adf4e23ff24; 0x371f12f333f7e5b9; 0xa2a475deac0e8b42;
   0x1e99cae9d4cf0409; 0xf5794711faa60f63; 0xdc0d633411c289b2; 0x1620dd5479e94b9b;
   0x57e90fa678e4cc97; 0xc6e7246f7f0bdac6; 0x90bb8597bb41da1a; 0x78955227fde03a42].
op D1_abcdefgh : int list =
  [0x8e959b75dae313da; 0x8cf4f72814fc143f; 0x8f7779c6eb9f7fa1; 0x7299aeadb6889018;
   0x501d289e4900f7e4; 0x331b99dec4b5433a; 0xc7d329eeb6dd2654; 0x5e96e55b874be909].

lemma blk1_abcdefgh : blk p_abcdefgh W1_abcdefgh A1_abcdefgh E1_abcdefgh D0_abcdefgh D1_abcdefgh 1.
proof.
rewrite /blk -!iotaredE; split; first by rewrite /bchk /st; cbv.
split; first by rewrite /mchk; cbv.
split; first by cbv; rewrite /wchk /W1_abcdefgh /=; rewrite /wrow /is0 /is1 blE; cbv.
by cbv; rewrite /schk /K512 /W1_abcdefgh /A1_abcdefgh /E1_abcdefgh /=; rewrite /srow /iS0 /iS1 /iCh /iMaj blE; cbv.
qed.

lemma sha512_abcdefgh : SHA512 (map W8.of_int m_abcdefgh) =
  be_bytes 64 0x8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909.
proof.
have hp : pad (map W8.of_int m_abcdefgh) = map W8.of_int p_abcdefgh.
+ by rewrite /pad /m_abcdefgh /p_abcdefgh nseqE /= -iotaredE /be_bytes /mkseq -iotaredE.
have hb : all (fun b => 0 <= b < 256) p_abcdefgh by cbv.
have hs : size (map W8.of_int p_abcdefgh) %/ 128 = 2 by rewrite size_map; cbv.
rewrite /SHA512 /= hp hs /hblocks -/(hvi H512) (iteriS 1) // (iteriS 0) // iteri0 //=.
rewrite (blkP _ _ _ _ _ _ _ hb blk0_abcdefgh).
rewrite (blkP _ _ _ _ _ _ _ hb blk1_abcdefgh).
rewrite hv_bytes_ints 1,2:/D1_abcdefgh //.
by rewrite /D1_abcdefgh /be_bytes /mkseq -!iotaredE.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ Sha512Kat_Proof.ec ◇
║  kapsam ─ 38021 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a436c45dec1ab1bb9f5c2c30536c428d3e82090e622bb23283109702a4a17e2f7805452dfeff2ed53f5e37ae1438677a2b17b63369b9acb226dd3cde7be2ce0f
║
║  fd9d54639f25efd61d746ba21e061954cabcc8b89f734ba981d3512b34ffa114e90a0c25e2fc3bd010a05140b8461ccc0fe43a86e1671c1d54585de6167cf729
║  d5d1ea6b44a8ca1288d12de97d08dd75560343c46875222303fd97ef400faad0258167816ac0f0177eb74d30ed7b78ecb0724459f078e2dd7aff0e83ea53f58b
║  4a09fdab73f7a99d2fce8a4e91d646eb805712c403b5e57495df857bb6ac149f33929691da4a691a6dd18a0e39eec1e4ae4bc10a6e69dedd2e42c5a002719bf8
║  17a9957092c8460cf038f3ddc72cfbf08e85074b22c197d27f69b31f4e44604dee9678de6402652b2255a5ac28bafc3f5b8a565a22043457f0b95f01db24ab4a
║  ec332c473cf61fc73167859ef9839c0d8d176559a10101b852b2c59cac168938f714cffa1550b6723f0e68a3fc5ed236f1a83875506a5236747d6268825a720e
║  7542cf477086036925fb2e63b1ea5b88b0658114650e5ce405cab3b08e68a763dfafbe2737188e8ae0bb89de7f9033eeca6ef1c7c7df3a30cabee102eb827721
║  592deb8a1309053a27b1eec327dae0e9c0fda8500ec2f37f3c8e31f20a30b578ce33c9b0126810990f6a54f6095b5a3d2a0e1a28963cbc36dad0fff4739177e6
║  17f37718311d07fcc406d4a50c87d57423d6a71475ac75d75905f0a6db1122071be22396f9d705d457c45a2e03539b3dd7474d59e77bde8dd38f91c1764fa3f0
║  a5ce46e47b5262615a5da45e63be9afc5eb1c83e9bf231d1a03e823fda4c15d1ed029086a65bc17ec996b131d33d9a5995fcaa3cf878732a267c50e9f6be2fd1
║  ae5b889d1a1c2dcfb42f5d361ee7fcbb3b7da2052fac8f2131eb2e10138823070bd2706c1284153aa641143f06be44fad49195de8259ce0c0de13a46beaf5381
║  8d15e4e4497c3a60751bbbfb3b93dfed524c82bc8e2f2080809a41f3dbcb266b02df473051c7e732472c2ff6078c2fe90d37f4d7b01d6105cfb38759b0bd87bc
║  de305a91543b59d55e36e10f90201d008f36f221f3be7e3d51806d21e3473bbbb0cbf37da732721770dd5150ff4910642ca705d215543daad40bce9ca46eb6da
║  99e9b568deeebb39e34e6e081b6038ecdd798080b325afdf3b8f532411030ff90832eeaa8e9f43b057488819e75d88deffd9ec7175d4ca2e1b02d799893ab21a
║  f1771ef0289ebbb0677a73c5f9de78508d1ca9514044ba4ef3238d1e8eaa27c45d1b4b5bccd8d434ea124bf5e42437edc82d760b57deecf04ba43bcf9062c392
║  06f7ff388579c561d2d0c3681e4cd82a1c31d19f0c27165d7e28de797a58da44fed0f21e0fcf155dac885df38d1214904984c7489aa65e77b2a337715ea6312a
║  c5499227ecbdba19d9fa7e1e6ab1c6091edf5c851e828811228b953c9989f7233b83819dd1fa16e4fec204945088cfcfeb0b7785490f3f1345cb0df81b44eac6
║  17ecabbbb8a15dbf8160330b7d5ceb0070473aaa111145d786b31cbcd000ca5b6ec1f48a9223a272fa450197fad6c7d9a037bd948edf8b01dbff7cc093e5d279
║  4ba1003d4ede83c40e16e04e0bfd64b6e0d8be57ff186a1c90c8c1157350dcba239538571c8de4413b9cab98d2852804e9d61d4aff7cd28fa08ef5623ecd3727
║  8aa1f76a5f719da5c29229485615c584e4b2b4f753047c9ba4c260c3e2c06356f233231f993266ac15a21c2a0d3d29b119e700066aa0421a13bed13690acaf0b
║  619b6b2dc331cd5abd9e9bfbc390fa630026bcb886275b823a30d56f7f8437014f109d7f4f1c63ee6f7c1601f89a37fce7c4afab10459bb09d0c358b37a78d17
║  be37e619b200fa537f4f3488f3e1357db96efab97414b777986525cf6d617ee22125bd2455871fb92ebe9f3d0409722a79cf4777a3944b66668671a2b6c314f5
║  a76abee14e850c9e2f191f42ba1effd5b2c94ba21082ae42eee9eeea9fff01a08698d8843eb6e6ccbdd731fecb3bcf2b01f191bad070b4e469fe147819cc12e7
║  638cacc4cb9756d0eab8328f3368a868390bda3a74d3e4ad72acf2a01489ee127af17d7b2b6a13fcafd0520d9a5e639f855e1182393ec88e9f1286db1117dcb4
║  6e0f84742daa0eb1eb9beb14ec837791ef78bc39d587fd8842cdabf795a569ee29c629a128f3b17c196edff1fe923e36b7e2545c7748a63b6ac7515ab0917b58
║  d7358ce443e7d8bb354a0423358e87c0b5ffa41f6efbfab5e59ca417e0fb3e1a92e92bb97142dacb53255652a3041e84a638a0a6c137d62c759bdbe117e942b0
║  05da1d769288a4123fde0d37ceef7923884aee76e7bd464250214dc61715459fbcb98298ed8085d1ecbd553edf5ab6dc44caa21dc8920b7f045db79c2eb7ecc5
║  483c4f77c5beafd0f694c5144b3687b3d9f0156f6dac29e32b1f124e621a91f9c5f4476120a97d95c947ee8e40ab294dab863ff62ed7afd2693caf3de6c9156e
║  c0f31d66d8ee4b938403a66d905f2e96c91d3682b4b4dd5b3b4f14bca0df89f33f4a25c0285f970ce8121cd25e0473768af2dbfd7ff162b010d7fd562304ca86
║  bff10c4495d88c55523eebadab104adbe7f23e212cfc6f4a0ede2d5755fdb8171d91c5fd8db37d5fd7017bd8137e5f27750741cba7e5177dbe40cfc3c317bfd1
║  e7ca662654866d097d8a0171be50128bbac2eea4aed7a4d23fa5590ae758b9f2ccb1865ad27b4ce8e154ef723a20552e8fd79a37a057402845d79b85179a87fb
║  5edaafecc81332afbc57243981bf74a52e6574ef3d7785c97817cc6d108f96bd3f466af82455faf4459ec34cdb1946825603ef275a0642d957a9a56eb2b29c13
║  d6a275a9f50f6609ba670eafc2f319deade2dfecdc95b8597873a93b005d3f59ad9b02f48e562f36610d443d7e3241342e0f1cd1f0ccfa1f69d73cc9ee1e7265
║  c3f63e882e96be1234eb5005fad6b7a07c8a8a59d2e12870508cdcc209c8c234c3980692171446c4b65f88ff707ffa83ae40c4f72dbf0290b198d598b449be4f
║  b0333d4058a8f49978143009259cf39b7a279b1e4f58ef7e047e629e6f6234b0726f0c1ccd014f9f70bccd1eefa2ed13b9a952dff7b44d7765600a04ff2b65c6
║  59be9596786f1dc3cfa008cd330375deb6ac5d4a90a80c64b2d207bece8679e6d7a0b048159b5d61693be6327e358076fdbfaa661deafc82a5262ae8ce48720f
║  b1d95824d87cab71bdb900475e7779506159e5b39e56d6cac3a1a0f9208e1cbc83d3eff047f281ef4cb9efbebe83feb1d5eee930222ffacc3451acfb3e3c27c0
║  01c471f3e332638acddc7065b6fcb6ca1081098bd715732dabb4e90f42d965058688021d9cc55b418c63ee580ba34ba8162187482f2bb40cc5af876cb3161e41
║  3cd5a764cc37d791b6485c7553dacf324a07cdc72d61674ebdd20839f401603f299d06513bec661debfee509cdfb6c2bfeb018cda248189e549037ab91a68a21
║  864751eab2c8ab2d079b9b4fa900a0361ede46b4ff56d6a18cc51e781a6cbaccb1d456b9995b4d6ae389a8e5bfe3aa2c8d34d2f6913f6068da96f6a8a62131e9
║  6e17880033e302fd49245e9f480ae2e491e587393f11e500b6dfadc596b85c4fa2abaf64d5b2ec4fe89dfe66c42ac2f6377d6d6d930a8cf99610d85e5fbcd012
║  c7af9be3a02edc20465662e87aa57bbb38647dd0cf9aa73a765e66655e10594d66dc975b74a770efcd751c86b5e2b52b9705b558cc78b75d7b50b9358da14d66
║  757d1a63fbb99791cc6669c92d49a6a84836997c85e72cdcf4d1a2a459abb1f51c0d178757d7c15bd693199e43ddf26945f8738ab1b3ba1950e2b413d14a5bec
║  3673346292b1fc227859e7bc08dd5ff5d55fb9606be44d24ef63a02afbf936076932162450132cf8bac56cd24633d20720708a9e4e76ae1031a516867bf076b0
║  a49a5c48a282e5fc9f3af9e13db3838509325f145457e116a85fdad33ce37a3c52128b27cfeffa8f662dd02529bbcb62503afa36df79417025f58d14cfe5369b
║  f0b02a71bac6cab2764825d07e7d255398a7cee660ed4a942768007f28e746dd2d077957236d5a1d8ec4e9801f87c5bc3e7e13dfaaa2bb81b1d1f7174adedff5
║  3b53d266cb0b99a93dc219ba07ab8042f017bf5ede9cc56f5ad590b2600593aea0e26fe62791cf975bb8f55ef00e684645a732fabd9148f31df282b3d687ddc9
║  42c6afafbb0f3faf6c3d89ef7a9102b695bf9a832e2b5192d741537da5a15d1f9d9143cd36981e470c3a5b687eab50af5373b035bf181c7a4a97f2d44a29bd1f
║  529125f84976ccce7b9ce72d7446ac2c2dd0a0d906aac431d41767b46e8e4594dd94666dbd75fbdccd93d81c6ce5cc1e4bf048325c37cca27a79d82fe8c8f92e
║  1ff8332d15465a1c801649908e97e51dbbd93f6d258a80747c15f0c39429cf14005e809813159539e239adab84ce6103abb622d7455e0f960ac3d3776441afed
║  068b69f11affe5d5234a525e93a6a25f2d3cdaa65de68adb243c67f10e90adfb5cf34e2d173ed9dd20aba885c2918e8178e0a184547a25c40be7519fdcc98200
║  efda23ae2e8f512c76863b3f47a649b8fd4ad6e96c1f0e1267f2f4b8c5bf0a156c191526928b37aa0d0724184e75c81c2630ee72dea9dcdd4d872e5fd5e2b433
║  b9a1dc62ae11a3a12d48881f86791f4ac6edc50df63b4cc5f7e826a059b2a01238af052bfb744627d826c82abfc831e36a3ff22f2ceb745a255a56902255a4b4
║  c9cb8b790d6df57fcb87f41ffb7f47d0ec43304de732337aa47458e0e84f3ffc8e2f077ef3d7404201baa300798e90b36b796553501b31f5c1fcd269323a7f68
║  4cb3c29ab0817b065cde3c4a836cbd44fd8cb98c5fb0a736f1b92c4986ac8e13071c2ba2c95ccfa8348b77dfc93dc8a3f4ec180c47f03f9dd05d4ee94ce2a657
║  3409e011830f2b38b73bd7d6fbcd18e9d952f05706911725f7f530451f690d5899b6d2e8212e7db9c363390898fbbc280fa33c4bef84567e1811c8594b2e9e82
║  e397124b9d3cae3d4f28446bad2c1873a543407f0ee3ef02435bda94e6dc8b963365412c99835b7db2d88134d3f4611fbf5daa374c5a079a93273f30ed13aa79
║  3bdc9cb6f4d0458d8b63c402019d257fb54712610fc49f1e18512528d0cfc725ec6c99c173911c4d1faff49d59d936c20b44163da0a02728f632fb6ac74ebdfa
║  a8574bd7832ac096460eaabdfd29ef65cef8e31dc32884dee4686e5530246ab962ef8feadb99f7a12042dd26b3dc58c733e64a3cc827242f66cc6f17ae703314
║  e626a6b55515167e0a9e8320b1d8037f0ca522c5065a5a3bdcc290d3d43a2a7c8e9ff1729708f4c364f65341fc8647c463d4531d2f23d393339fd29aff4ec799
║  cf83a4f12abc95c561133c52b35fac4cd0b18eeaef2e2d02a97ca288580aa0af92471d38f9bcc88062654eab5044b3432bb4d706a62403e937641a3c4031940d
║  39bae374e118b6b36e2bf2a8bfe98a33bdcb5f8cf80a65611549b38dafe4d5e41490744989f47bf89e729349f73f9b393dbf9bb0920ba46cc233f25936f0f1b3
║  410b5ef0c8cd7cc2c859c4ea688510ff73a84e6d4298a1c4c5073c7e71fa0c76045c549fa8e1167cc7f6093ce46b28cea4050ed214b103c7f3685f6e1d88c0d9
║  0e96c350df34b94e3306639264375d3a14bf06884ff606d859640fb21b453c02e38a719bff2600c467568cdaa12fbcaa565b4c4dac73f9f6ab297f6b94da33bd
║  4fa5bdd1a472ed95226133af3ebd244aad030989d9063c32644418e26547f9b7a5a04b74dfdc22be55a9b3f49401d5b1b2d66a78d0cc137649ac2e5197e021c1
║  13d86a560bf208ac64b3e9dadccd2625bccfce865aa373998b79d5eefe2bd8fe45c3ddef1c244a6c44687683f53ac25fccf6987b04c0b985fa90a143b599c96a
║  9655fd0e40b8cc713002ed3157b686670060b5ad5b5cd8379c1e2c660523ec164b38e3052224f7c08b3053704b2263cad2479fcab3295f09bbaa6bc89965606a
║  4562e4ca1d2cf0c93814c3474d948b9a16e3f7b561c12faeb3f1c056e1b10d01dd0493916039f4a50d607884d3211016e673fade9fc55745882190cf8817f560
║  f0bc73d3405155119515d8bd597d4bee15ecfb2c33bdf8b2d0e3c6cfc1d6d2acc6d1cf400f2ce757844e7b0c8091f29d352bd2d4daf32cc9cb3a8e20924f4429
║  6d141095286870fb945db68bdfe9bfa98555221e54fa367bd05db7bdf407640dc8e5336b49e1203cb8536173b77cebb98ccd5a8eab5ee64472013a643f033d24
║  cd252ccd31676c6e21f07f9ff35f532a7f8587745853555f2917003574742e5e96d3817b57f63274075acd7f499415e663143a82cb1532efe93b18065da51139
║  3ad90349085a32c26000702fca62a5a3f9a2fdeed71249113cd60e7da2bcb5d8816ac6c7280bf25f94ec5de3f6392b757e2a8e9a7f4a9b9154798cbdc83b22cd
║  789bf6123e50757f829b282e3f4789c9d5de1642858898999bb1c0cbe60a91abadb6b8c10d182b4a71859fb2b9bbbed7dbf20005324c87d9383b3de600000000
║  0000000000000000000000030a121d2432383c
╚═══ 1 ═══╝
*)
