(*
UAGL ─ MldsaRej_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Rejection sampling on a buffer: rej_uniform and rej_eta of ML-DSA-87 and
   ML-DSA-65.

   acc g n        the values accepted in groups 0 .. n-1; g k is the list of
                  values accepted in group k
   gU f, gE h f   the groups of RejNTTPoly (three bytes) and RejBoundedPoly
                  (two half bytes) read from the bytes f
   reg            the first n = min(len, |L|) values of L are at a, the memory
                  outside a[0, len) is unchanged
   rej_*          the value returned is n and reg holds for the whole buffer  *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
require import UAGL_Sem UAGL_Lib.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL.

(* ------------------------------------------------------------------------- *)
(* Accepted values                                                            *)

op acc (g : int -> int list) (n : int) : int list = flatten (map g (iota_ 0 n)).

lemma acc0 g : acc g 0 = [].
proof. by rewrite /acc iota0 //= flatten_nil. qed.

lemma accS g n : 0 <= n => acc g (n + 1) = acc g n ++ g n.
proof. by move=> hn; rewrite /acc iotaSr // map_rcons flatten_rcons. qed.

lemma acc_ext g h n : (forall k, 0 <= k < n => g k = h k) => acc g n = acc h n.
proof. by move=> e; rewrite /acc; congr; apply eq_in_map => k /mema_iota /= hk; apply e. qed.

lemma acc_cat g n m : 0 <= n => 0 <= m => acc g (n + m) = acc g n ++ acc (fun k => g (n + k)) m.
proof.
move=> hn; elim: m => [| m hm ih]; first by rewrite acc0 cats0.
by rewrite addzA accS 1:/# ih accS //= catA.
qed.

lemma acc_mono g a b : 0 <= a <= b => size (acc g a) <= size (acc g b).
proof.
move=> h; have ->: b = a + (b - a) by ring.
by rewrite acc_cat 1,2:/# size_cat; smt(size_ge0).
qed.

lemma acc_nth g a b i : 0 <= a <= b => 0 <= i < size (acc g a) => nth 0 (acc g b) i = nth 0 (acc g a) i.
proof.
move=> h hi; have ->: b = a + (b - a) by ring.
by rewrite acc_cat 1,2:/# nth_cat ifT 1:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* The two groups                                                             *)

op cu (f : int -> W8.t) (k : int) : int =
  to_uint (f (3 * k)) + 256 * to_uint (f (3 * k + 1)) + 65536 * (to_uint (f (3 * k + 2)) %% 128).

op gU (f : int -> W8.t) (k : int) : int list = if cu f k < 8380417 then [cu f k] else [].

op h87 (t : int) : int list = if t < 15 then [2 - t %% 5] else [].
op h65 (t : int) : int list = if t < 9 then [4 - t] else [].

op gE (h : int -> int list) (f : int -> W8.t) (k : int) : int list =
  h (to_uint (f k) %% 16) ++ h (to_uint (f k) %/ 16).

lemma gEE h f k : gE h f k = h (to_uint (f k) %% 16) ++ h (to_uint (f k) %/ 16).
proof. by []. qed.

lemma cu_rg f k : 0 <= cu f k < 8388608.
proof.
rewrite /cu; have := W8.to_uint_cmp (f (3 * k)); have := W8.to_uint_cmp (f (3 * k + 1)).
by have := W8.to_uint_cmp (f (3 * k + 2)); smt(modulusE).
qed.

(* ------------------------------------------------------------------------- *)
(* The values in memory                                                       *)

op [opaque] reg (m0 m : global_mem_t) (a : int) (L : int list) (len n : int) =
     0 <= n /\ n = min len (size L)
  /\ (forall i, 0 <= i < n => loadW32 m (a + 4 * i) = W32.of_int (nth 0 L i))
  /\ frameN m0 m a (4 * len).

lemma reg0 m a len : 0 <= len => reg m m a [] len 0.
proof. by move=> h; rewrite /reg /= /frameN /#. qed.

lemma reg_n m0 m a L len n : reg m0 m a L len n => 0 <= n <= len /\ n = min len (size L).
proof. by rewrite /reg /#. qed.

lemma reg_fr m0 m a L len n : reg m0 m a L len n => frameN m0 m a (4 * len).
proof. by rewrite /reg. qed.

lemma reg_get m0 m a L len n i : reg m0 m a L len n => 0 <= i < n =>
  loadW32 m (a + 4 * i) = W32.of_int (nth 0 L i).
proof. by rewrite /reg => [#] _ _ h _ hi; apply h. qed.

lemma reg_push m0 m a L len n v : reg m0 m a L len n => n < len =>
  reg m0 (storeW32 m (a + 4 * n) (W32.of_int v)) a (L ++ [v]) len (n + 1).
proof.
rewrite /reg => [#] h0 hn hv hf hlt; have hs: size L = n by smt().
split; first by smt().
split; first by rewrite size_cat /= /#.
split; last by move=> x hx; rewrite get_storeW32E ifF 1:/# hf.
move=> i hi; rewrite nth_cat hs; case: (i = n) => [-> | hne].
+ by rewrite store_load32_eq.
by rewrite store_load32_neq 1:/# ifT 1:/# hv /#.
qed.

lemma reg_full m0 m a L L' len n : reg m0 m a L len n => n = len => reg m0 m a (L ++ L') len n.
proof.
rewrite /reg => [#] h0 hn hv hf he; split => //; split; first by rewrite size_cat; smt(size_ge0).
by split => // i hi; rewrite nth_cat ifT 1:/# hv.
qed.

lemma reg_more m0 m a g k K len n : reg m0 m a (acc g k) len n => n = len => 0 <= k <= K =>
  reg m0 m a (acc g K) len n.
proof.
move=> h e hk; have ->: K = k + (K - k) by ring.
by rewrite acc_cat 1,2:/#; apply reg_full.
qed.

(* the bytes of a buffer apart from a[0, len)                                 *)
lemma reg_buf m0 m a L len n b N i : reg m0 m a L len n => disjN a (4 * len) b N => 0 <= i < N =>
  bat m b i = bat m0 b i.
proof. by move=> /reg_fr hf hd hi; rewrite /bat /loadW8 hf //; move: hd; rewrite /disjN /#. qed.

(* ------------------------------------------------------------------------- *)
(* rej_uniform                                                                *)

lemma cu_word (x y z : W8.t) :
  u_and (u_or (u_or (u_zext8 x) (u_shl (u_zext8 y) (W64.of_int 8))) (u_shl (u_zext8 z) (W64.of_int 16)))
        (W64.of_int 8388607)
  = W64.of_int (to_uint x + 256 * to_uint y + 65536 * (to_uint z %% 128)).
proof.
have [-> hx] := zext8_of x; have [-> hy] := zext8_of y; have [-> hz] := zext8_of z.
rewrite !shl_of //=.
have /= e1 := or_of (to_uint x) (to_uint y) 8 _ _; 1,2: smt().
have /= e2 := or_of (to_uint x + to_uint y * 256) (to_uint z) 16 _ _; 1,2: smt().
have /= e3 := and_of (to_uint x + to_uint y * 256 + to_uint z * 65536) 23 _ _; 1,2: smt().
rewrite e1 e2 e3; by congr; smt().
qed.

lemma small_of (x : int) : 0 <= x < 18446744073709551616 => to_uint (W64.of_int x) = x.
proof. by move=> hx; rewrite to_uint_small. qed.

(* pos, pos + 1, pos + 2, pos + 3                                             *)
lemma step3 (b pos : W64.t) (n : int) : to_uint b + n <= 18446744073709551616 => n <= 65536 =>
  to_uint pos + 3 <= n =>
     u_addr8 b pos = to_uint b + to_uint pos
  /\ to_uint (u_add pos W64.one) = to_uint pos + 1
  /\ u_addr8 b (u_add pos W64.one) = to_uint b + (to_uint pos + 1)
  /\ to_uint (u_add (u_add pos W64.one) W64.one) = to_uint pos + 2
  /\ u_addr8 b (u_add (u_add pos W64.one) W64.one) = to_uint b + (to_uint pos + 2)
  /\ to_uint (u_add (u_add (u_add pos W64.one) W64.one) W64.one) = to_uint pos + 3.
proof.
move=> hb hn hp; have h0 := W64.to_uint_cmp pos.
have e1: to_uint (u_add pos W64.one) = to_uint pos + 1 by rewrite uaddc //; smt().
have e2: to_uint (u_add (u_add pos W64.one) W64.one) = to_uint pos + 2 by rewrite uaddc // e1 /#.
have e3: to_uint (u_add (u_add (u_add pos W64.one) W64.one) W64.one) = to_uint pos + 3 by rewrite uaddc // e2 /#.
by rewrite !addr8 ?e1 ?e2 ?e3 /#.
qed.

phoare rej_uniform_87 (_a _b : W64.t) (_len _n : int) (_m : global_mem_t) :
  [ UMldsa87Gen.f_rej_uniform :
      v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ Glob.mem = _m /\ UGhost.safe /\
      0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
      to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
      disjN (to_uint _a) (4 * _len) (to_uint _b) _n
      ==>
      reg _m Glob.mem (to_uint _a) (acc (gU (bat _m (to_uint _b))) (_n %/ 3)) _len (to_uint res) /\
      UGhost.safe ] = 1%r.
proof.
proc.
wp; while (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\
       to_uint v_pos <= _n /\ to_uint v_pos %% 3 = 0 /\
       reg _m Glob.mem (to_uint _a) (acc (gU (bat _m (to_uint _b))) (to_uint v_pos %/ 3)) _len (to_uint v_ctr) /\
       (b_done => v_ret = v_ctr /\ to_uint v_pos %/ 3 = _n %/ 3))
      (if b_done then 0 else _n - to_uint v_pos + 1); last first.
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd; split; first by rewrite acc0; apply reg0.
  move=> mem safe bd ctr pos ret; split; first by smt().
  move=> hc _ hp hp3 hr hdn; split => hbd; last by have [-> <-] := hdn hbd.
  apply (reg_more _ _ _ _ _ _ _ _ hr); last by smt(W64.to_uint_cmp).
  by have := reg_n _ _ _ _ _ _ hr; move: hc; rewrite hbd /= ltv ?small_of /#.
move=> z; if.
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hp3 hr hdn hdd hlt.
  have h0 := W64.to_uint_cmp v_pos{hr}; have hc := reg_n _ _ _ _ _ _ hr.
  have e: to_uint (u_add v_pos{hr} (W64.of_int 3)) = to_uint v_pos{hr} + 3 by rewrite uaddc //; smt().
  by rewrite gtv ?e ?small_of /#.
auto => />; move=> &hr hs h1 h2 h3 h4 ha hb hd hp hp3 hr hdn hdd hlt hgt.
have h0 := W64.to_uint_cmp v_pos{hr}; have hc := reg_n _ _ _ _ _ _ hr.
have hp4: to_uint v_pos{hr} + 3 <= _n.
+ have e: to_uint (u_add v_pos{hr} (W64.of_int 3)) = to_uint v_pos{hr} + 3 by rewrite uaddc //; smt().
  by move: hgt; rewrite gtv ?e ?small_of /#.
have [a0 [e1 [a1 [e2 [a2 e3]]]]] := step3 _b v_pos{hr} _n hb h4 hp4.
have [k hk]: exists k, to_uint v_pos{hr} = 3 * k by exists (to_uint v_pos{hr} %/ 3); smt().
move: hr hc; have ->: to_uint v_pos{hr} %/ 3 = k by smt().
pose f := bat _m (to_uint _b); move=> hr hc.
have hf: forall i, 0 <= i < 3 => loadW8 Glob.mem{hr} (to_uint _b + (to_uint v_pos{hr} + i)) = f (3 * k + i).
+ by move=> i hi; rewrite -/(bat _ _ _) (reg_buf _ _ _ _ _ _ _ _ _ hr hd) 1:/# hk.
have hlt': to_uint v_ctr{hr} < _len by move: hlt; rewrite ltv ?small_of /#.
have ec: to_uint (u_add v_ctr{hr} W64.one) = to_uint v_ctr{hr} + 1 by rewrite uaddc //; smt().
have ea: u_addr32 _a v_ctr{hr} = to_uint _a + 4 * to_uint v_ctr{hr} by rewrite addr32g //; smt().
have en: to_uint (W64.of_int _n) = _n by rewrite small_of /#.
have el: to_uint (W64.of_int _len) = _len by rewrite small_of /#.
have /= f0 := hf 0; rewrite a0 a1 a2 f0 // (hf 1) // (hf 2) // cu_word -/(cu f k) e1 e2 e3 ec ea en el.
have ->: (to_uint v_pos{hr} + 3) %/ 3 = k + 1 by smt().
have hcu := cu_rg f k; have hk0: 0 <= k by smt().
rewrite accS // ltc ?small_of 1..4:/#; split => hq.
+ split; last by smt().
  split; first by smt().
  do 2! (split; first by smt()).
  by rewrite trunc_of /gU hq /=; apply reg_push.
split; last by smt().
split; first by smt().
do 2! (split; first by smt()).
by rewrite /gU hq /= cats0.
qed.

phoare rej_uniform_65 (_a _b : W64.t) (_len _n : int) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_rej_uniform :
      v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ Glob.mem = _m /\ UGhost.safe /\
      0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
      to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
      disjN (to_uint _a) (4 * _len) (to_uint _b) _n
      ==>
      reg _m Glob.mem (to_uint _a) (acc (gU (bat _m (to_uint _b))) (_n %/ 3)) _len (to_uint res) /\
      UGhost.safe ] = 1%r.
proof.
proc.
wp; while (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\
       to_uint v_pos <= _n /\ to_uint v_pos %% 3 = 0 /\
       reg _m Glob.mem (to_uint _a) (acc (gU (bat _m (to_uint _b))) (to_uint v_pos %/ 3)) _len (to_uint v_ctr) /\
       (b_done => v_ret = v_ctr /\ to_uint v_pos %/ 3 = _n %/ 3))
      (if b_done then 0 else _n - to_uint v_pos + 1); last first.
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd; split; first by rewrite acc0; apply reg0.
  move=> mem safe bd ctr pos ret; split; first by smt().
  move=> hc _ hp hp3 hr hdn; split => hbd; last by have [-> <-] := hdn hbd.
  apply (reg_more _ _ _ _ _ _ _ _ hr); last by smt(W64.to_uint_cmp).
  by have := reg_n _ _ _ _ _ _ hr; move: hc; rewrite hbd /= ltv ?small_of /#.
move=> z; if.
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hp3 hr hdn hdd hlt.
  have h0 := W64.to_uint_cmp v_pos{hr}; have hc := reg_n _ _ _ _ _ _ hr.
  have e: to_uint (u_add v_pos{hr} (W64.of_int 3)) = to_uint v_pos{hr} + 3 by rewrite uaddc //; smt().
  by rewrite gtv ?e ?small_of /#.
auto => />; move=> &hr hs h1 h2 h3 h4 ha hb hd hp hp3 hr hdn hdd hlt hgt.
have h0 := W64.to_uint_cmp v_pos{hr}; have hc := reg_n _ _ _ _ _ _ hr.
have hp4: to_uint v_pos{hr} + 3 <= _n.
+ have e: to_uint (u_add v_pos{hr} (W64.of_int 3)) = to_uint v_pos{hr} + 3 by rewrite uaddc //; smt().
  by move: hgt; rewrite gtv ?e ?small_of /#.
have [a0 [e1 [a1 [e2 [a2 e3]]]]] := step3 _b v_pos{hr} _n hb h4 hp4.
have [k hk]: exists k, to_uint v_pos{hr} = 3 * k by exists (to_uint v_pos{hr} %/ 3); smt().
move: hr hc; have ->: to_uint v_pos{hr} %/ 3 = k by smt().
pose f := bat _m (to_uint _b); move=> hr hc.
have hf: forall i, 0 <= i < 3 => loadW8 Glob.mem{hr} (to_uint _b + (to_uint v_pos{hr} + i)) = f (3 * k + i).
+ by move=> i hi; rewrite -/(bat _ _ _) (reg_buf _ _ _ _ _ _ _ _ _ hr hd) 1:/# hk.
have hlt': to_uint v_ctr{hr} < _len by move: hlt; rewrite ltv ?small_of /#.
have ec: to_uint (u_add v_ctr{hr} W64.one) = to_uint v_ctr{hr} + 1 by rewrite uaddc //; smt().
have ea: u_addr32 _a v_ctr{hr} = to_uint _a + 4 * to_uint v_ctr{hr} by rewrite addr32g //; smt().
have en: to_uint (W64.of_int _n) = _n by rewrite small_of /#.
have el: to_uint (W64.of_int _len) = _len by rewrite small_of /#.
have /= f0 := hf 0; rewrite a0 a1 a2 f0 // (hf 1) // (hf 2) // cu_word -/(cu f k) e1 e2 e3 ec ea en el.
have ->: (to_uint v_pos{hr} + 3) %/ 3 = k + 1 by smt().
have hcu := cu_rg f k; have hk0: 0 <= k by smt().
rewrite accS // ltc ?small_of 1..4:/#; split => hq.
+ split; last by smt().
  split; first by smt().
  do 2! (split; first by smt()).
  by rewrite trunc_of /gU hq /=; apply reg_push.
split; last by smt().
split; first by smt().
do 2! (split; first by smt()).
by rewrite /gU hq /= cats0.
qed.

(* ------------------------------------------------------------------------- *)
(* rej_eta                                                                    *)

lemma val87 (t : int) : 0 <= t < 15 =>
  u_trunc32 (u_sub (W64.of_int 2)
    (u_sub (W64.of_int t) (u_mul (u_shr (u_mul (W64.of_int 205) (W64.of_int t)) (W64.of_int 10)) (W64.of_int 5))))
  = W32.of_int (2 - t %% 5).
proof.
move=> ht; have e: u_mul (W64.of_int 205) (W64.of_int t) = W64.of_int (205 * t) by rewrite /u_mul W64.of_intM.
rewrite e shr_of 1:/# //= /u_mul W64.of_intM /u_sub -!W64.of_intS trunc_of.
by congr; smt().
qed.

lemma val65 (t : int) : u_trunc32 (u_sub (W64.of_int 4) (W64.of_int t)) = W32.of_int (4 - t).
proof. by rewrite /u_sub -W64.of_intS trunc_of. qed.

(* the two half bytes                                                         *)
lemma halves (x : W8.t) :
     u_and (u_zext8 x) (W64.of_int 15) = W64.of_int (to_uint x %% 16)
  /\ u_shr (u_zext8 x) (W64.of_int 4) = W64.of_int (to_uint x %/ 16).
proof.
have [-> hx] := zext8_of x; have /= -> := and_of (to_uint x) 4 _ _; 1,2: smt().
by rewrite shr_of /#.
qed.

(* one store at index n                                                       *)
lemma reg_store (m0 m : global_mem_t) (a ctr : W64.t) (L : int list) (len : int) (w : W32.t) (v : int) :
  reg m0 m (to_uint a) L len (to_uint ctr) => to_uint ctr < len => len <= 256 =>
  to_uint a + 4 * len <= 18446744073709551616 => w = W32.of_int v =>
  reg m0 (storeW32 m (u_addr32 a ctr) w) (to_uint a) (L ++ [v]) len (to_uint (u_add ctr W64.one)).
proof.
move=> h hc hl ha ->; have h0 := W64.to_uint_cmp ctr.
rewrite addr32g 1:/# uaddc //; first by smt().
by apply reg_push.
qed.

hoare rej_eta_87_h (_a _b : W64.t) (_len _n : int) (_m : global_mem_t) :
  UMldsa87Gen.f_rej_eta :
    v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ Glob.mem = _m /\ UGhost.safe /\
    0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
    to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
    disjN (to_uint _a) (4 * _len) (to_uint _b) _n
    ==>
    reg _m Glob.mem (to_uint _a) (acc (gE h87 (bat _m (to_uint _b))) _n) _len (to_uint res) /\ UGhost.safe.
proof.
proc; wp.
while (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\ to_uint v_pos <= _n /\
       reg _m Glob.mem (to_uint _a) (acc (gE h87 (bat _m (to_uint _b))) (to_uint v_pos)) _len (to_uint v_ctr) /\
       (b_done => v_ret = v_ctr /\ to_uint v_pos = _n)); last first.
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd; split; first by rewrite acc0; apply reg0.
  move=> mem safe bd ctr pos ret hc _ hp hr hdn; split => hbd; last by have [-> <-] := hdn hbd.
  apply (reg_more _ _ _ _ _ _ _ _ hr); last by smt(W64.to_uint_cmp).
  by have := reg_n _ _ _ _ _ _ hr; move: hc; rewrite hbd /= ltv ?small_of /#.
if; first by auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hr hdn hbd hlt; rewrite gev ?small_of /#.
exists* v_pos; elim* => _p.
seq 5 : (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\ to_uint _p < _n /\ to_uint v_pos = to_uint _p + 1 /\
       reg _m Glob.mem (to_uint _a) (acc (gE h87 (bat _m (to_uint _b))) (to_uint _p)) _len (to_uint v_ctr) /\
       !b_done /\ to_uint v_ctr < _len /\
       v_t0 = W64.of_int (to_uint (bat _m (to_uint _b) (to_uint _p)) %% 16) /\
       v_t1 = W64.of_int (to_uint (bat _m (to_uint _b) (to_uint _p)) %/ 16)).
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hr hdn hbd hlt hge.
  have en: to_uint (W64.of_int _n) = _n by rewrite small_of /#.
  have hp': to_uint _p < _n by move: hge; rewrite gev ?en /#.
  have hc := reg_n _ _ _ _ _ _ hr.
  have hlt': to_uint v_ctr{hr} < _len by move: hlt; rewrite ltv ?small_of /#.
  rewrite en addr8 1:/# -/(bat Glob.mem{hr} _ _) (reg_buf _ _ _ _ _ _ _ _ _ hr hd); first by smt(W64.to_uint_cmp).
  have [-> ->] := halves (bat _m (to_uint _b) (to_uint _p)); rewrite uaddc //; smt(W64.to_uint_cmp).
seq 1 : (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\ to_uint _p < _n /\ to_uint v_pos = to_uint _p + 1 /\
       reg _m Glob.mem (to_uint _a) (acc (gE h87 (bat _m (to_uint _b))) (to_uint _p) ++
         h87 (to_uint (bat _m (to_uint _b) (to_uint _p)) %% 16)) _len (to_uint v_ctr) /\ !b_done /\
       v_t1 = W64.of_int (to_uint (bat _m (to_uint _b) (to_uint _p)) %/ 16)).
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hpp hr hbd hlt.
  have el: to_uint (W64.of_int _len) = _len by rewrite small_of /#.
  have /= hb0 := W8.to_uint_cmp (bat _m (to_uint _b) (to_uint _p)); have hc := reg_n _ _ _ _ _ _ hr.
  rewrite el; move: hb0 hr; pose t := to_uint (bat _m (to_uint _b) (to_uint _p)) %% 16.
  move=> hb0 hr.
  have ht: 0 <= t < 16 by smt().
  rewrite ltc ?small_of 1..4:/#; split => hq.
  + split; first by smt().
    rewrite /h87 hq /=; apply (reg_store _ _ _ _ _ _ _ _ hr) => //.
    by apply val87 => /#.
  by rewrite /h87 hq /= cats0.
auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hpp hr hbd.
have el: to_uint (W64.of_int _len) = _len by rewrite small_of /#.
have /= hb0 := W8.to_uint_cmp (bat _m (to_uint _b) (to_uint _p)); have hc := reg_n _ _ _ _ _ _ hr.
rewrite el hpp accS; first by smt(W64.to_uint_cmp).
rewrite (gEE h87 _ (to_uint _p)) !catA; move: hb0 hr; pose t := to_uint (bat _m (to_uint _b) (to_uint _p)) %/ 16.
move=> hb0 hr; have ht: 0 <= t < 16 by smt().
rewrite ltc ?small_of 1..4:/# ltv ?el 1,2:/#; split => hq.
+ rewrite /h87 hq /=; split => hq2.
  + split; first by smt().
    split; first by smt().
    apply (reg_store _ _ _ _ _ _ _ _ hr) => //.
    by apply val87 => /#.
  by split; [smt() | apply reg_full => // /#].
by split; [smt() | rewrite /h87 hq /= cats0].
qed.

phoare rej_eta_87_ll (_len _n : int) :
  [ UMldsa87Gen.f_rej_eta : v_len = W64.of_int _len /\ v_buflen = W64.of_int _n /\ 0 <= _len <= 256 /\ 0 <= _n <= 65536
      ==> true ] = 1%r.
proof.
proc; wp.
while (v_len = W64.of_int _len /\ v_buflen = W64.of_int _n /\ 0 <= _n <= 65536 /\ to_uint v_pos <= _n)
      (if b_done then 0 else _n - to_uint v_pos + 1); last by auto => /> /#.
move=> z; if; first by auto => /> /#.
wp; skip => /> &hr h3 h4 hp hbd hlt hge.
have hp': to_uint v_pos{hr} < _n by move: hge; rewrite gev ?small_of /#.
have e: to_uint (u_add v_pos{hr} W64.one) = to_uint v_pos{hr} + 1 by rewrite uaddc // /#.
by smt().
qed.

phoare rej_eta_87 (_a _b : W64.t) (_len _n : int) (_m : global_mem_t) :
  [ UMldsa87Gen.f_rej_eta :
      v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ Glob.mem = _m /\ UGhost.safe /\
      0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
      to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
      disjN (to_uint _a) (4 * _len) (to_uint _b) _n
      ==>
      reg _m Glob.mem (to_uint _a) (acc (gE h87 (bat _m (to_uint _b))) _n) _len (to_uint res) /\
      UGhost.safe ] = 1%r.
proof. by conseq (rej_eta_87_ll _len _n) (rej_eta_87_h _a _b _len _n _m). qed.

hoare rej_eta_65_h (_a _b : W64.t) (_len _n : int) (_m : global_mem_t) :
  UMldsa65Gen.f_mldsa65_rej_eta :
    v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ Glob.mem = _m /\ UGhost.safe /\
    0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
    to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
    disjN (to_uint _a) (4 * _len) (to_uint _b) _n
    ==>
    reg _m Glob.mem (to_uint _a) (acc (gE h65 (bat _m (to_uint _b))) _n) _len (to_uint res) /\ UGhost.safe.
proof.
proc; wp.
while (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\ to_uint v_pos <= _n /\
       reg _m Glob.mem (to_uint _a) (acc (gE h65 (bat _m (to_uint _b))) (to_uint v_pos)) _len (to_uint v_ctr) /\
       (b_done => v_ret = v_ctr /\ to_uint v_pos = _n)); last first.
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd; split; first by rewrite acc0; apply reg0.
  move=> mem safe bd ctr pos ret hc _ hp hr hdn; split => hbd; last by have [-> <-] := hdn hbd.
  apply (reg_more _ _ _ _ _ _ _ _ hr); last by smt(W64.to_uint_cmp).
  by have := reg_n _ _ _ _ _ _ hr; move: hc; rewrite hbd /= ltv ?small_of /#.
if; first by auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hr hdn hbd hlt; rewrite gev ?small_of /#.
exists* v_pos; elim* => _p.
seq 5 : (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\ to_uint _p < _n /\ to_uint v_pos = to_uint _p + 1 /\
       reg _m Glob.mem (to_uint _a) (acc (gE h65 (bat _m (to_uint _b))) (to_uint _p)) _len (to_uint v_ctr) /\
       !b_done /\ to_uint v_ctr < _len /\
       v_t0 = W64.of_int (to_uint (bat _m (to_uint _b) (to_uint _p)) %% 16) /\
       v_t1 = W64.of_int (to_uint (bat _m (to_uint _b) (to_uint _p)) %/ 16)).
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hr hdn hbd hlt hge.
  have en: to_uint (W64.of_int _n) = _n by rewrite small_of /#.
  have hp': to_uint _p < _n by move: hge; rewrite gev ?en /#.
  have hc := reg_n _ _ _ _ _ _ hr.
  have hlt': to_uint v_ctr{hr} < _len by move: hlt; rewrite ltv ?small_of /#.
  rewrite en addr8 1:/# -/(bat Glob.mem{hr} _ _) (reg_buf _ _ _ _ _ _ _ _ _ hr hd); first by smt(W64.to_uint_cmp).
  have [-> ->] := halves (bat _m (to_uint _b) (to_uint _p)); rewrite uaddc //; smt(W64.to_uint_cmp).
seq 1 : (v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ UGhost.safe /\
       0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
       to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
       disjN (to_uint _a) (4 * _len) (to_uint _b) _n /\ to_uint _p < _n /\ to_uint v_pos = to_uint _p + 1 /\
       reg _m Glob.mem (to_uint _a) (acc (gE h65 (bat _m (to_uint _b))) (to_uint _p) ++
         h65 (to_uint (bat _m (to_uint _b) (to_uint _p)) %% 16)) _len (to_uint v_ctr) /\ !b_done /\
       v_t1 = W64.of_int (to_uint (bat _m (to_uint _b) (to_uint _p)) %/ 16)).
+ auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hpp hr hbd hlt.
  have el: to_uint (W64.of_int _len) = _len by rewrite small_of /#.
  have /= hb0 := W8.to_uint_cmp (bat _m (to_uint _b) (to_uint _p)); have hc := reg_n _ _ _ _ _ _ hr.
  rewrite el; move: hb0 hr; pose t := to_uint (bat _m (to_uint _b) (to_uint _p)) %% 16.
  move=> hb0 hr.
  have ht: 0 <= t < 16 by smt().
  rewrite ltc ?small_of 1..4:/#; split => hq.
  + split; first by smt().
    rewrite /h65 hq /=; apply (reg_store _ _ _ _ _ _ _ _ hr) => //.
    by apply val65.
  by rewrite /h65 hq /= cats0.
auto => /> &hr hs h1 h2 h3 h4 ha hb hd hp hpp hr hbd.
have el: to_uint (W64.of_int _len) = _len by rewrite small_of /#.
have /= hb0 := W8.to_uint_cmp (bat _m (to_uint _b) (to_uint _p)); have hc := reg_n _ _ _ _ _ _ hr.
rewrite el hpp accS; first by smt(W64.to_uint_cmp).
rewrite (gEE h65 _ (to_uint _p)) !catA; move: hb0 hr; pose t := to_uint (bat _m (to_uint _b) (to_uint _p)) %/ 16.
move=> hb0 hr; have ht: 0 <= t < 16 by smt().
rewrite ltc ?small_of 1..4:/# ltv ?el 1,2:/#; split => hq.
+ rewrite /h65 hq /=; split => hq2.
  + split; first by smt().
    split; first by smt().
    apply (reg_store _ _ _ _ _ _ _ _ hr) => //.
    by apply val65.
  by split; [smt() | apply reg_full => // /#].
by split; [smt() | rewrite /h65 hq /= cats0].
qed.

phoare rej_eta_65_ll (_len _n : int) :
  [ UMldsa65Gen.f_mldsa65_rej_eta : v_len = W64.of_int _len /\ v_buflen = W64.of_int _n /\ 0 <= _len <= 256 /\ 0 <= _n <= 65536
      ==> true ] = 1%r.
proof.
proc; wp.
while (v_len = W64.of_int _len /\ v_buflen = W64.of_int _n /\ 0 <= _n <= 65536 /\ to_uint v_pos <= _n)
      (if b_done then 0 else _n - to_uint v_pos + 1); last by auto => /> /#.
move=> z; if; first by auto => /> /#.
wp; skip => /> &hr h3 h4 hp hbd hlt hge.
have hp': to_uint v_pos{hr} < _n by move: hge; rewrite gev ?small_of /#.
have e: to_uint (u_add v_pos{hr} W64.one) = to_uint v_pos{hr} + 1 by rewrite uaddc // /#.
by smt().
qed.

phoare rej_eta_65 (_a _b : W64.t) (_len _n : int) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_rej_eta :
      v_a = _a /\ v_len = W64.of_int _len /\ v_buf = _b /\ v_buflen = W64.of_int _n /\ Glob.mem = _m /\ UGhost.safe /\
      0 <= _len <= 256 /\ 0 <= _n <= 65536 /\
      to_uint _a + 4 * _len <= 18446744073709551616 /\ to_uint _b + _n <= 18446744073709551616 /\
      disjN (to_uint _a) (4 * _len) (to_uint _b) _n
      ==>
      reg _m Glob.mem (to_uint _a) (acc (gE h65 (bat _m (to_uint _b))) _n) _len (to_uint res) /\
      UGhost.safe ] = 1%r.
proof. by conseq (rej_eta_65_ll _len _n) (rej_eta_65_h _a _b _len _n _m). qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaRej_UAGL_Proof.ec ◇
║  kapsam ─ 27856 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3a48a4edfa9fe08d87114b4de59d5377d1f90e0a8186c80e1ef3a1c4e3704a367c2fd254e1625577e6d647a1347640ff7bc7262afddfd7b2dc8b947e6dfdc30c
║
║  0827ac7ce26b6e4cfe6575df26e589075511b1f5a3aa4b607b45da268c0f592b24ead61dbedc2ea748d566dc37bf58d86d4efb056e3b85abf5f2605d73f64b58
║  c3886086d8471cb100c5259c1f82847f01726d4403356b5edea35f054a69112fb0986e84b31320c4d276b5f15448b008e775b8eb85563d210792c1695112b302
║  2a028b44e5f39009e291771decae15a01e00b31e6e4e039a7bcd9cef6f65d7224f112325044200b01abaf39a368b60e867dfb4d874fba5b760496b87e94d91b3
║  3c8b17f040898f3dc039f66c54439e975e1a1fea337faef8823cb6d4bb0b6618af3e8414d98569a197047c6ae0df27ceaf803f65d0d7fd5a8c2fa2c6699b96f1
║  254183c9f75a4f66cd6c9175a3a54213fcad2d4c682cb61e92abd0fd56bbbbd5dabd502c932ecf55659126668f044fb3eb4b2b48864ce05282a7adbfde9c6643
║  0c0f67bdcff5872ded708f8cd3e65591fcdee61d5210b07623ceb0e04fa897def11780b28e758708de6b1c7fc1315bd955194ffb2ebd7b6ae1077788458d030d
║  27d17351aba6b382f4aa7324fbf24da3f55d66642cf238647b70b29c3e5cddccac564b9d998b35fe4ab2e1fa0e4f02f369607821b346f5d38374f12063a2c6fb
║  f45f6ef572842c84c74f8a23743ec4863043d64895091bd19ac64d2f45fa7a829c170632e0b28df670a47c94c70dcb2ba7c47cf01b58ae27bb570060ef5973ff
║  c9074b2b0336c73c071aa5c2ac40c0e943263c6d7d78603be0586b8db0a25e45aa06267a56d9b10fa7410e3a766694b4ab9d303821ba00a0e22f529496fe7b80
║  7930944c849d7bc5ac7f00611201679ed1018b968584aca789ebca4ea6af37f86932ab1ec9f49ac88c33604425ff43eb70a0a5498537596d88f229e5138363b9
║  f8f23f4e22b9321da89135dcc4f530f8e7066f98ccf45391b293a77c9ec356706e6a36832f1192b35977e8c2c71b50339ade524e58c8a8169502d54035db00eb
║  f053362d4cb256025675fea54eb0bfe45c7e7b4ae3027dcbe4cbfe4d89fa71940074b40734aac2e1aa2173e8ced831a72e8302fd6ae8acd377cd0b5fd71f307a
║  4b078d6c0653c08cc2cc4c01567685af2ec5617ee8dd7bff4b0bd8327369ac6533432713587395b46981b67f4849d3420e2345b76d8ffb8ecd89c560efc3d298
║  f977a89d00f5cf91996894f4dba68e9360b98e028d907e075460188b581c30de32864236b249bd094d1daf49b8c6d1f6e53f19ec8278a228c90cfd2f8335975a
║  4559530f578bd1d9d9a319fcea4875ac0870c841d5fb7d08eb7f6359075fff199c8485b74dc3708a1de1d4ea9de75bf960f80c65094bb940f6ee631fc95fc3f3
║  94ebc0e9c95e23e91bf735238ef58e57b78d8f55ef3c68ed5d70147a56078112aba674e3d3a456c9b2ff4c735c3654c5d259c523b82e610e49f09ad750c20928
║  1e2ca8046556bf48235e3d6a7148d9742e66b2ed373bd3b175201f472eeb9df23f4c0285cbfa37d734dab41c1b1b9e0ce901fccc5b3762461c4bcbeb7ff2b840
║  06cb30d1950f92e5879f4b91c3ecd06cf3e6922dc4bb5845d14ab2391cd8081f33f5121bdd55c4f7a0d909adeb0fe9e6e1dd8056a6b729a38f5bc83574280021
║  84f6655291ca4bd8a10487ec3555add5fa84aecf929c31e3b0ab0f1f7c9682a74e6c5dc9644cc0691337529af39479b794145a93b33e35f752b20fb03fc64046
║  5d3ed962dff049a6184f8817ce3777df78475d3ddd8230fbf269c0afd91f3bbdc6d4ea94ff2f50834e46e8f9d7e2b606f1efb764cfd09aa6912983b98442a686
║  164291b5b27c48f3e83b91682fdea92d64bcebb46c664e5725dd0cffbe1435c9224b02835f6fa89c99be58dfd8dc08027e63c8d8a13a8382529f0f0c0516a85c
║  a9138767f9515e70ca1b1a4aa3fa36eca041b9648fac72f1a1ec6d04397fd80f0ae17377fa65bb2de000f184447085e9c355831dffe7863fec63590c636b00d6
║  b0d3a5b4ec2e62883958886c2fedf859b79684646288ae1a216d9d4a23918e1558c6d94c1bc97d0a35e77d3187d7c66fc9388321af2fd6faf97610375c1d6481
║  7df2695d80bcddc0652e5c4fbca45e157833e463bbca1699f2e2b7f4d1ac4aaf89f0951a5011b49288176f8f0a0ea53c7c511d25e1726cef0e7b06d0612cbe8b
║  abcbe7d93eb8e0f820431010337404c3e221a099e9a6c693fcb2a2efe75ae09b28148f23083b3ea3d2368bc1e9ca8f7c689a876af955082e58abb3820b79578c
║  070893a0476cb9e5d5095da361b4e0258f0fba9a70cf9ea4e92e6304cb6262775eec05cc563930075b8500710d881f0915891b41b280c54a2502b55972779dfd
║  02ad7fe425a36b0a72d1f0018719d3447743780a328277e058ef7b6f633afcd8c6332bb5e03ba25b5a63c8e736e3e1356ff7a54e822f56cadb87edca97571123
║  94f30d47e34b9a515c001292723f65234fdb37d52da7662af387797185f6d76c6e752618e88e15e20c5d37b6badeccfb440e48417fe36a2057aa1540b9cbe145
║  41a4c7e423523ef5a63616e662eea99d6e338741cd3faf0fa33ffd90ab81b5b932aae23b71ad4570bc55b3c8f1bdf765ec8049ee6ec27285f1607e4d4ca0e2fb
║  0aa4366cbc6723a64ce019ac2037b0a58294e61bdb0e5065ac973b7632010a12003ba31e0cc419492dcb0e2d3f69587d19b4e4ce868a870a64000114546cccce
║  c7c6b356ccdc772cb2ee87cd2caaf0e8b17c218fd365fd81d484cffecca2952237adab35937643934b72bae1389fe78bc2553a98bb15b0c0c7e001ab646c5bc2
║  15f895a8a0612e1c607acd74f9030606cec3bad505c6ccaa8ce33a5b02b6407fc87c28e255c9524621c54c41014e6e74dcddeeafdc5378eacfe5f62556d942c2
║  d22ba1dd542ad81f8649ab07e14e94d3c178c3dbd829ef3131fdb79153b3f1779955126ccbe786cd88bffccca3e2dfe18182949470c5fe766851511fa7ddbeea
║  f15ef79f8faed970096f1b0fd87519846dc1d4e02c1f5035215d6a71895481caf8ca7e3a36381c6f4a0a570a1b636df0860a3c09b294e884e1e57191a687db15
║  4a4e1d012f5c6ae2f55cc802e99d9fc1ffc66692d5848907ae2a85a6057d37d01a69aa75a05086ef3646997c980790bf3d762ddd68b49c3e34f463e911270a5b
║  8e99055bd6e35fea2be0f2cc4c252683aa39b07885e5e299847322e633a73d6ec702274c3edc253feb83172251f5963f926bc3222c3910e04a1a766f60b60a42
║  2c7346c77ec67b22da8a104ed70b5947202a5ca2d65803ad516252b6df75ac3e89371b1b86f91de0a34f7f663e3ed2a01d00929ad2750b847f9d20be42750dc7
║  3a6fbe9ed4e0f1c71170322181845110d6e4b644fe955ad339e22e14420642f9123bd5cb95edc91dfafb855ccf0a05507c146528c1269987d6e596ce12572d26
║  46454ba25c485daa00d7e5632f918b71bfc4ed393ba49f25df03bc7b0aba354229bccced247c532cdf5ebb8710a02e93654bf4ff312577fcb4e306133f315ba4
║  f426c47504c8e4c9676661c46288241e0732d9d4e45c756bece5f92486a20cbecee251c5f52d15a19fed51ef1d199b9c926cb7b488e59ce5de7664bd07f6e3dc
║  bd2cdb291c62205136f5f4f9862666dc3e246aea7a728913fdc9d92851569b6c3557e61dce3def1bb8321e5149a067169782b0c6965fea94ede6ee9af2eee7e7
║  3c141e6a153ed58bf26b88db50fd2413fc591802c245301eb574d637b6fc3769c80be430924ab568bb07b9bc446449a80c501659616c02e8ee108a7035bbed29
║  4974329df76d3a8f50341aaccd2486908096bf231c09e1940c5bc592b1ed73cbe1b9c445112a21b4eaad1e33b27603b6554754923d67015756a17720cf999055
║  7c78335be767b50fc678aefc3de1623aceb3d86884f8771c1d9dee8d799edc3db77819b35efc7f59394fcdb3100af36ac46d834c9be1d6a5b76e37cb5a61c642
║  cf445e082422d75f3819d54f3cd69986dd40d6301e1da69f7559a59aac7a6183cd4c96155bb5398838e919631cf50612ed40e8b508490166300c536c4bda0ef7
║  666f77f087c619fc72cbe112631dd39d43924723f3fbffce34cad5d16ac68a436b3ed8927f60a756e912b50922626737a332475272ffd33ba21dd47e9dd1e32f
║  2713d23405077abff742da0cd2d1b3ccd28eb077fd4bc6e9cef4020939a9b0e8e0bd32f6dc169c17afa17f38ccfb14c9f52a47742ab3bc19f4605e79dbaa759d
║  5df3d2cc3a2c6b506b8da04eb871b514be4625d1634fb5a5fcd6263c646d81f26b6bf01c7d5e5dc6d88b2400b6f8f29bde904a4cdb808ce7224687a2b24f3032
║  f62884e45437aa9bfec1f9b006c52ecb6df2e06d2019b59cf921f003dd7625ba36106e1c46079301b54faeefd546df5440fa5b526d82ab498daf23beafddf1bf
║  82033f3540ebe7a89c80647c372b6714c31d3fed76c4c5ed5da3e25e9b5cb80f545df804795f758faae4a2557337a74c789387c21e649f19db9690aea3cd6b0d
║  b56610774f97b5510074d4bf0620d00c0e5ce9d0b9e8048ee94d810fb984dc99d50fe1044d0b98c2dd79dbadb555e4dc5f0d72572a3f566c6678a32b1afab785
║  8e534631bee0b9b4622d5eb80adfbc57634e8622b1e158559555fb0149608dc620811820248b49ce6aea7108fb525dd3344888f98ff0a68862cf0f1bc798c9c5
║  bc39384cb0d4cf2ea0587d8faa6b95ee4266cd5dd979c87c6a22ea17703441d217370ca29a5ee14591e32d696d568fc37b791a9df9944acb2b546bc24942ed01
║  4ef59579e9210d7a73d260bbd9622190238de65d59c1ec3b854e3b2be60268fb18e16ab70d0e30b37e753335021bc376a87128ecebc36595ff73180facad007f
║  985e5ed904e6ebbb9e8445c1f14fcad49041c5169a16c66dd853865a82650c9f63a1edf108e97860a40287ff50abfee91bcc59780caa90d6d561450c77896468
║  d4dbd2a201bc750a6985c37272b8c314b2a2c16b3dcff4c46a8b766ee3ec45ed18f77fd32fea2d56215b43f4ad744dc19d7feeffc45dcab5d32e51ed83c1a390
║  c0524d78a8c904f7e78737221b5a0654637283c45573e12d1a89ddd0c1cb5fc6b31597478f8472d649ac6d7731015868f0cc16065e2481ccf1fccb2ae598dfe1
║  bc73dacde59a88cc1279b65135df7f6c57c6db4cdeeae0d932177ce4b6b2903e2cec3142fdbfd4c1967be92988aa6e491e6726e901ed8975d596c3792def1240
║  75feb1c5d778e4633bca116445fb4a1ae9f19dfca9c811eb8763cc01d2a4640e991ac72fcf90bc9477d2b57801532a9c3dc8fadf85da6d04250fe00495644bdf
║  1fb1bec03107dbe7771b5de62f8ab12ad65989ec8fe102dafe1ab95c5486f9d10c7fca02e23dd78dc9038a25d5b5b4936436b544077de5d12d6b0c0e27f07709
║  030c446a41cfa4a3e80ada0df303c76174e2b73105a44681fb621b7175b38ad4ea2c5c2f4ca4ec6df2b2f4bf46236cef66355760282b67c11b9675bf191b1e77
║  119cd0d8da98803824ea6245d19b107f649bd88b536e0cec1f68bae77ab457b238629be08867ae1de9dac720d646868101b9f1017de712c3a03cf3f5bb4ac0ea
║  ad432472688c4f47dfafbcf021eec3838386032215c811319d00be478ea4a24d86ce4ce1078379c95ef498a9eda0bede590187bfdb38dcb038d368d4a8480905
║  2bf14c26754d4ea51c392279136da6af03cbee36cd8e608225ce55dec3b2fe090bce3b62a96f352d2b5f32568929a870b28893a08a2ea471e3addfab24bddc9b
║  cd81d0326126e85b599933ef57b1648d35fe1bfafefa96a6bb739f77473fd1ababd3505e21468cb5bc8e0bd3fe0924c1cacc1c8f7939f2af70c6bebb5b7beebc
║  ac49b8b20f01298b33b43b07590f46669c23a6ed8a25248c702c4e647f60f5d437808c003cd48f8bd90bc83744c301db0b14d6454c318cd799695b7fdd81ad1e
║  cee064c04935bbc87df71c8d5bd72fa6a1aeb29e0c3c4fcc63c67449e13bb8f71d26cda6c910ad1a70f5642b85a242185945867b9e93e757f48fbfdf986a07f7
║  254e5fa7cea843acf952dce0ed955308ec5a19f73843bc772b67fb937dbe7653bfb003eb1a12251aa3b2d3bf3c0664207341f67fb686e1e0cbcb0dfa89e7ff3d
║  b9e824dc4c44b86950fe0389707fe22c1e0e185f01d4f56be5d108d55d80475391faed1f7aad339055df1e55f0ab1b56e8be57768dafec1b68465b99eee2ef6c
║  b9f6648cb8b4e33b08080ed0dde92311a1000d84c663d10906b83e2a851a904fa545e28593c15a181c7f598650b265e7af0336dc8d8ca55262313f49cc39ccd3
║  501c87ad2affe50769551ca3ffbcba4e6857600c30c574d7b4a9a2a49c574b8823181fcd8fb6da92f070e2dd41ace1b858baab05d3377f339a28172aba07f182
║  06323e677374909da9c5d2545b8a8cbccae1e716171a22385e6ac8d7dd13848b99a4accce232365c63b0c8dbeef44979989ebac60c4976fb32597bccdef20000
║  00000000000000000000000b131d252e34383e
╚═══ 1 ═══╝
*)
