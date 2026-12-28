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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  2916b8d990e28b2ea6f5869808d8bf9ede744dc4cd82891494e6de98a77e3bf04540b928264cb948bc2c1d498bb9416d50919982f43c72e6fbaadd22f3b29e0b
║
║  2f13b175cb5c5ffc09f8c15e5e8ebcec98221e21d002f7f8bf7c38f0a1651c598b94793dcc8a4b8e69de2613ac7af4c1e1993e838e227bda8f73d6ab2afb298e
║  a85d52d614cb8559ec49ca60f363c038de970ad30a944aa350614b4005c4a5345a2c7d6c188bdfa7a4cb2b832990a4b92fa55bf205df8f19fa385d18ad66964a
║  0fd86451af481178a735580526fbad3dc146ab279c31f0e9f972fe324aee45f1926fb0e44b0ac74e0fc2bba1da6e9029f3b331336e1a2143c42109e5d0ac9d2f
║  75127a717ee7428bb73d17ff94f57e02983ddee0a23fd307bc7b8ec134ed1df9db412a0f631ffb0c67bd996da74be1e2e874d442a5da723952fa86d8958c4c3d
║  f4a4985143a9421f242faa526868e33b15b218c029be4823754d924a99da0b6a7105cdb37864b3ad7ae94143f00a4855da476982dcb4fc82b244066089c0f6be
║  a36bfc7d35cc35a1025e002aa8f4e4bf8e0ac1f48f353342c9910b173b8644b03a76fdc5bf505c1d73df9803e40d0d64a92f2641e99a167e6c1defe5165a1969
║  b1f48e218dcd49fa8fab57d65fbffeb60d6841635425c5baa97ba80b172a910c5727a8c62aa42035f4547c5ec89ef50dc5b844cad73f839542c2c2d0bc34b922
║  358ec6d8ac8899c73e5b56a979e1a40254b7c64b146c006d42ea088790dce3e1b4621254a7b3cce927cabaedf02128b3f8022b41513112d5d8e1e0149c5fd75b
║  98896aaf5a9013092250b8e3f4000564c30abf07fc5190f69c2f34b9fe3a1e06563abdcf32cfcc7680cca4f87446c91d91843d527e4d5506489dd2eaaff42a95
║  3456286ab1c95f74743f2bfc135b8af087bd4fab860c9bc33b7d2fc17c11fba8bcdd79e26cfe608f1400d0a1db5c56a6f14a453f1fccf78bcc0ce791a282cd2a
║  c3c99d435edc0b094281c37b69013f103a3d2bb41345c8a5cbf245e2d42841995d21797a58d436ad18c33416e63bc7f36d5dd84b6f86169e0b8f57e3b84266c0
║  295164606b92fdc710bca7a356165bcec65f8c8089ab47a0654284e70509682b3f68ab87e8f8f09143ab52f7210c187feac7fdacff5dd096ed7c515c98d7f649
║  ea5eea58cb9acf19ed466a95f1b1f9963f6598c72a340633bfc9fac62e56a9e25f338b02dd961a9a0a675e355c8072c89d2ec6d5d11f70200d5f9595a081c3d7
║  5cc794b4d3bef215267f1dc0e7483443888334c252a1dea9c438b2437060bb05abbbacb1ca2b03726d27b6faa615cba30878ebff011aa5c9d90391a232ed2e9b
║  837b8cdfa332b823fdc6630aaa704ea31f8485d5663592926d07fb79a06186b0f189377d9d741da667270b52f3d7a2907b6418e35aa2fcb2a60ccd1f43f4c228
║  0225c756fffdb4ecd604e77d40c91d6ee15faaced37ff1ca2b2aecf13fdb9579e3b202aab63807d0a809903ed3f6c26c6b7db4229bd60776ab53297ec5b690dd
║  fa66c198868c4cfb6420eea961ca0733d9485dca9d4f2c7cfdaa7b29e6f50f9377557c08b2c71ebe29815e840102595c6c2c6c0c65d995d0340c17aa9794fbfa
║  b0d5580b911a23ce71c366c5269310c7404df5aba405bea3d4677786e26a1654531c1d47e83ac218fc269180f09c0837298489101f502b719607a7a595783987
║  84c9eb2248ac8f17d1a88b873a9b7eb4b2fbad1905a2cb0d307b52deac1ce7bece95f995366dcb044abfb85510a3555cc881b8e80d64a0a8914bea3a2cd4cadd
║  e7f0bf45bf159bfa9806d774f610dcb14c38a2afe16026abda245a86405e239189c16b3e8629bc5ffa0d1ae3515e1bb6829d18a023ab4b3e57c88a473f3e8d32
║  a35115afef3d39255a1a01bf6ef2032685ca932e3de6a5bebc647ea33caa911d2bbe53583a1baa352793ec7707ed4bdd00fd6810620aa851eacdd06745a517be
║  51b432dd5b20eb2de5d13141332060a1a449bbba09e97bca39ecf351b1a40cc046c8ce47846457eea74e940c9c58f300944b19fd67d1addc8e220c5e49976061
║  b86686b83aac53ecea41a03ff4a1f0c0a03da46384f6fbd8a5c9500c6675f4dec7882650a2f576878a5697348fbd17c2350eb4c646f3f6424410e506beb431b1
║  a98eaf0551b48331240c7ea8e4b8de0a8d9791fa7c4f2d7c0048fc3d6b6c0262eada4086266f6fec9223fb3ef127d40d7b6c473c6441c750cc84f34914471468
║  fb0292fb0a39ae4c78cfaccd1705bb43530581d964c5f4f7aae72193bdcb4ac77f15449a1eb8b50e6fc2b6a62162bb184d065da748f66e9d4706b7ce5ea4d1a3
║  336b8f98d03db1adc4e2731d79115cc055bd5838d987452bf29408cde0688a1316d88b00fe6eedb8830fe70242028455aac13e9204b01db5f83f490ab541cae6
║  1aa397b855ba06c669db8a7009367e34cda8c290734042a5c1f63f5359e711e0a85f21440a7512a3bbee0f380e5d8f2c5d6f3c9834149c173d3f0f33c0993eb8
║  1f5f1841454db19b97f608b2a0f38958c85861d7d54ea4879a15c6192de040e0a0cf10d12321e50b3e11a12f31239ffed200b81f70b23abb0c1eedfde280b00a
║  54a2fb43ecb81db8714c29a6195118f9406fe347bc5c15edd344ddacf219761d63b801f92cc5c76ad6fac16aa5b61f9dc970c2027171b56d00ea354429eefa08
║  60e3745eec43c8c8d377d4d1ea5ea1c440330d02b95e3e61521cb51a4836a7672ae8153e8d4b47a3ea00a162e277dd2bf33214879be84c2d4fe5d51c83354fa3
║  adbfb10e02e59a4b739e9afc4c1324422f1883ab5df03556d426f50c683bfdba413f02f6927bec687b0165c8c6adbf17dea5371fb23e69a0cac162363decf620
║  c6a40b65363bfce27dd12816c06c1a51850cec48c44a3994e4799e7fb5489c0e06fd7b43ee62f954a24d9a2538d89146eeab5d3f5d75b3b9c349949583d0abdb
║  cbe4d385c5facd5045e275e46f67299af50c53f6cbb2d14d3497f305714935914d7edd4af96d7647ce3b90021be49f5afe9f46bf3350e7522af60d7e38546c32
║  f41329b365d8d623f7fcbd25baea7accebc3442956d28b5192d5bd8ab460619ee434d69a3769e3612ed4826004648425c357126aea75dc6d759208fd09477057
║  4c5ed5681e2d57b7cc5611ae8ec731de2a8c98660e6ef593beb5e23aa85867d06db71a2671af531d00ab3b7e84cbf9edccbcaa1f9e292a8f704deb3a9267a84e
║  59082db7d7997ff0de51c6a00721826ee179f7dd352bb11f66dcf284ee8cec6ddd19dd0f384fa7885f3835e9f033df2bea0910f28c4fb2c65066f8abbccb8801
║  9ac8f2ba2dbf933c99e1f67f26fb144d85f4f631fb02dcb924f88d820ae33805b805d0f50ecc5ee4f4203c6b3d1a3fd47814151fa2337f57f23ae3506e9b7fc0
║  4e9302744904d6d6168340696a9defff8cdb466f44be5f858b59f4e24642356142f72458234a28c85d543cd287c765114a99bf2c8e2af782a5f09e246830bb06
║  9ffc4f598912a36e7b5f57002f7aa9ad30928e039178839b7c7c4fcd612badda37977c70e5a45ff8394c9191823ca6f8a5c183be394e240608a5b7a2d4e004c4
║  0bf7a229f9d1c2525d27292276a286325b53a32613e0b36d80c49f03dd980053da3d6cfbf80d6f7bd8ace8b777e8819dc0133cbfec33ddfc0c4fd8f8a6c0eb85
║  be160b003f74b6840ce1ac25a732d61558f08510d8061ebffe7ba647808fec9422439e720da9bcb661054a049d4f9bcf3d3c2ca4ca22434fe1df1fb036e62e53
║  6816e7f2c2a4d241f4c1f3f211b1c0d84472cf408a92ee50ebb7fce63ed31304558c2de5d09d700632bb351a1355f7f3e251da40b58c8b95a0d367ae6ddcae27
║  bd243bfc6d254ba23e16d03056896922da718a10c7bb83331783fcc3c177eb7db02347e6fb9f13b3f565588bc45e12fab4e1617f71da8d61bae819a12015e8e4
║  a9fa30df26050c73d7c5e6380d407cef91741079ea0d415111e14175aafb893b61f145f591dfdc3309fdac4cb162951302ed9fe75a9443ba93d16e53837e7fa2
║  3474a923a22e66838d8be0711672fc506cb0974e45148fcf821209ecf689a7231827c87dae86f632c91e5585b7bbb2907b76b60640260e4c6982810e0002ec7f
║  1038c8844ab3b15a0625799265332a8b3a208ee7b126f5a2ebfd55a735b0aac0b66be361a6f94cd6d7adbb8ecb22fd531725383db44325e304cd77a567a031d9
║  51283a793a66ef003647757714c136d0866b9c37c03b15ae456cfc72d940a1e01175b25a4d1f51f4ef9011b9080627de5a089f3505afe797924c70fee038976f
║  8f14084a12ea69e296a6fe89dab6bf4de907ba936d5e1f190afcbb9a2aff848c6ed95540fd7343ca3c7bf8d723c9932a4d7f8deca88dd68992f2ed5dd0375971
║  015f53868dc9d8f798c41f10a7a6fd4705144a1034b4b33bcf44ba25e25953ab859664ba3b5048741fc677717bbaedfec29cbdc1da1ecfd8ba666e6f5698b6ae
║  038c6c1154c28ee51fc6dcfa95a747f011ac77101ec537da0df6205c0901fe014d02f2efccbdf48ed1339f6dbe3d780a527a5f4d8088698641a25635b49b734c
║  ee55519eae00c84a402782507a5365b98ea1ca21b3571fb845658806ecc6b514d45fb8539c4b8dc68ce713c2788e32927af43cbe150bdfb9857dd76080c57d47
║  ce3ef76c05b439963c367ff96d160e752e72c9bb1759e7ab716c85dee3d73ec23d2a4726b6945294875a29bb0fe3362ad0a13b1e0a3508d13ff0ef2e9fcd4622
║  f4ab8576b53eddcbb1b910ad7f6b7feda5afcd1a5a4411b2da25c846f0a6d5b04bca0c1d2695ec28acb7cd47c7a8dd39926c1bdf7357e05b90610168734ec83e
║  b983b27db981ca7883e88be4f79ff85fcbfbe03d95c7f3b7f26cd2ee4b333a2a4030ffce919404a487ad206345573307f546e1ceebe37bb77cab6c6f39c46d4a
║  e8025f1d1065977a40e9d685595c7da92506a049a12dec7a908a441e7c388d971c526e4ef941329a33f40a7e1d929e0e779fe50d3ddd31960078d83b83058a17
║  cd77ffba4189b69e40e0e0e9e21cdaba9cb06fe4c40e24bdd24499433f223aad97b403036bf504a9576d93adeb3735d118135353ca4ca50aea439b82fcd97e10
║  0665e5c6b0e90d615de7211f543e88a5055ad9a245d2c2aa259cfc2a82a3b9b1af9671ed5895cf543d3da20b88a02b3ff253259f69487cd3d02cb2abcbd5e23a
║  ded4d909351cf5af539cd62fa12e78d09ce3578f959898d31742e94d4d6b5338f19efe198f0ca4b802297b97383d1ef212ef3aecc0bbbf7d05a5d845af95b583
║  2afeb7faa46059030620354fe5f18ac7b51d3255e2e57b5949558b93bbcec36cb83051d978aee2af5d1e4f0535d6a21b11a0c0127ffe686914753f5bde33707e
║  269a5c7dd4f8e0f15b7d86a99a6dda2ed840b0d05485ccba4defedfba06d6e2e1cf7300b2e3e7175ffe2ba4a2bab383a18577e573f10525dd0d309274a74e108
║  ee99153ab698f0ad4d71bd55caaea93351aefe0e85260398d43b4fc9ecf9c955fa77784182b393568033dd67fc036e6cd4f9443668691ef505e8a605a708125a
║  121c98c3cb6ac9348e8e29dfc2e87d1ce0d33c743a757ab7f130f738dca71b3f566fda0c4df0be8a2381cd247b76e572d249d7ddf27e2e1e1ac0fb9638c3bdad
║  738bce0563a595f58d9c1ec433a5e128748b3d1288ac9b7e545127ffce17f85310d17b25eed8b948b263ae912b821a2d204af4013d119925f4a0cb3856bc64e7
║  053e7774d42ad0984f5c4f34570bf281537bdd3ea45acddd8bf719a4b5372e52160256d398c291286c8e8fc69dc76a7f3390245d5659f38a74f46d66c985495c
║  099bdffd62908c19403f1ae4955baac9d5808fe91375a34a5f4a73b1cbe8f51f90e6c054129e624b8044ca38d910e80f4fdcb3d562586dbf18cd1c519bfb63aa
║  19c70f071f98b7aa7dcd0595bc27ff580e8b9c37984abf0ed0cf30ee309feda0a20a2d30650ea882af963e87110dc6a9a3cdb1aca2ded8323d1ff8038a856713
║  eb52b2198729e28219f3cfdd3d08214c2f899365a9a2d751b39c700f54b6e40b25569c29c2447ffa869fe38ab6ba94133e2861780a65b33734013ea0dbb0acb8
║  ca2c3725b88779e617e7296a6cbb21c5e2911106fa55dc33663bb4cd595e28387c73c1b93f3778d0760eacaf2b41e6b07bc2cadccf8dff70d4f4157fcc23a1a1
║  e68eee516dc2584b8bb9d97b508858efd150ca5031e390bf011046ad0c8db84fd937c797b0ba01f2f589e205a015e2ac62cdf064981a6b5464e236190dcebbcb
║  f646cdfa8a10b7ae6455c869b986dc0c491e70f50b25104c50c6ac74445e6b87f3f5ae952e67d325498cf62c6e3386737e67b5887ddf9139a7b91360804662e3
║  e316382ee418202c2d5777b935e07978ab509d5ac98fc14ec8fdd2904fd9a2cf9a4fdef030dc5932193af7a00a7604fdd8916e35c7d598cfc5d176864da69e0b
║  205f7482949ba0f8f91937494c6eb2d3e6f64f696e74f6212641496e9ec608103c44596aafb84b556671858ecae8eb078a45e6fb000000000000000000000000
║  00000000000000000000000912171e262f3134
╚═══ 1 ═══╝
*)
