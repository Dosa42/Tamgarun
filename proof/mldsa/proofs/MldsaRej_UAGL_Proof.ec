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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9a54332eef4f9bbb0f16807cfc2ffe13c899e37ff3a6de4dd1b6a26afbabd0e50e1a420023f107dd28670355264cea0b347394705f7c46bea552fe5ca9358908
║
║  7a2a5a3389afb3f590321ff72d4d969ef6a748156fa5934696c9da60f70e7076ef71c246504b93b6ffa093e02e2fca83a14cc9fb2f430466760172ed0729171c
║  2bed9ac2bc9bb8433f4d219d1a0236ed27a00bf877aa8076a14742edf468c91456312bf6d88e4f41f027d3678e0740dd78603ee13539471f084da0f0acc8490c
║  9cdba0c38039dded9a7ba172da1c18d6a2aa7ab2b388c8db901dde47e18a70ce66fb3e5f6f3306e1c6e677b9e6dfd5f17bf528a9c90451705ad6ac9fe1f65c66
║  9f33d043320d5c990cba5eae19537c404ab6e48098ec04b2a245b30d8544793f44a3b75eccca8ce259c8ed8cd39da1a440cef0c66861cd8c8a75374516397a48
║  7dfe9b7fe4634f348dfd2336f8e4e2d3ee6152614f5ddc3d5dd96db1492c6e5bc619fc188a05a04c50f8ac025fa9e9d3134db7793f5794ca06a1f824ee39c68c
║  09904bef42049ff8c2148f33a6bfbaa08f5f285a1fda16a2ce7502a193214191c88cfdab819756cc08dca79531ccec19d75e6374bfd3e541a05dddd16d279a69
║  3d04802b5d88a6e882d332d46d5f2bf0b164edc2d45886ed1ef7bd25ed08f2a737fbcb46ba1914498b1bd8b057a37ed248f8e14a9063bd5e2c083be8d3eb1759
║  4860133faee984e380e8e24e8c7029386ce7452e997c8e02f2483359155cd31e44fdb142de0b15ed6418872289da8661604f78d0e4b73024c93699ba91f65122
║  47cb12fc70359758e7d52b3a481d4a920ee4e374d77cd24f70a1acd15182f8f0e76cc7c6c8f358ced5ff00a0dda7e7ae6dceb8990a19ae52146f1196d9e2fe4d
║  804ed51738902899c1a77b4d4f46c37eb10b82b82b9da006a70345f8b0a7d2e1af85ca88e7de389720356d2cc9a7b5f1454f30cd724c2544ff6eaa69542194b2
║  3ec50396b6a2fe91dea2d9e1394ea4f2e58c1d431018a5c4373a568213e247078fb46cd4e6739171e484ea0d9c0332a5553ef2035f9f5be7ed66a21cf20ceb63
║  8c2e54c74683cf3e437245897e53efdd81929d541febc21770e9723945ccd6de4acce41521fef625c0f0807eab965094e29e23c74056da567835d10e4a370532
║  ca69feed8e4902d418f764dcaf975225b9f6d2b68e023dbeb68a854fb1bd2a61dc87556e1e874605a8090273cb7fe76d5c093e067f7333981922974975291301
║  8c540463f94499fa65055a057732273ab4acd7260570cac6daff8ceccae7a611712df516dd2ac3b2f6da012967073f30b545c0669c48149f555a5739e2bc3f2f
║  4b4b3cc7d9341d6981666615e0609af75d08720629dfc04314fa2527151e56c9081bc2cb6a92e763fbe008901c3e5cce9bfe15cf744cfe482397554d2fff87f4
║  419e7f4ad849feb5c7bee21b6cbb751cd89fcf16350c37b4c05dd8ad036edf7f2bb26762581d76640af58330526647c7605554c843f47549e259ead43c82f7e0
║  fad75270d1ddf1e20486dc1baca37a1db22cdc6c1c1ef30be749d6172a06784344fd1e0a55789cff4106e7735cc7ce73f31012734e96eb34c09db143a64ba5c8
║  88ede148de16edf62dc65c9c18a44fc2911a687166fb0dec87fab76273ba3c9ceab62b194afe32b04228d30a87676b1cd029bbba10da18df6ca6e5974d78b115
║  5a48c97e287748d8d2e0bfc5b4b2ebc8272f9cba9e882d205a4b0b046de5e246b4fb4b6e57a49936adf3116ba73b67c10e65846fc8c760165509bbde2d0556c4
║  a77c28fca1e6d5279f4bc2d03a64a1361cac93f4245bffa4d67751129583a1ef66ef0d1830851b6c1705d9e4b134c0f08a813ea07c921a446edef6cdc2f5a054
║  018caf559f03b1ef37d135e90ef63ad66053ca6bb53e43ce5766acbb7070f2422f1584407f1f882ae5a85b760ae5ebc486c1c1a04412ede3103b16a8cd67744c
║  59a1e087f41e3f42846f4dcaa81edaa09dd0087effb1d4a9b1514a1aff6e924b14382d62b31d84948b9421f9234152dac63ad8469989ba5141f2af5b1d61482e
║  ed32994cf6178aa0bd55f1543a8dac02a30278e2e98a49ecbaaea51dd7ca8c3800c47ac79c170405f3f3d875abf641b31588dc7925e9c898e4698b694a4bc1ce
║  ed5c176f07003195fb82b5f75797cce3492d14ffb63b99e3461a8a764a3eca51e34afaf9f985cecddff35389d512c45984f63389571ca298df31092c97a16179
║  b7fa63002bb103ff42de655db077583b039f076e9dd147d1b3796951367f361574357f9c0a372986e1db4e991bc77d7030edbcd44f484bf36af1ef8db63547af
║  9ecbaeadb8672e0499943c1b063abcf3e0fd6ed87280f644f6400270423218021d68cbe46362b3159d7f849d819738fd287f673a536bc8f44b3a1b5bf5628faf
║  04e3687d081d612a7625b0cffbaa284730badfdb2b9db29a6176ab7aab8ee1e5526774ae9a3c338888c5db225e4290b714ff74bc4340ff46cca816dcdaba3cae
║  cf98fc42fa210a3e8873e464451ca8a23f90bb826ad011d56eeff2a853251526c83bc8363927c91c5229a5d1082a23b79140b0f2f5c5ce5c69d2ba2705a5a0f5
║  f839f7b5e98876c5acefded49fc36c0a95917f2aa9e4dcb05a3e818b73d3c055bc9ea6dc48adee46fc75cc4aa8b494e1e0673f65868722e9b8890c8c0e5207dc
║  29e6cb104afa2bb5cd59613aac9ac9374002b179c01ea0347e977568a175905c80e80c90ff20f7d396de428adbef1b6bbe2fbd60c5104a8ecfbe850ad5e9e263
║  b166b7c440da87248e42278af3388571f4c157f81b9a1e6e070033e77fa00852ed5d98fcebcd6ce8b05a37de729deb8c10f15069a3e7b7fd34fabe262bc45400
║  85a80d244d0c33db217dfd8a712b41c38408495e9dce73e34d33a4f57ec2396b1f95ff364cd9c21e201e6e87fbe5ea6f6a1b97bc87534daf6db66c52a8e99528
║  0d0e7eba2c6c0ec521b2889e5eae31d62a2278a1e04e790eec6ef539c99728afa82ea9c00bd2c3ec0a2a8c43f2cd2d66f572f95810ac8ad8944ee7ead0c39480
║  78df3f2e0a92bfd620f65afcf282ef8a560e917828ff4131e558b23ffb286a2c716def3a12ecafbca2648cf100176753569dbfa312d8b5339b691021963b8bce
║  5f50c0117dfb32a59d404af36654ac3e77be0b75467a02d19a66ac75806e0a7d433896fd7c94972238911632d06bbd833d937722077bb0cab6112a4b6f21b4ac
║  5950b6da8c8ff07f2d349f50de34c74038313b0f3b4aa64e768958e36228b3a0e80e1264250c704ce45436663e60bd53a3e8698a6f3dfc6ccab972483cee5e46
║  d3c313b300aec084658b14152d64870d48d5ffaa83352b74a50253087673d7612a65a9f917ab80a968dea2f68d2624c97543b63825c5e4bcccd74e816898d6aa
║  6f22016693759acda0441b7c672729b4d879d58bde469f243bebd0469164ec3f13f58013cc15342f6d8737a414ca3c1413c9488c6355e1f5e77754023fc67efe
║  28f197bb2c914282826aa179a1719f59504fa04e62543f6ab81ad40beefec1b82f2eef6f28a6340e868605b4e143ff24601c2fef4dae20296592dc06f26c2f12
║  fae5477e04d16a288bb783fbaee1ee1ce314014074bd9b908fb95a31d366d276c0f2bdeee4f42e59f99aca3b55d2eb6a958a977a26ad59b3302f6420be3bf907
║  b59f8167441c9b8e2aa0d0fcc9c5acf6834d581af70fa047e9f1e214faaf57da9265f3c5e2171e56ef4fa244b9b32db82fa91b1e8a6f6936e259333ad1a3c616
║  b1fafaae34958fa252c938c3526106355e4f55a5a1505f4edf10a1b9d2f197ceb3d7a1455822422671e911d046efc7d1008234bfc607fdd33cb062fcf8d4300b
║  05c7de5f334f0700916102a77e4e93137d4e1d52dcdae5320e8e76970c04b84914ddcaeacda64b45c1e4421f55aad72c92778125dcc38d3911424f94886dd950
║  873f893b92613e4c6f5bf5a343ca08cd94d61aeda37eca5780cc505e310e2a86ced11426e6965d0c396655976bd059e0637c2b66de4495fab8bca9915b3a90f6
║  e3bd3168e068c5847e5ade0d42ae95f3ff4b9c3aceba02c9b73fc541bce66b2eeeb07c5d9fc2972dc75e6edcad7b8f2cb41b4e495734a5400d7a398a3c268ca5
║  2669f296375bfc2c2fb85009a01f713c65365d2b57249c214d7ca0d48ecd3ba2459131cd26baa2c9dc6a46fa6efb6feef78ef3fdec435815d2ac75ccb83e7f3a
║  2176d1bd2013f1bb8dda00e7d9bfeaa47c0a9fdcc75cc6c75a00d0eed6ea4d6c8d5795b34d81dd33cc63205599920240c14f8a9313e36b728e08e6faaf8f3ca7
║  e17a3451d76e972aa29c99a275834f05af7064f0128f8750e21d56778fbd28d12a95fa6c5edf06ab92fcc193a7af3fdf9565d6ba7c3188498ae41f0a9c940a3e
║  e86439744a87721a64075f430c068d67d2ff3f1047f0dcc10c1b6a10d25cb5e4b13ccf732b1c356a30570088cc5654cbc1cbea24e0b6080ce8f0f76173e83222
║  de65641b5b151833b2a0359f40e500270ca746bb1d2787eec261a786f8751a60d21b89715e75869328a32d9382b1f3761d10d8c40a056988dddcdd4ed07913e9
║  c4b794f36d3f27074ed780f55fe9fcc0e16c007f56a681636140c4ed938ba6fd61df1bbad36ca637002651ac99eb7ef891a0862a0871ba9be8187a4a40308f04
║  9c2ac42a849e58d903f8c36376c275b559c1c43e838d1971494e6e53d8c3b124c763150da0344ef6269c2921c2a8164c7d6086eecdd8dd1ebd3402260cb4371d
║  c654ed6f8d738a55548df68258a0cbca104e4308f0148678726092f5daf7c1d816fe956fbfd33d4c91bd1bebfac324e105c83b8f4bb3e8bb275eaf66152c83b4
║  ed8da2297fd346a3c1b5a3dd561dc2f26315baabe7f21123c36d14ec9ef1775b68a9fd098aa23b96b3e7934cf9c55a130d6309ee2dba6f13c8a26d4852cbc186
║  f96902e3bd265b13d1bee62659fbdc89c67f87a12650389e3b132530c2883dd205c466640e926ee04bff5cc6eb3903437f54d8d11f36cb0304cf9c1b9df33b94
║  11f38c9045c93384400586e087792296682e54a938670605525f06ac0cfce6d7dd6abb9c8cac7027a2dc102194af8d342846e901359dfd8e9bd9a305a5d82a6e
║  84f4b7aa9d33fb78c495a3b9843c9871c1b335a9c24314646efbc8cf63924f48986e931c6f6c749eafbb24cd7eaed280f24880d41fc9600998bff6fc32e6b33b
║  c2a3ea5204896f761e222618c558482d72053e804332bfa118a0729be717d4eb575650f61d3744d71214e49ee65758cc9f1a38b9a04f7c0bf7d057886dbb156e
║  6bb7936234ce3569b77b524313f2b1a6fffea39797bb4fcabed56a046f5335b21102d29ef5a1a80a8d6e75f2e72c55296a18a6bed5efce9f06f145bb8833b173
║  cc8b17f7bc2bf0fd8f361cda0ded54fbf59f7a8731f35fb3ebae8c956d5669efde793491295e0e7fb2a62a258991441476f9df02880564fe06276c7725c191bc
║  2ab0b4fbfbb3cef0193bf5618a48969cfd6278c95329cd39e902562397a4e99b020b907b06616c466f8d46b9edea240baaa70762cb3cb8a9f4f89ee341f34af1
║  bd036a22eca68e87106f891938bb47c32de15ae6b8db76e2a6fe7cdf377ee59e0322ed50824c14d47ad8597744be468e069152dd1a4e81fb3ebfae71fa148ac5
║  c803f3cec566de797403039e16671cd15fc2d4d4e28f4e3b5ce3af885ffe42919b4fc6d0ff9852435359863fe06fc20cc91b2c6058019087a797ee084ddf8925
║  0edf0fa41c5fe16b13ad3d56907cf66698d31033afdc079625e49818bc63656bc47c95f02dd2e5b46b90bae6594d9a8234b8b8c62364d9aeaeda4af9ad8cf24a
║  541b6ae26f07fc991fbee2bd70f1f2cdc7d34ff255b13b3b02203bea34ce31c46616cc5bc2c64394bc5ed26b6935bef457038e7ab954e09108134be5fa3f3a1b
║  781905b81e9c3217c6b789d5f037db7fa934e549b3f578c76a3a7a99bcdccd1f19a2d7a00adaaa59ee6536fd5c322ece1bb2b30de5ef7de1cc3f6762b902d16b
║  c25fd3347e67268307f649c3d0c6b08bef7f5eeababe84454b4ee9c819ccf5d6c6a4c08c2293cfc33791c96f88593ff199059cc98dbf6f3a75456b4ae76700d8
║  49410bef63516ad9e80753ce19cb7dc9446fea8675ff72323d0a3188131f9e0f420fa8f76579cb5ad3c628a74d2a27cdc0f50e42aef84007d03305600d040903
║  b5c130349f2a47a08fc6e60c92588d5edf8b074a056a82f9eef2759b0d659ac57462a8112886282976067d6a1efdc7825caa2ee6b08d964103408d23d1d7b869
║  bd3dec5e2f7163a9651f96beb098efa76e9cf12fa2993dc17b7c17daf5150e97d21d562ee2a21313668ce4819039695e61d2b59dd747a42da01f6c92dbd71e3d
║  903efd2f20b9ea0290e05a54c53bbf969f8a44b6f5ae98d66b1c77985736d67382765e46a18805c6137984b4466af0bc66c01e6b3141a77d08200b7658c503e7
║  1b304d688085b7c7d02543609ca1e40001043aacadafbfddf00416242f50515f7a90b0cfd9282c474c6e829ac3c9cbe1021141536067c2e3ef252c35acc51d2e
║  32435185b6ed0000000000090f192530393e46
╚═══ 1 ═══╝
*)
