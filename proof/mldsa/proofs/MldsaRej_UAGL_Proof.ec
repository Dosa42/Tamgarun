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
