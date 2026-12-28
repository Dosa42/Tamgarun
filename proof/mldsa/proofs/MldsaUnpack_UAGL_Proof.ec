(* Bit unpacking of polynomials in ML-DSA-87 and ML-DSA-65: the loops of
   polyt1_unpack, polyt0_unpack, polyeta_unpack and polyz_unpack.

   bat m a      the byte sequence at address a
   uval f d i   value i of d bits in the byte sequence f
   un1 .. un3   the coefficient expressions of the source, one to three bytes
   *_unpack_h   r[i] = uval (bat m a) d i, or B - uval (bat m a) d i;
                memory outside r unchanged; indices inside the arrays         *)
require import AllCore IntDiv List StdOrder BitEncoding.
(*---*) import IntOrder BS2Int.
from Jasmin require import JWord JMemory JUtils.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPack_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Accumulators over a byte sequence                                          *)

lemma acb_b f j : acb (bbit f) (u_zext8 (f j)) (8 * j) 8.
proof.
move=> b; have [-> hb] := zext8_of (f j).
case: (0 <= b < 64) => hb64; last by rewrite W64.get_out 1:/# /#.
rewrite (of_int_bit (to_uint (f j)) 8) //.
case: (b < 8) => hb8 /=; last by smt().
rewrite /bbit; have -> : (8 * j + b) %/ 8 = j by smt().
have -> : (8 * j + b) %% 8 = b by smt().
by rewrite W8.get_to_uint /ibit /#.
qed.

lemma acb_bn f acc (J : W64.t) p n j :
  acb (bbit f) acc p n => 0 <= n <= 32 => p + n = 8 * j => to_uint J = n =>
  acb (bbit f) (u_or acc (u_shl (u_zext8 (f j)) J)) p (n + 8).
proof.
move=> h hn hp hJ; have [-> hb] := zext8_of (f j).
apply acb_or => //; 1..3: smt().
move=> b hb'; rewrite hp /bbit.
have ->: (8 * j + b) %/ 8 = j by smt().
have ->: (8 * j + b) %% 8 = b by smt().
by rewrite W8.get_to_uint /ibit hb'.
qed.

lemma uval_rng f d i : 0 <= d => 0 <= uval f d i < 2 ^ d.
proof.
move=> hd; rewrite /uval; have h0 := bs2int_ge0 (mkseq (fun j => bbit f (d * i + j)) d).
by have := bs2int_le2Xs (mkseq (fun j => bbit f (d * i + j)) d); rewrite size_mkseq /#.
qed.

lemma uvE f d i acc p n msk :
  acb (bbit f) acc p n => p = d * i => 0 < d <= n => d <= 32 => msk = 2 ^ d - 1 =>
  u_and acc (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> h hp hd hd2 ->; have /= h0 := W64.to_uint_cmp acc.
have := and_of (to_uint acc) d _ _; 1,2: smt().
by rewrite W64.to_uintK => ->; rewrite (acb_val _ _ _ _ d h) 1:/# /uval hp.
qed.

(* exactly d bits: no mask in the source                                      *)
lemma uvE0 f d i acc p : acb (bbit f) acc p d => p = d * i => 0 < d <= 32 =>
  acc = W64.of_int (uval f d i).
proof.
move=> h hp hd; rewrite -(uvE f d i acc p d (2 ^ d - 1) h hp) //; 1,2: smt().
have h32 := ler_weexpn2l 2 _ d 32 _ => //; 1: smt().
have h1 := exprn_ege1 d 2 _ _ => //; 1: smt().
apply W64.wordP => b hb; rewrite /u_and W64.andwE h.
rewrite (of_int_bit (2 ^ d - 1) d) //; 1,2: smt().
case: (b < d) => hbd; last by smt().
have ->: ibit (2 ^ d - 1) b; last by smt().
rewrite /ibit; have ->: 2 ^ d - 1 = (2 ^ (d - b) - 1) * 2 ^ b + (2 ^ b - 1).
+ have ->: 2 ^ d = 2 ^ (d - b) * 2 ^ b by rewrite -exprD_nneg /#.
  by ring.
have hb1 := expr_gt0 b 2 _ => //; rewrite divzMDl 1:/# (divz_small (2 ^ b - 1)) 1:/# /=.
have ->: 2 ^ (d - b) = 2 * 2 ^ (d - b - 1) by rewrite -exprS /#.
by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The coefficient expressions of the source                                  *)

lemma un1 f d i j x msk : 0 < d => 0 <= x => x + d <= 8 => msk = 2 ^ d - 1 => 8 * j + x = d * i =>
  u_and (u_shr (u_zext8 (f j)) (W64.of_int x)) (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hx hxd hm hi; have h := acb_b f j.
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by apply (uvE _ _ _ _ _ _ _ h1) => // /#.
qed.

lemma un2 f d i j j1 x y msk :
  0 < d => 0 <= x < 8 => y = 8 - x => d <= 8 + y => msk = 2 ^ d - 1 => j1 = j + 1 => 8 * j + x = d * i =>
  u_and (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
        (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hx -> hxd hm -> hi; have h := acb_b f j.
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h2 := acb_bn _ _ (W64.of_int (8 - x)) _ _ (j + 1) h1 _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by apply (uvE _ _ _ _ _ _ _ h2) => // /#.
qed.

lemma un3a f j j1 j2 x y z : 0 <= x < 8 => y = 8 - x => z = 16 - x => j1 = j + 1 => j2 = j + 2 =>
  acb (bbit f) (u_or (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
                     (u_shl (u_zext8 (f j2)) (W64.of_int z))) (8 * j + x) (24 - x).
proof.
move=> hx -> -> -> ->; have h := acb_b f j.
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h2 := acb_bn _ _ (W64.of_int (8 - x)) _ _ (j + 1) h1 _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h3 := acb_bn _ _ (W64.of_int (16 - x)) _ _ (j + 2) h2 _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by have ->: 24 - x = 8 - x + 8 + 8 by ring.
qed.

lemma un3 f d i j j1 j2 x y z msk :
  0 < d => 0 <= x < 8 => y = 8 - x => z = 16 - x => d <= 8 + z => msk = 2 ^ d - 1 =>
  j1 = j + 1 => j2 = j + 2 => 8 * j + x = d * i =>
  u_and (u_or (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
              (u_shl (u_zext8 (f j2)) (W64.of_int z)))
        (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hx hy hz hxd hm h1 h2 hi; have h := un3a f j j1 j2 x y z hx hy hz h1 h2.
by apply (uvE _ _ _ _ _ _ _ h) => // /#.
qed.

(* first bit of a coefficient at a byte boundary                              *)
lemma un2z f d i j j1 msk : 0 < d <= 16 => msk = 2 ^ d - 1 => j1 = j + 1 => 8 * j = d * i =>
  u_and (u_or (u_zext8 (f j)) (u_shl (u_zext8 (f j1)) (W64.of_int 8))) (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hm -> hi; have h := acb_b f j.
have h2 := acb_bn _ _ (W64.of_int 8) _ _ (j + 1) h _ _ _; 1..3: smt(W64.to_uint_small).
by apply (uvE _ _ _ _ _ _ _ h2) => // /#.
qed.

lemma un3z f d i j j1 j2 msk : 0 < d <= 24 => msk = 2 ^ d - 1 => j1 = j + 1 => j2 = j + 2 => 8 * j = d * i =>
  u_and (u_or (u_or (u_zext8 (f j)) (u_shl (u_zext8 (f j1)) (W64.of_int 8)))
              (u_shl (u_zext8 (f j2)) (W64.of_int 16))) (W64.of_int msk) = W64.of_int (uval f d i).
proof.
move=> hd hm -> -> hi; have h := acb_b f j.
have h2 := acb_bn _ _ (W64.of_int 8) _ _ (j + 1) h _ _ _; 1..3: smt(W64.to_uint_small).
have h3 := acb_bn _ _ (W64.of_int 16) _ _ (j + 2) h2 _ _ _; 1..3: smt(W64.to_uint_small).
by apply (uvE _ _ _ _ _ _ _ h3) => // /#.
qed.

(* without a mask                                                             *)
lemma un3n f d i j j1 j2 x y z :
  0 <= x < 8 => y = 8 - x => z = 16 - x => d = 8 + z => j1 = j + 1 => j2 = j + 2 => 8 * j + x = d * i =>
  u_or (u_or (u_shr (u_zext8 (f j)) (W64.of_int x)) (u_shl (u_zext8 (f j1)) (W64.of_int y)))
       (u_shl (u_zext8 (f j2)) (W64.of_int z)) = W64.of_int (uval f d i).
proof.
move=> hx hy hz hd h1 h2 hi; have := un3a f j j1 j2 x y z hx hy hz h1 h2.
have ->: 24 - x = d by smt().
by move=> h; apply (uvE0 _ _ _ _ _ h) => // /#.
qed.

lemma un1n f d i j x : 0 <= x => 0 < d => x + d = 8 => 8 * j + x = d * i =>
  u_shr (u_zext8 (f j)) (W64.of_int x) = W64.of_int (uval f d i).
proof.
move=> hx hd hxd hi; have h := acb_b f j.
have := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have ->: 8 - x = d by smt().
by move=> h1; apply (uvE0 _ _ _ _ _ h1) => // /#.
qed.

lemma un1z f d i j msk : 0 < d <= 8 => msk = 2 ^ d - 1 => 8 * j = d * i =>
  u_and (u_zext8 (f j)) (W64.of_int msk) = W64.of_int (uval f d i).
proof. by move=> hd hm hi; have h := acb_b f j; apply (uvE _ _ _ _ _ _ _ h) => // /#. qed.

(* the stored INT32                                                           *)
lemma st_of x : -2147483648 <= x < 2147483648 => W32.to_sint (u_trunc32 (W64.of_int x)) = x.
proof. by move=> hx; rewrite trunc_of sint32_of /smod32 /#. qed.

lemma st_sub B d f i : 0 <= B <= 1048576 => 0 < d <= 20 =>
  W32.to_sint (u_trunc32 (u_sub (W64.of_int B) (W64.of_int (uval f d i)))) = bv B (uval f d) i.
proof.
move=> hB hd; rewrite /u_sub W64.of_intS' /bv; have h := uval_rng f d i _; 1: smt().
by have /= h20 := ler_weexpn2l 2 _ d 20 _ => //; [smt() | apply st_of; smt()].
qed.

lemma st_uval d f i : 0 < d <= 20 => W32.to_sint (u_trunc32 (W64.of_int (uval f d i))) = uval f d i.
proof.
move=> hd; have h := uval_rng f d i _; 1: smt().
by have /= h20 := ler_weexpn2l 2 _ d 20 _ => //; [smt() | apply st_of; smt()].
qed.

(* ------------------------------------------------------------------------- *)
(* Coefficients 0 .. n-1 written to r, the N source bytes at a unchanged      *)

op [opaque] upinv (w : int -> int) (r a N : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r 1024
  /\ (forall j, 0 <= j < N => bat m a j = bat m0 a j)
  /\ (forall k, 0 <= k < n => vc m r k = w k).

lemma upinv0 w r a N m0 : upinv w r a N m0 m0 0.
proof. by rewrite /upinv; do! split => // /#. qed.

lemma upinvS w r a N m0 m n n1 x :
  upinv w r a N m0 m n => n1 = n + 1 => disjN r 1024 a N => 0 <= n < 256 => W32.to_sint x = w n =>
  upinv w r a N m0 (storeW32 m (r + 4 * n) x) n1.
proof.
rewrite /upinv /disjN => -[hf [hb hw]] -> hd hn hx; do! split.
+ by move=> y hy; rewrite get_storeW32E hf //; smt().
+ by move=> j hj; rewrite -hb // /bat /loadW8 get_storeW32E /#.
move=> k hk; rewrite /vc (cf_store _ r r 1 n k) 1..3:/# /=.
by case: (k = n) => [->> // | ne]; apply hw; smt().
qed.

lemma upinv_end w r a N m0 m n : upinv w r a N m0 m n => 256 <= n =>
  (forall k, 0 <= k < 256 => vc m r k = w k) /\ frameN m0 m r 1024.
proof. by rewrite /upinv => -[hf [_ h]] hn; split => // k hk; apply h; smt(). qed.

(* the state at coefficient c * i + k: C iterations, b bytes and c            *)
(* coefficients each                                                          *)
op ust (w : int -> int) (N C c k : int) (_r _a : W64.t) (_m : global_mem_t)
       (r a i : W64.t) (m : global_mem_t) (s : bool) =
     r = _r /\ a = _a /\ okp _r /\ to_uint _a + N <= 18446744073709551616
  /\ disjN (to_uint _r) 1024 (to_uint _a) N /\ s /\ 0 <= to_uint i < C
  /\ upinv w (to_uint _r) (to_uint _a) N _m m (c * to_uint i + k).

lemma up_rd b w r (a i : W64.t) N m0 m n :
  upinv w r (to_uint a) N m0 m n => to_uint a + N <= 18446744073709551616 => N <= 1024 =>
  0 < b <= 13 => b * to_uint i + b <= N => forall t, 0 <= t < b =>
  loadW8 m (u_addr8 a (u_add (u_mul (W64.of_int b) i) (W64.of_int t))) = bat m0 (to_uint a) (b * to_uint i + t).
proof.
move=> h ha hN hb hL t ht; have h0 := W64.to_uint_cmp i.
rewrite (adr8i b a i N) //; move: h; rewrite /upinv => -[_ [h _]].
by rewrite -h /#.
qed.

lemma up_rd0 b w r (a i : W64.t) N m0 m n :
  upinv w r (to_uint a) N m0 m n => to_uint a + N <= 18446744073709551616 => N <= 1024 =>
  0 < b <= 13 => b * to_uint i + b <= N =>
  loadW8 m (u_addr8 a (u_mul (W64.of_int b) i)) = bat m0 (to_uint a) (b * to_uint i).
proof.
move=> h ha hN hb hL; have := up_rd b _ _ _ _ _ _ _ _ h ha hN hb hL 0 _; 1: smt().
by rewrite /u_add /=.
qed.

lemma up_rd1 w r (a i : W64.t) N m0 m n :
  upinv w r (to_uint a) N m0 m n => to_uint a + N <= 18446744073709551616 => N <= 1024 =>
  to_uint i < N => loadW8 m (u_addr8 a i) = bat m0 (to_uint a) (to_uint i).
proof.
move=> h ha hN hi; have h0 := W64.to_uint_cmp i.
by rewrite (adr8 a i N (to_uint i)) 1..3:/#; move: h; rewrite /upinv => -[_ [h _]]; apply h; smt().
qed.

lemma adr32i0 n (a i : W64.t) : 0 < n <= 13 => n * to_uint i + n <= 256 => okp a =>
  u_addr32 a (u_mul (W64.of_int n) i) = to_uint a + 4 * (n * to_uint i).
proof.
move=> hn hL ha; have := adr32i n a i hn hL ha 0 _; 1: smt().
by rewrite /u_add /=.
qed.

hoare polyt1_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt1_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (uval (bat _m (to_uint _a)) 10) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 320 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe /\ 0 <= to_uint v_i <= 64 /\
       upinv (uval (bat _m (to_uint _a)) 10) (to_uint _r) (to_uint _a) 320 _m Glob.mem (4 * to_uint v_i)).
- seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 1 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 0) (5 * to_uint v_i{hr} + 0) (5 * to_uint v_i{hr} + 1) 0 8 1023); 1..7: (done || smt()). split; first by smt().
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 0)); 1,2,4: smt(); 2: rewrite st_uval.
  seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 2 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 2) 2 6 1023); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 1)); 1,2,4: smt(); 2: rewrite st_uval.
  seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 3 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 2) (5 * to_uint v_i{hr} + 2) (5 * to_uint v_i{hr} + 3) 4 4 1023); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 2)); 1,2,4: smt(); 2: rewrite st_uval.
  seq 4 : (ust (uval (bat _m (to_uint _a)) 10) 320 64 4 4 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
    have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
    rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 4 _ _ _ hc hr) //.
    rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 10 (4 * to_uint v_i{hr} + 3) (5 * to_uint v_i{hr} + 3) (5 * to_uint v_i{hr} + 4) 6 2 1023); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (4 * to_uint v_i{hr} + 3)); 1,2,4: smt(); 2: rewrite st_uval.
  rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  by have ->: 4 * (to_uint v_i{hr} + 1) = 4 * to_uint v_i{hr} + 4 by ring.
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyeta_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 96 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 2 (uval (bat _m (to_uint _a)) 3)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 96 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 96 /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       upinv (bv 2 (uval (bat _m (to_uint _a)) 3)) (to_uint _r) (to_uint _a) 96 _m Glob.mem (8 * to_uint v_i)).
- seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 1 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 0) (3 * to_uint v_i{hr} + 0) 0 7); 1..5: (done || smt()). split; first by smt().
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 0)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 2 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 1) (3 * to_uint v_i{hr} + 0) 3 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 1)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 4 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 3 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 2) (3 * to_uint v_i{hr} + 0) (3 * to_uint v_i{hr} + 1) 6 2 7); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 2)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 4 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 3) (3 * to_uint v_i{hr} + 1) 1 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 3)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 5 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 4) (3 * to_uint v_i{hr} + 1) 4 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 4)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 4 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 6 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un2 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 5) (3 * to_uint v_i{hr} + 1) (3 * to_uint v_i{hr} + 2) 7 1 7); 1..7: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 5)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 7 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 6) (3 * to_uint v_i{hr} + 2) 2 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 6)); 1,2,4: smt(); 2: rewrite st_sub.
  seq 3 : (ust (bv 2 (uval (bat _m (to_uint _a)) 3)) 96 32 8 8 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
    have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
    have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
    rewrite !(up_rd 3 _ _ _ _ _ _ _ _ h ha _ _ hb) // (adr32i 8 _ _ _ hc hr) //.
    rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
    split; first by smt().
    rewrite (un1 (bat _m (to_uint _a)) 3 (8 * to_uint v_i{hr} + 7) (3 * to_uint v_i{hr} + 2) 5 7); 1..5: (done || smt()).
    by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 7)); 1,2,4: smt(); 2: rewrite st_sub.
  rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  by have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + 8 by ring.
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyt0_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt0_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 4096 (uval (bat _m (to_uint _a)) 13)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 416 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       upinv (bv 4096 (uval (bat _m (to_uint _a)) 13)) (to_uint _r) (to_uint _a) 416 _m Glob.mem (8 * to_uint v_i)).
- auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
  have hb: 13 * to_uint v_i{hr} + 13 <= 416 by smt().
  rewrite !(up_rd 13 _ _ _ _ _ _ _ _ h ha _ _ hb) // !(adr32i 8 _ _ _ hc hr) //.
  rewrite !(ixw 13 _ 416 _ hb) // !(ixw 8 _ 256 _ hc) //.
  rewrite (un2z (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 0) (13 * to_uint v_i{hr} + 0) (13 * to_uint v_i{hr} + 1) 8191); 1..4: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 1) (13 * to_uint v_i{hr} + 1) (13 * to_uint v_i{hr} + 2) (13 * to_uint v_i{hr} + 3) 5 3 11 8191); 1..9: (done || smt()).
  rewrite (un2 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 2) (13 * to_uint v_i{hr} + 3) (13 * to_uint v_i{hr} + 4) 2 6 8191); 1..7: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 3) (13 * to_uint v_i{hr} + 4) (13 * to_uint v_i{hr} + 5) (13 * to_uint v_i{hr} + 6) 7 1 9 8191); 1..9: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 4) (13 * to_uint v_i{hr} + 6) (13 * to_uint v_i{hr} + 7) (13 * to_uint v_i{hr} + 8) 4 4 12 8191); 1..9: (done || smt()).
  rewrite (un2 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 5) (13 * to_uint v_i{hr} + 8) (13 * to_uint v_i{hr} + 9) 1 7 8191); 1..7: (done || smt()).
  rewrite (un3 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 6) (13 * to_uint v_i{hr} + 9) (13 * to_uint v_i{hr} + 10) (13 * to_uint v_i{hr} + 11) 6 2 10 8191); 1..9: (done || smt()).
  rewrite (un2 (bat _m (to_uint _a)) 13 (8 * to_uint v_i{hr} + 7) (13 * to_uint v_i{hr} + 11) (13 * to_uint v_i{hr} + 12) 3 5 8191); 1..7: (done || smt()).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 7)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 6)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 5)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 4)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 3)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 2)); 2..5: smt(st_sub).
  apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 1)); 2..5: smt(st_sub).
  by apply (upinvS _ _ _ _ _ _ (8 * to_uint v_i{hr} + 0)); 2..5: smt(st_sub).
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyz_unpack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyz_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 640 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 524288 (uval (bat _m (to_uint _a)) 20)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 640 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 640 /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       upinv (bv 524288 (uval (bat _m (to_uint _a)) 20)) (to_uint _r) (to_uint _a) 640 _m Glob.mem (2 * to_uint v_i)).
- auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  have hb: 5 * to_uint v_i{hr} + 5 <= 640 by smt().
  rewrite !(up_rd 5 _ _ _ _ _ _ _ _ h ha _ _ hb) // (up_rd0 5 _ _ _ _ _ _ _ _ h ha _ _ hb) //.
  rewrite (adr32i 2 _ _ _ hc hr) // (adr32i0 2 _ _ _ hc hr) //.
  rewrite !(ixw 5 _ 640 _ hb) // !(ixw 2 _ 256 _ hc) // !mulc 1..6:/#.
  rewrite (un3z (bat _m (to_uint _a)) 20 (2 * to_uint v_i{hr}) (5 * to_uint v_i{hr}) (5 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 2) 1048575); 1..5: (done || smt()).
  rewrite (un3n (bat _m (to_uint _a)) 20 (2 * to_uint v_i{hr} + 1) (5 * to_uint v_i{hr} + 2) (5 * to_uint v_i{hr} + 3) (5 * to_uint v_i{hr} + 4) 4 4 12); 1..7: (done || smt()).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr} + 1)); 2..5: smt(st_sub).
  by apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr})); 2..5: smt(st_sub).
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.

hoare polyeta_unpack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 128 /\ UGhost.safe
    ==> (forall k, 0 <= k < 256 => vc Glob.mem (to_uint _r) k = (bv 4 (uval (bat _m (to_uint _a)) 4)) k) /\
        frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _r /\ to_uint _a + 128 <= 18446744073709551616 /\
       disjN (to_uint _r) 1024 (to_uint _a) 128 /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       upinv (bv 4 (uval (bat _m (to_uint _a)) 4)) (to_uint _r) (to_uint _a) 128 _m Glob.mem (2 * to_uint v_i)).
- seq 3 : (ust (bv 4 (uval (bat _m (to_uint _a)) 4)) 128 128 2 1 _r _a _m v_r v_a v_i Glob.mem UGhost.safe).
  + rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
    have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
    rewrite (up_rd1 _ _ _ _ _ _ _ _ h ha _ hn) // (adr32i0 2 _ _ _ hc hr) // mulc 1..3:/#.
    split; first by smt().
    rewrite (un1z (bat _m (to_uint _a)) 4 (2 * to_uint v_i{hr}) (to_uint v_i{hr}) 15); 1..3: (done || smt()). split; first by smt().
    by apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr})); 1,2,4: smt(); 2: rewrite st_sub.
  rewrite /ust; auto => /> &hr hr ha hd hs hi0 hi1 h.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  rewrite (up_rd1 _ _ _ _ _ _ _ _ h ha _ hi1) // (adr32i 2 _ _ _ hc hr) // !(ixw 2 _ 256 _ hc) //.
  rewrite (un1n (bat _m (to_uint _a)) 4 (2 * to_uint v_i{hr} + 1) (to_uint v_i{hr}) 4); 1..4: (done || smt()).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  by apply (upinvS _ _ _ _ _ _ (2 * to_uint v_i{hr} + 1)); 1,2,4: smt(); 2: rewrite st_sub.
auto => /> &hr hr ha hd hs; split; first by apply upinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
have [h1 h2] := upinv_end _ _ _ _ _ _ _ h _; 1: by move: hi; rewrite ltc 1,2:/# /#.
by split => // k h3 h4; apply h1.
qed.
