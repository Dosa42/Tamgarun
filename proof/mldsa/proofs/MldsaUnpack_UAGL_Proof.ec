(*
UAGL ─ MldsaUnpack_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaUnpack_UAGL_Proof.ec ◇
║  kapsam ─ 29871 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  051bed797e61c8504655c293a1636cf7731989ec977896fab09550ae55f0ef7105ea67148215f75e9224bb42e7cec1f9308dc3a75ae1b82e8940101e0a785705
║
║  54b49289a3a618e52d1bf3f627dea6be3458d5a5c11afcaf0b7d9ae17f275a1ca4d450bb2a149836ee71edee2b5f29cb9dd51e92ae4de75c22ac8ea3cd5cb946
║  4dbec42b6304a5fa763c8100d35e52b8dc2077b18351f6f0ba5403156b946c96a134ebd787afb5182a84174b50a65904e097620ffb27321e12f63f8980b43010
║  e8823186c506be0d21070dd86fc091111ea16c3b5436c796942ed0e0dcaf994e720bd197de2938afee58e3a3e9c8dc2e29be319f627d965d2ad2ba400a6daf64
║  10210db11b84cfa7ad939fad9bb5ec4eb2a5a5d4f8eeb4e842e44d25f256f958ec747ca72c59f54dc2d0390e15ea0d09343cdc6cc295c755ae7a628ff8f7ccb5
║  d67ee63b185c71b6e4d3b9cd8312ce32aa74a07f4d805bb099d8f5615aed34a73882b5c4df12f44c6e21e3c0dc9ba79e8d51235da54a7bde8d758046900e3f59
║  857b08139fcdc0ec7018e60f141e69da6eaa736c113aa367204ca158fcb7c7cfd81d95c12dd7c67a72133f42948168bc06e881f73588d2e5ae82d520f791fcb8
║  e2183a8539dd919c2f01c43b11c77cbe02a57a88b63782ee80ffafd56dd6a2694ebb083af38bed6d7ef57613befcc1201217513ed454cebf99656fd034cae627
║  da606fc963abafc7311061b7782ade6d7a30a5b9c40d9b1cfcfc0a446a47819f1591eb6535ae88ba94eafd9cddad261925470795c6d3c74b0582496e4ffc5025
║  4e77d9a134d10c327bcba4ddcfb609523a788c0ca802a77084ef4dca32e23783c89edf42dfe29b33a3ad6e01dad522facebab06bab062e08c221a110d5e9482e
║  2fe26f2dc3bb39edd2cf131c32f4767ba29e28d248bae30af4d97b2c6b840cc53630710e023f30fe14c4a8b3b47083289ecee91ad7ad20efd9067e81f07cf8de
║  706494e9a423fdd01eb3084558a2f2c4adbd738837adf450405d4b784abfb4cecdeb6145d775995541aaffb7e4fc7ac589cba54edb05a69d47e034a950cfb671
║  597f8be71a9306e7e8971b7feb0bf4dd41de7836325910fdbb006ef7595eda518f435885d65d4c784bd2dd3732c4ccb6667ab67fbeb8c556188b7f320f008fe7
║  7501b4d87596e8c620dff96780397a50c40739025dfecc83665f318d213f4dfc53a891c069d44aebf5024ba90e7df8e4bcf1970e07ad404bdb9a5e31b3873dcf
║  aeef5ca22d21050747ec7fe8c5eacbace24a5cf7be2a8a928d54347cae578c7ba031c9964e2362b4e91efdff153cdd6f65e11afc569c0c48a2f715553039cc1c
║  b193bbcc7cc2965731cf39266cb48dac8c53ea6baabc933c3b78ac400d9fa1af7058674b8eab61ce420bd296b88a8f1e2e992f6a5265b67980dab2a881ae5084
║  668c225fbcbbfa146454709708ffc36719f5d36608ea731eb3b7257cd0de770a32329b5265565f5c1c678581cf6beb95cf42a71444c024b901f714cdc4313b94
║  5f21abd99f270f9389ee30048e459cd3e4b40f0c3e71aecce0e1f75358b23fb010a617b15b9c290b452703b8dc8832243b676b4b9fadf6bd40d6c97e89613e88
║  4947b0740351fac0e0249b7e98e32a4053113d90fec489c0d5c0fb9f7ed168bcdf69dd8e8eaeabfa7ddeaea67d344c682d87e53c773cd81514acf4a7b7c066d1
║  35352d719d3017a879970fbc63ce7542ff413ca720684bdba476368f3a73f4ca66ddae31ba04ee272a7abb57f6605710b4ce3f58724759eaa75643b91cd700ee
║  88bc2bb12b9754b5f03d569a244e2ac742509045410dbae8eadb732759364c8e2c8cab11dd60a04179a65f68d721c857d7ffa5e77b759c558f0f56fcd1239cca
║  9198174c0b445f71f167a61c47412084501f2a653e258d87a8903876e68a41a39c66bb8be8e3eba429bd9048fb47c28d01b00bef59010ab929e711fa87285bc1
║  687416c5fe111771ec2a84652a3d531de7698eadd3fc51cfe0cdf1a118471623c1e309743cc2303ae7f506835f10504fa7bda60c0b1a0fc1a37c15ad3c5e69d7
║  6f2e75b8e7e11d974d747faa06d52fc67b8ca94c6467a35fda8fcb8fe4ce2400dbfdbdd19e95fe792449bccdf17643879d8f21b88671511354dbe1b7705c0f30
║  efa296d8c49bd786cb8cc825a16d45c0df44e4d19c7013fd740f53fd1116e1f46de2f9e516a62e1d49f081b2b22c58ff25e0f1d984c3cbc8157c08a561177fda
║  ac30b36b30d9d635e87f362c4d55f2159cc3087cc55afb647c64dbe9b1ca587d93377ef00854164865babe1ec65bbf4907e40082071270be2a1d9431394c3482
║  289e959c9f9621b213b956953cba896c464ffea8a909d92bf5bc64195ce6f65dbbea95c58380be1cbbf66003df3c801247c9dea6c7f414cbd963bd7bc0f04388
║  704e9201215bc918aeab9d2de08ae995962326fdff77d7198a28c69f3e967cb1651b21b7c66dad4f6ad27ad1c927f492a328d3d0fc726e1b6932fcde6b7691c3
║  12272ab70c72865d3a8025952a3f032c80d6a87736fa6140ec8b39e46bf30ded931ae0bb7c73f18ab3b5a1e15ff8583ce3ac65a9ea731b23d7a73d3d73d35235
║  20306e8dffc667fe29e00fe8ea4fa315c329581c77a42155bb943631e2ff0b1f7647448755862cb2ba805b55bd183e6c96929ba1d0ac07737c14397acc7631e4
║  cc5a76594895b29c28045599bf3e550ebb1092d4141f9cd6e130acbf25e4f20cad0ff08e01acbdc87897eeb7e6dfb940f1b08b8fb745c315cdb361215d2bfcd2
║  56046f75e35974f39ab89d750db140da4b53215f9c2ece12c5ec96d13d2ef6f5985217edef81ecaa75e34b1cc103f7f75cd7a052621849b6bad88862884f6595
║  beeddec1fad117b2b274ec6aab0a9be6554f78d8bacad87aa0b8acf96d5aa447df2a51f05716d39684549f1fc4a9c37ea6338e567b722da8a89c1042398b20e6
║  4844e22ba4cefeec487ed6ce483dc465b1b0ff6ca692c42754a4cd1504c0a008e92a65c230f4e3a23e8b6a90f7b174300bf89befa4d546c46b06bc31a71ebc17
║  41f5d67804ea0d6d01fdd6ef9d49c29a0e0ee83e3140eaf309839954699014206a61196d2e9c3f07b710a76587dcb5a5db1cdcad65f833a5c5d5dc93f108c5e5
║  addb4f508d38b65d09d19f98043b2c60a59dda52caaa225e1177e6584915d5d79d77915c7c5f4e010981d1c3477012b2feec1d8c6f0da0c9df42ee2d1a6c2c20
║  85caaa5d1c6d2f009e479125d164656d3387abf0c1358d2d922cd9c7b8173a13c3e9f2fdfc1843310a001b00e2421842eb5bf726ab0ecc50bc4b2d5bcf9bf938
║  02952396406b0156fd9f865c767e2f78776fe3cb79a9c3fed23cbe069f724556d8d95383eeb69f85c14dea15e4ffeeb4fb071ba3b8bd0e6bf523b3a025af6292
║  133ed922d7a9394e3b972486bfbba8de55bb3e1935b4992239ffd91fd5d61cbf92b0646e17bb9af1fda6e0d77b67425ff3d70bf2cb09ce51be92518e25850ba2
║  fdf2f874c49e1687ed33b7e6ff0a0f449c65fd575f17be7497adae95de4aa24574bab6242b4daaf872a18c13a64cd443d3d9021c4be9bf37d2b96c8e6597d6e3
║  5f90f3b029ee510616e64a6edc848c95011f67e8cbd6fd837642c872fe1a7f407d0938a7ba0639e0ad1ef611806bb67b6c82dc8ad85d34f65dc56b9caf8867d8
║  c8062b248538b08b6d8fe40a1e6c5651dcfba1db222735cebac6f597e9aee2366365c158723c4e532c3c018c8fc8c4c7f8d7764b8449341a4bed8bddabf3ea7b
║  e303fb78f6f5e43dabc03582c43df29e06f08f5196441ff223549523c4c355ba2ca56a7d4e116c631e682e0e12f614b1e4230e70ac4bd04f5dc87c9b5d5e9931
║  71f6a3991ac4a6728f3396f9e4450f0b685501108d97a133f4a8b41d6a0525245e9a6d1e975eda29e66db11c36573941415549fe353411f55f8d6f27b818d953
║  a5c0e62aeb133a4a986b405e8e93b745f3794728ca6ed0a2b868f61be8e02fee313722fee3f0dbe1469663a1c255f8bd40882856230405d36aa34c0640a57ed1
║  4b6343eb2a438fd98e89af6fa1880d86d589c16ff20a99935f6dc0737e97e792825bd6a1adffbff719b6410b0a7b883f07ec673ac56b5e76f460fff73fe6a8b1
║  08425ae38421fbc552fd8425ed185214284f32125b84a4eba4a72fd612cf76823d877bb9d6c8a91db0abc576744741e490f5073e65d70b02f35170552c7c35c1
║  115fe06c227601b5f56ba228eb98b4dba885023dfd36bf110b516d50ede6c88254b387193e8c5f609ee9d2568ec4ff8690ee2dd89ca5c1b12b35cbbf45413adc
║  709c7f5c7eba2c32024ca288c59faded18410c4a682d97ce8b0ebdf0175694f6042b6f518720ebb5409659ac214f1c820c9ba085ba01bebadce8ed78c3125d1e
║  16b503c7182ecddc44d27c499795ffca9d36b19ec8ff632cf62bc40c55d4ae6e4de25cbc9154a02e53f9f138f799ae7fe176f81a50dec0c65afaba99aff50c38
║  014fe5add3de35f50bba3f3a6b555d57bff5299387a8cd95bff293a73147f53507cf7c11dcc332b244333ed2ed359770058b684f4d69dc986db9d14cf809bf8c
║  715e7f10f92172b170fb16de0f6de3878f54000b27580ad9ba89da027e6e0fa6962c78606a3d3755b1f138589b07d762af43a3484c50c7d1bbf531193ffcbd60
║  04d36d2589b7ddc552d9d59be74dc51b7e90cace4db534a656ba741bcfbb57e57a59a3b12a54a4b89a9ea361a6ce238b3d5de641304453fc990296c8842ed6b7
║  a51c253b49531913d17b0f869d68c035247951a904af21468c322c8f57ea4abf2089c3e8dbb506c922c1dc05650838b4f9dba00ee3fde6306b5efa93be6cf10e
║  5077cecfaa5ed6c334186891af585a5f21edd9c748557860ebc6196da854792a42d9040131f84ea28ac9276b55aad26fe375d6ba0e1ece5deddb8fd895729e4e
║  da2dc0f288b0e008e359418ff7cddcbd41cb33c5e7e5daffb7e555aea304f03cbd16fd1bd752ea52b44392f3d19ca330225d049d7fd32f2ba4ec2d7a03e1e3f6
║  85ce10408616c3c0b67ecf7dc9f104c408f2b2c6bf89def71010918beb3b9599603d43cbeff404e4b7898bdc9dc670351a3255b71680eecad7b93bf0966f9305
║  093d59cfae695af169c7b68d96590ff3b4636161c657a29463de4ba6cced30bbc8f62c52e61ed882687c2de275c7921b1a3b0a42c62d4e49746a82780d89fd2a
║  cabcebc00833e6327cb4be85fed7c9984a099856ce8fecfe0f35e25f30f190298d7d7f9836d75eda9f02a2b275419797117bbe7e5804a4e694f1c5958e2a82b5
║  6f157e99c3047b1bd7500b2f364f82408dad9fe36451a161b8f93aa517199720f0437f12c5aaefcecd9d6bcce046383ccf158cfa4e8251b00909a4760afe6cea
║  8fd920e512f8c5127212ca20c5407a26462130859e191d7e76409ce881f137efdbb1ef4a8fadbd7f111a61d93d31579df55661ee3e292858ff6096cda978d562
║  333e3b9cd3b281e12728cc2a71954fd8fe149918435bcbade2deedecf2407f847ab4663700a38645fd794f4acc0cbf5998ffbf69cf9cffbee6374f326bbae4c3
║  6edee90da75233ba742fce9f09701d5556b4df80c9a750a8857b126a65dfafb51325456a38abcd776e3756009c158bee08a75f5296425eb99a8bad18c3582d82
║  a7acebc44ddb7db38380c25ccfb89c78d5599b549745100fddf6a77c66900a999e054696c2416093af6fa9f8c98a123f0df947730bd6536e4897e1659921fe1f
║  84c0c74596679780f05fa347a4ee274465cc81636f732c53c911d85c5b63118d6c2121a2e498469390d2917304ad82e43f6f48a5747aebfbebc9ff4d055b184b
║  94fcf16a3eb69939447d85ae5df33316cfc61847369fcbc54cab1ae28e8e2da1802af7a1806f72ee96cd27bd7c19ef8e5c8e6a45045d8fb9bdfaea005435cfca
║  ef38e0aba2942d2af2a7a0cb0068d121e878fea432e475ba1bcfa60e75ae95f761f60ae865c59a0e72e7aa3c51958324941f55c70872c5921a737fe8c837f3ce
║  0a8121313d66aea513ee757a8301089635c9ccc2ae257d1a299c414a676f0435a108f81624372b21c6a0435458b5744c02be95ccb100ffe68a41600b2899dd43
║  d492e2e7cec111ccde727e46c1449fea18059a7b693baaff041712639b8fa4bf7747b16dfc547637a0cd4c33ecfd15b4d0b2fca7483f1cd600071c906ad466e1
║  f87cb3a1b144a2112f48a9e89e666a1e5cdbbaebbcc7f2899b3ffd977f1ec7da71e084acf676430257be9e5b65dcb0e2b4f34c28d770f9fc4537f94cd64c901e
║  c84285da77319395eb64543dd572af5139a40f0d87be10638f8a417f87fce073ead5ba90e077c8a674737537d459a85479119b57a545eebc9d89ac7b3e1f7b0e
║  77c11e78e89c7206d5da5a948975d64ad4c7dd516bdbf100c9d70d31b7c96700cf78a2c1c0fd3639d640e5cc324b23c3342c56dc9f34f487a43da052cbb38603
║  04b0c5eef3ff18244aa4cafd1c536f9fb5fc0465778a8ea4c4cae80b23275a748ba4aeb9f437385a626e8c969fd51a55636d708ea0afb0bdc5e9fc4a8ec5de00
║  0000000000000000000000060c121b252e3b3f
╚═══ 1 ═══╝
*)
