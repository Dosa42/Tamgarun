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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  519c8e7e39861e3c83779c3a4f3a207341376b5e85cf3643902bf25ebf7faf988a249bcd091272d46008c7dc76a2f4674a71d605f5908c97a39e9e3616802a08
║
║  769d266c2947d4d3261aabc541ebf31a0f26810d52887fe32101a8bd3538d8e8f4805062fe31ee8a72583b92bf586d57cd2eb91725c8f19bb2c345d92a51ea1d
║  4d97f6260a0f1f1402ddffe16a80b62347b1953efc6b12090587e2b087ea8307b8636464154717c2f0f9b7f6081c9d788cc9c386afb35396ed1bd3fbcb06f3a3
║  90ed090a53a15c8b6b2121a3c65cc9fedcb7752b6e83f9adf992da98c43244371ce89076c9048c04c05fbd7ab750845259c46e53c9db8d4a7343faec40b08479
║  f82f0266ced37f3e314afb76352ab5b3d9ed410f1fc8e1b10ec15a52c8484c6c5afc8c73ef6bf60ab92ff72b5060fbebf350982ad400524761b1e8fae4adbef1
║  7ac6bdbbf4dea43b9b08a58f0179a9072ef02dea7a61c3280834fde459a2801afb8fdeae8f95d2462003d38ba90039adb6d351b2d6613abbff7661f8bd918b49
║  9bd3e2ed7fa8b40139d0b47aaee3d14cdd722d94962984eb1397d04619ff70deea70556abc1a3e8837a39d944db065ddab957e74a94a9172dda13fe55d9c78d6
║  f459ecc594e3a7f4a608c3333c9abf6cb30ce5317ee7eae0b7bc8f2c6f2decf15cb26da3efafc6b3be22352af899d99fd99bd8835f63f38e5a20b977bb44e233
║  51092f4cf60235173011509753f45994e7ec1b646a2ec0a2872bec0efc91932069b5c07ac5be2f787d3f21dc80a953c573b0fca0634bdf3ce5ea7c9c18c29936
║  207d547226d05f7cecdde98dc0ecaa10d35d0c5e260fa10b045826ee9341761780772c2dbf246b16167d8e14c55a8115f612210b3261a822283d9d7756ba0d3c
║  4d524b10e0c5d9cb2f90afff2571094fa4bac02e677bf7c5d167446cc8f4016a59224db38e43d67863f0f473a28bad8f62a436e0494b104e01a9bddaa49da643
║  286a27ba6d470a58916cf389b694124af9bbe7911a17a5efcd82e0ea4c301903e4e5ab006b4ccb4f15aca924465c5ab21b79adfe2e1bcea90ce066345cb3df12
║  0ecf7986a6f6b15e61c6056b123fb2d376a3af06094ae1303cd1e1d4142c4c02523d821761c86f050f00fa78dec1594d5e75906827ecf522f0b319bd5ef62f9e
║  7c058c98d2ece62188e40a0b0e829e85e36a19e9a12585501729e6f6f518b2e14db6d96e0bc9a562c4ef7038b616809aef4c4d21e81a41060aee0b7869270782
║  3b62bd1515cf41c59e6179ae0ff96827dda316bb8bad9221e42f17d287559b0fab0eff1b7961b3dde475b98c83f909201c1084d6cda58385a1c22504a07a604b
║  df2a440ed7585b2387828a2a3b7cfaf7b383c2a94a21f7395fa3cd6b7d09c6f64dca5d14729fb29c799a4c77061e455ed099e83dab71eaefc073ac02468d8c13
║  5617a52ed616cbea98d49a199762c071a9b2bf8be19c8ade8d761634a63fddda72cb3e13b0dbdbf42fdadcadad8e6dd45e38e7c7893a9d59216c463ba6656d21
║  3d9e6d89e03d83c175579d82e41fd65bbf6c8633d33edd259aff506d359db0dc8f6e6329d2d54738bb12c947a5a07b244ccfd5cdd188bd387d2d47aa4c1baaea
║  25f53f6b3583519e9739dadd533c7e476c878fa31300e9b06150e6d0a3ef1e08e08129f0e4eb05118e4e816486031af1d898e3c7e87602db843925f4fd28f3d5
║  3a6415060088367668a2a3197b0620a9030a71f91147d4e7ed2ea5766d7cb4ab7af6792474e725a2616398afd412621adb190a5f801722fb6632d4a6b8bfe9c6
║  3b4c4f1951db6d4eaeded7b3179b3dd8cebeb2035a14b303bd5d9d8f8ead1c67f236df9b6c8a046603cb3bc25e0e04bd5d61402e8553ce08d297a23104151856
║  25d4c73a868e1dbfcfb3cc6ee0a846824d4183ae74339f9e258d40d84298e1865e5357b5e262720ede988566d0281a6fd5136e8525d08855e1dd6b5bd31f82ef
║  85d228442c3ea6f70ab5f7a3291e82e7522c2abfdc36818716937d4c3b3d20f0e3323cf144dd5c71051a17572e56ad0cb014af5238bd3ed1130fd633a1a6a467
║  fbd0ab82a403ac63e0b1f2a2a85e69ddc33cefc38a89635bca3992c247fcce2e478c8b03c0881a8b12d79cf3c0e42e2aee538afcc92cc7e2ed3c94c9b386f45d
║  adec1698528aed417e75a713ea785128094a3aa3d0da44d06d98aaba0ea9b4c2f8b9dc1455fd76ab13e4b50236d5927d5e40ce04ca2d1794382a0e9a3a675eb0
║  ab4ee6dfca4541fe73864b17f74f3a3014db488a7a8e3b54c36dbbe4aa2fd9e690c5490e8a2c6b76d5fbaa789602f655f249025000f37d804e62df8a9ce52760
║  fb9a12de471d7a5d849fc0bd2a1b9ecc0bcaf02c2ab362fbe9187f4732eb5bd48b8874b6e5087eee6176cc7f2e71bb2f5ab344774905e6953ea082940daf0466
║  df32bb01d756dc7eaa99b1c4b5cc81aca7c16bc349e2005ee7771025553333f0e4c5ecd2df7b8da1a5758a95b6a966a9a3b6c73336e3306ec4d165247696d9da
║  5beed2207283079ac1132b46b00ef586567aeb66daf589854083ec9857d41245ec6b346e1199c0e617ef4de4007c5b4cd3ad0982ed04da4df75ac170df049584
║  6c1e983167422d9618be4f59bb8958bfda1453a9422c6f8c00f0300fae2945001f42d0a525a5eb3b72bdaebd790aa8b8b7d6957e57de1020937a6fc356b45d32
║  10f7a72d5a21a8ace87023f87e9cc94aced75f0a5437063a28fcd7d5968d1c219138b60ea7d925eca129d01e0dd51968f7a733a17a8f67e8df5e23352d2a1126
║  47e6b6b5dd8d16bd2f97bf43f2ea31d77eb8e6e422cb435d5f265f1218ba252b9a858e1716756d81f9ef2ef761ad9c15ece2b30845fc81e074b11b3fad016d0c
║  f4805fca180a45de98a6886ac4246fca2fd981df98089ad25bd72ff094de62534e9362580a986e2cbb524bcf889f5611d473f4095d5ec85471d10ff9b75488bf
║  c9fc17ac7739745f3c085acb37871e933157ef836346f56e3d7e9cf3b2cf76063eb20004b390d8c62bb82ea268447030d22feb204033c6bd45eeb19c716fb275
║  1cbf8ebb311d99c171130681fa989a0f9218f138578bfaef342cc651d48924dc005f4cae94a7c0f73f46eafea0302695717a32b229232544b4708d7b04a6577c
║  c6d1008789fa44f1a8f068088a398c5678d7176ee8f50685a7c6115021a943b5495b3cd9127681710d699082ecc1c22269b5ba1660c790f41013491af8f51007
║  fe9435a26b74938d513f841b56c23b5a54c4e50152ef3658bb3cb63ca1147a2275c9dd77bc5699a5edf41c5f109251b243c42ad3572b331d6319ee2911a4584a
║  95d3e42d7bfa8711860b313bcb2908f844c779881621e2e6fad3933e9637a7be5f69c862ec464c8cfce7357ebcd08228e988436eb074ccc696b6cdd097d2d6f8
║  e5d2ab5a91842d61dce3dbcb17d74d239921f6af3253d8d23f422503253812cdd3c009f9a4cf2f1e1409030ce568e97f33749d11d91d2bcab8e71cbd55aa54b7
║  4f5483432f6536744ced11fdb7d1dd072388f09956b017069c6b1d46c0e593bd05e67b276ea2007668676dae5cc9614e4c896442ab94509536e5d23834bb9be0
║  f67c0db3b1860b7e20265cf1e4276d63f15a9dccdb95203c85f3c9bb695b2941b8689c491fe1f067daf53b6468621bb84aebb80835c662d7b49f59c420a5b58e
║  ba7a5fa8ba4b6ce2738ff8f451e4aacd3da38901e74569d7ec1f1d9d8cd0a9a2cbbf229f97beae2df5550cfdb0ecf21874cec2d986cebb1d24fa8bdb727d4925
║  9414dc55eda8bf3e87cbb96147a93d3b909d4b8502424ba179397b3a6efe71b3061a157ab4cc7e5ed73f2642910cea331d31d4afddf5bcea777cb3672bd94541
║  e9c684e611e8fdabe93fdafe18e1de63ed82f506dcef951d27ef981d3778f7c3a971aebdad28a3e56ea07503964daec2699cc79c3452b5cce907061c9a4e1ecf
║  19729374099ed61f406a4e7e63601a71ec9f61e086447971817e0ffd8853ea50d25313cb82d248213262fbe62d3eccb777279fce77acbfb1bc2b9f031db2b821
║  7e3043ccf528a7032503d46281cd456d862a33b94af55f92da3ca6d5998666a9f39fc0c96c137a7ae21e722c6377b0d758077340797f260454417d399cc6cbd5
║  bbe93d91c8ea80a2d59a20a6b0db58981edb77093904c4195f0dd1001563fac23da6ff8597f6518261088361eeda3215348c314e8fce4647c09be0e13415fa8b
║  9442a835df5ef1d6309c8ad4c01d931eb8e037ae109bfea92c1b58ad75467ddc82ed6363510986531e3cd1fd84826b83f630c8272506419561c51912593aff33
║  8f190aa6c3f13ab3a0f299b2578b781715799d5e2fcc6f3329c92bcc8a3059eaaf1bcc2a81a5b5861825ca3e889da6534af34e26f35e98ea4c3d8626399f6b8b
║  9133f247478e5f787e840d4b873be6d563cf9ec7a494f76391939f61c882f11957b0777056531afa1b53d37bd60a167bf3b0940e4487b6252c90a38aed11552f
║  c4c75e98fc9c3749a805e92ab5f6b2a543737bd3b63fece92b8dfa50009afbd93f9a0e92476fe395abbd9b285dffb1ef815803a4151f2ca5d68f5a1c2b6128a9
║  fc440468c57435ece63f755deafc72d9b7e509f77a2366569f40608686808d47df59842ea0cfb019e519289037070612d5d1062e07e96f8796636bdc34941909
║  c460f232f27babfa988b33cdf2a8759194e5ac0db4edc1f83443fd1c66a6906bbd2d37df0eff178ae5b5636d42556080392d21708d4e9d5759695f25a54a3bce
║  8f96ace9406417cce6182f34a3ca98d6edff8553df23f8bc809c2b93abb1d7f9c2d5e26a28d9e3106a2a9913160b9ec1cd3223c2034ae22e81e2655cc73a3468
║  6f52a61dc2becac3bad21e7564685169941e7ff6a448500a38c1da16925693c9981699218546a37aec9be448da2688d4e77ef6850c9707bc56b066aadc19856d
║  e358f8c9886aae7586991ee3480e8c3058f294876ade6b8e6063abaf8d4ea5c65b5095e8a9b6c093586646bd84ae5bb53a85f18fc5ef6104ac816349e2fa6332
║  61d55153714ea96463ca1e3151c68230082111240857262865af81f9cc30fe939412a54a5e6ddc1c9f9c06b9adbf032456cb76b4e4be4a16aef1127b645129b6
║  03d1fecb467fff62f4f40896b8d8ac08f35f31c2ecef84fd3644e02a243d4978ed38882bde193d8bf175d59b627555cd2ddc72ce1c5f9e6788c3308bbc27e45a
║  779b62543c9b27ca36d3dbbe778f72a0391f9adbc41392b82a16ce8726e298d278ab364cabd4322e6c6fd4336ab5946b33cc597081097d3c27e0bf343c5ba20d
║  36407a9ebe7585014b8cca233137cf4583c7ccd0428261870dff460dfd75dce9838326192028fb61f4eab3a499ba5c7af3e185b30079cc8d27a6e619f4fdbfd2
║  b3b9ac52a1581c1b5d42ab06ce6bab4c84c339bb6842f47a98799fe5d75971a8572fae70e9de76a5b4e66c39e8f660635717e97c135c25764db912d1887b62b4
║  136193a77b30c4746da8e4b9f28f56d94ea0f515dd018a4e92658b8d45f1a15cdf9fcafd01a4d6c8d2e2ec3879e3658db5677eb966ab86067d2c700c9222344e
║  44d4f46a9779f4398a1705b2018942d2f982eb416e0acc5222f057185f801f16bc6b6321a100d8d5365d19fb6ba89764d0ddd47c77def22ba96628d9fd3d000c
║  05fe4e935a492e775f5940685289c219198c968adf063c067c212912d510fcffbc17163fc956b19332e17b1746c4977638f8ea4bf0120c4b5c90109cd18e3c9c
║  a846753d5cb0248e89d3d8baa455541239c2a619537ae4df2d7e8a2cc827ce86e86fa3f8aa0ad41f89f165667c884f14ce3f080c510a58e1bc9829ef3e64d6a6
║  e958921de87094a8ca46cbfc19111af1c20add986a4bc1c9daf1c8284d7433c4e8cab7e0ee5eab9bf91971b1f916a5d7c07e03c176fa775c634899306bc56e78
║  179ddd7d50edfec0bbcbd5371182074744e5a7889b881538f4e53eb9634d6cb558e8486cd73d6da67f525fac0d2e6a7bafc10a8a1365d2267a1220ef4cf4e254
║  9e4378405944868259f216ba0a5cd5b9be6fc5e72b176399b7ec0781fde1ed8ee55c6be6081378403f4219c56b3a6b5dbaa850a95e1314b97ef57cb0ef36a304
║  e704480f614417afb675f9f4b486832d459983f5d85a8a43a3238ea92efcb96cb08412299b6e62615cc1fe108fe159483291f9665b6d5a4c138c8f93f650f886
║  75583dd6f3c4813af0d813bd573279073028ec5d11b863d29551a37e0692463845238b5c642925a0ec3105475b45adc1209ba16670bc34a1f6d8c3a3aec2f95a
║  b49d319f3ab730b1a238455f407a873c590c14073116dbfe4a8730fdd6bafef97843b510c672424bde31bf599289f0ef2e94bddc268e629892fc4fbda8ea33e9
║  290cbf92632300fb0bbf08479d306577062a119cc3f4b0cc1fbc9fc96a24aa70b8224aa6c51d4870283d017305579990016a62bdf45b085bf92aef810a0f25dc
║  222a39434a738898012947535d7792bac3e4ed0c5b5e677982cfd71f4e57aabbc7d8f8fc156b6f7fced534bec2c508464775848e95b6b8fc1888cfd0ea000000
║  000000000000000000000008131b242a2e383d
╚═══ 1 ═══╝
*)
