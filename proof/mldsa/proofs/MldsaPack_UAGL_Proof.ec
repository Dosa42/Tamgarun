(*
UAGL ─ MldsaPack_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Bit packing of polynomials in ML-DSA-87 and ML-DSA-65: the loops of
   polyt1_pack, polyt0_pack, polyeta_pack, polyz_pack and polyw1_pack.

   cst          the bit stream of the values v 0, v 1, ... with d bits each
   sby          byte j of a bit stream
   uval         value i of d bits in a byte sequence
   by0 .. by3   the byte expressions of the source, one to four coefficients
   pkinv        loop invariant: bytes 0..n-1 of r written, the rest of memory
                unchanged
   *_pack_h     r[0..32d-1] = sby (cst d v), v = the coefficients or B minus
                the coefficients; memory outside r unchanged; indices inside
                the arrays                                                    *)
require import AllCore IntDiv List StdOrder BitEncoding.
(*---*) import IntOrder BS2Int BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof.
require import MldsaPoly_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Streams                                                                    *)

op sby (s : int -> bool) (j : int) : W8.t = W8.init (fun b => s (8 * j + b)).
op cst (d : int) (v : int -> int) (j : int) : bool = ibit (v (j %/ d)) (j %% d).
op uval (f : int -> W8.t) (d i : int) : int = bs2int (mkseq (fun j => bbit f (d * i + j)) d).

op vrng (d : int) (v : int -> int) = forall k, 0 <= k < 256 => 0 <= v k < 2 ^ d.

lemma cstE d v k b : 0 < d => 0 <= b < d => cst d v (d * k + b) = ibit (v k) b.
proof.
move=> hd hb; rewrite /cst (mulzC d k) divzMDl 1:/# (divz_small b) 1:/#.
by rewrite modzMDl (modz_small b) /#.
qed.

(* coefficient k alone, and coefficient k appended to an accumulator          *)
lemma acb_c d v k : 0 < d <= 32 => vrng d v => 0 <= k < 256 =>
  acb (cst d v) (W64.of_int (v k)) (d * k) d.
proof.
move=> hd hv hk b; case: (0 <= b < 64) => hb; last by rewrite W64.get_out 1:/# /#.
rewrite (of_int_bit (v k) d) //; 1: smt(); 1: by apply hv.
case: (b < d) => hbd /=; [by rewrite cstE /# | smt()].
qed.

lemma acb_n d v acc p n k (J : W64.t) :
  0 < d <= 32 => vrng d v => 0 <= k < 256 => acb (cst d v) acc p n =>
  0 <= n <= 32 => p + n = d * k => to_uint J = n =>
  acb (cst d v) (u_or acc (u_shl (W64.of_int (v k)) J)) p (n + d).
proof.
move=> hd hv hk h hn hp hJ; apply acb_or => //; 1..4: smt().
+ by apply hv.
by move=> b hb; rewrite hp cstE /#.
qed.

lemma acb_t8 s acc p n : acb s acc p n => 8 <= n => u_trunc8 acc = W8.init (fun b => s (p + b)).
proof. by move=> h hn; apply W8.wordP => b hb; rewrite trunc8_bit // W8.initiE //= h /#. qed.

lemma sbyE s p j : p = 8 * j => W8.init (fun b => s (p + b)) = sby s j.
proof. by move=> ->. qed.

(* the byte expressions of the source                                         *)
lemma by0 d v k j : 8 <= d <= 32 => vrng d v => 0 <= k < 256 => d * k = 8 * j =>
  u_trunc8 (u_and (W64.of_int (v k)) (W64.of_int 255)) = sby (cst d v) j.
proof.
move=> hd hv hk hj; have h := acb_c d v k _ hv hk; 1: smt().
by rewrite (acb_byte _ _ _ _ h) 1:/#; apply (sbyE (cst d v) (d * k) j hj).
qed.

lemma byn d v acc p n j : acb (cst d v) acc p n => 8 <= n => p = 8 * j =>
  u_trunc8 (u_and acc (W64.of_int 255)) = sby (cst d v) j.
proof. by move=> h hn hj; rewrite (acb_byte _ _ _ _ h) //; apply (sbyE (cst d v) p j hj). qed.

lemma by1 d v k x j : 0 <= x < d => d <= 32 => 8 <= d - x => vrng d v => 0 <= k < 256 =>
  d * k + x = 8 * j =>
  u_trunc8 (u_and (u_shr (W64.of_int (v k)) (W64.of_int x)) (W64.of_int 255)) = sby (cst d v) j.
proof.
move=> hx hd hd8 hv hk hj; have h := acb_c d v k _ hv hk; 1: smt().
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
by rewrite (acb_byte _ _ _ _ h1) 1:/#; apply (sbyE (cst d v) (d * k + x) j hj).
qed.

lemma by2 d v k k1 x y j : 0 <= x < d => d <= 32 => y = d - x => 8 <= y + d => vrng d v =>
  0 <= k => k1 = k + 1 => k1 < 256 => d * k + x = 8 * j =>
  u_trunc8 (u_and (u_or (u_shr (W64.of_int (v k)) (W64.of_int x))
                        (u_shl (W64.of_int (v k1)) (W64.of_int y))) (W64.of_int 255))
  = sby (cst d v) j.
proof.
move=> hx hd -> hd8 hv hk -> hk1 hj; have h := acb_c d v k _ hv _; 1,2: smt().
have h1 := acb_shr _ _ (W64.of_int x) _ _ x h _ _ _; 1,2: smt(); 1: by rewrite to_uint_small /#.
have h2 := acb_n d v _ _ _ (k + 1) (W64.of_int (d - x)) _ hv _ h1 _ _ _; 1..4: smt(); 1: by rewrite to_uint_small /#.
by rewrite (acb_byte _ _ _ _ h2) 1:/#; apply (sbyE (cst d v) (d * k + x) j hj).
qed.

lemma acb2 d v k k1 (J1 : W64.t) : 0 < d <= 8 => vrng d v => 0 <= k => k1 = k + 1 => k1 < 256 => to_uint J1 = d =>
  acb (cst d v) (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) J1)) (d * k) (d + d).
proof.
move=> hd hv hk -> hk1 h1; have h := acb_c d v k _ hv _; 1,2: smt().
by apply (acb_n d v _ _ _ (k + 1) J1 _ hv _ h); smt().
qed.

lemma by2w d v k k1 j : 4 <= d <= 8 => vrng d v => 0 <= k => k1 = k + 1 => k1 < 256 => d * k = 8 * j =>
  u_trunc8 (u_and (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) (W64.of_int d))) (W64.of_int 255))
  = sby (cst d v) j.
proof.
move=> hd hv hk hk1 hk2 hj; have h := acb2 d v k k1 (W64.of_int d) _ hv hk hk1 hk2 _; 1: smt(); 1: by rewrite to_uint_small /#.
by apply (byn _ _ _ _ _ _ h) => // /#.
qed.

(* four bits per coefficient, without the mask                                *)
lemma by2x v k k1 j : vrng 4 v => 0 <= k => k1 = k + 1 => k1 < 256 => 4 * k = 8 * j =>
  u_trunc8 (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) (W64.of_int 4))) = sby (cst 4 v) j.
proof.
move=> hv hk hk1 hk2 hj; have h := acb2 4 v k k1 (W64.of_int 4) _ hv hk hk1 hk2 _ => //.
by rewrite (acb_t8 _ _ _ _ h) //; apply (sbyE (cst 4 v) (4 * k) j hj).
qed.

(* the three bytes of eight 3-bit values                                      *)
lemma by3_0 v k k1 k2 j : vrng 3 v => 0 <= k => k1 = k + 1 => k2 = k + 2 => k2 < 256 => 3 * k = 8 * j =>
  u_trunc8 (u_and (u_or (u_or (W64.of_int (v k)) (u_shl (W64.of_int (v k1)) (W64.of_int 3)))
                        (u_shl (W64.of_int (v k2)) (W64.of_int 6))) (W64.of_int 255)) = sby (cst 3 v) j.
proof.
move=> hv hk -> -> hk2 hj; have h := acb2 3 v k (k + 1) (W64.of_int 3) _ hv hk _ _ _ => //; 1: smt().
have h2 := acb_n 3 v _ _ _ (k + 2) (W64.of_int 6) _ hv _ h _ _ _ => //; 1,2: smt().
by apply (byn _ _ _ _ _ _ h2).
qed.

lemma by3_1 v k k1 k2 k3 j :
  vrng 3 v => 0 <= k => k1 = k + 1 => k2 = k + 2 => k3 = k + 3 => k3 < 256 => 3 * k + 2 = 8 * j =>
  u_trunc8 (u_and (u_or (u_or (u_or (u_shr (W64.of_int (v k)) (W64.of_int 2)) (u_shl (W64.of_int (v k1)) (W64.of_int 1)))
                              (u_shl (W64.of_int (v k2)) (W64.of_int 4)))
                        (u_shl (W64.of_int (v k3)) (W64.of_int 7))) (W64.of_int 255)) = sby (cst 3 v) j.
proof.
move=> hv hk -> -> -> hk3 hj; have h := acb_c 3 v k _ hv _; 1,2: smt().
have h0 := acb_shr _ _ (W64.of_int 2) _ _ 2 h _ _ _ => //.
have h1 := acb_n 3 v _ _ _ (k + 1) (W64.of_int 1) _ hv _ h0 _ _ _ => //; 1,2: smt().
have h2 := acb_n 3 v _ _ _ (k + 2) (W64.of_int 4) _ hv _ h1 _ _ _ => //; 1,2: smt().
have h3 := acb_n 3 v _ _ _ (k + 3) (W64.of_int 7) _ hv _ h2 _ _ _ => //; 1,2: smt().
by apply (byn _ _ _ _ _ _ h3).
qed.

lemma by3_2 v k k1 k2 j : vrng 3 v => 0 <= k => k1 = k + 1 => k2 = k + 2 => k2 < 256 => 3 * k + 1 = 8 * j =>
  u_trunc8 (u_and (u_or (u_or (u_shr (W64.of_int (v k)) (W64.of_int 1)) (u_shl (W64.of_int (v k1)) (W64.of_int 2)))
                        (u_shl (W64.of_int (v k2)) (W64.of_int 5))) (W64.of_int 255)) = sby (cst 3 v) j.
proof.
move=> hv hk -> -> hk2 hj; have h := acb_c 3 v k _ hv _; 1,2: smt().
have h0 := acb_shr _ _ (W64.of_int 1) _ _ 1 h _ _ _ => //.
have h1 := acb_n 3 v _ _ _ (k + 1) (W64.of_int 2) _ hv _ h0 _ _ _ => //; 1,2: smt().
have h2 := acb_n 3 v _ _ _ (k + 2) (W64.of_int 5) _ hv _ h1 _ _ _ => //; 1,2: smt().
by apply (byn _ _ _ _ _ _ h2).
qed.

(* ------------------------------------------------------------------------- *)
(* Output bytes in memory: r[0..n-1] written, the rest of memory unchanged    *)

op [opaque] pkinv (s : int -> bool) (N r : int) (m0 m : global_mem_t) (n : int) =
  frameN m0 m r N /\ forall j, 0 <= j < n => bat m r j = sby s j.

lemma pkinv0 s N r m0 : pkinv s N r m0 m0 0.
proof. by rewrite /pkinv; split => // /#. qed.

lemma pkinvS s N r m0 m n n1 w :
  n1 = n + 1 => 0 <= n < N => w = sby s n => pkinv s N r m0 m n =>
  pkinv s N r m0 (storeW8 m (r + n) w) n1.
proof.
rewrite /pkinv => -> hn -> -[hf h]; split; first by apply frameN_store8.
by move=> j hj; rewrite bat_store; case: (j = n) => [->> // | ne]; apply h; smt().
qed.

lemma pkinv_cf s N r m0 m n a j :
  pkinv s N r m0 m n => disjN r N a 1024 => 0 <= j < 256 => loadW32 m (a + 4 * j) = cf m0 a j.
proof. by rewrite /pkinv => -[hf _] hd hj; rewrite -/(cf m a j) !cf_coefs // (coefs_frameN _ _ _ _ _ hf). qed.

op bytes (m : global_mem_t) (p n : int) : W8.t list = mkseq (bat m p) n.

lemma pkinv_end s N r m0 m n : pkinv s N r m0 m n => N <= n =>
  bytes m r N = mkseq (sby s) N /\ frameN m0 m r N.
proof. by rewrite /pkinv => -[hf h] hn; split => //; apply eq_in_mkseq => j hj; apply h; smt(). qed.

(* the words n * i + t, 0 <= t < n, as indices and in addresses               *)
lemma ixw n (i : W64.t) L : 0 < n <= 13 => n * to_uint i + n <= L => L <= 1024 =>
  forall t, 0 <= t < n =>
  to_uint (u_add (u_mul (W64.of_int n) i) (W64.of_int t)) = n * to_uint i + t.
proof.
move=> hn hL hL2 t ht; have h0 := W64.to_uint_cmp i.
have e := mulc n i _ _ _; 1..3: smt().
by rewrite uaddc 1,2:/# e.
qed.

lemma adr8 (r x : W64.t) (n k : int) :
  to_uint r + n <= 18446744073709551616 => to_uint x = k => 0 <= k < n => u_addr8 r x = to_uint r + k.
proof. by move=> h <- hk; rewrite addr8 /#. qed.

lemma adr8i n (r i : W64.t) L : 0 < n <= 13 => n * to_uint i + n <= L => L <= 1024 =>
  to_uint r + L <= 18446744073709551616 => forall t, 0 <= t < n =>
  u_addr8 r (u_add (u_mul (W64.of_int n) i) (W64.of_int t)) = to_uint r + (n * to_uint i + t).
proof.
move=> hn hL hL2 hr t ht; have h0 := W64.to_uint_cmp i.
by have e := ixw n i L hn hL hL2 t ht; rewrite addr8 ?e // /#.
qed.

lemma adr32i n (a i : W64.t) : 0 < n <= 13 => n * to_uint i + n <= 256 => okp a =>
  forall t, 0 <= t < n =>
  u_addr32 a (u_add (u_mul (W64.of_int n) i) (W64.of_int t)) = to_uint a + 4 * (n * to_uint i + t).
proof.
rewrite /okp => hn hL ha t ht; have h0 := W64.to_uint_cmp i.
by have e := ixw n i 256 hn hL _ t ht => //; rewrite addr32 ?e // /#.
qed.

(* coefficient j as an integer, and its reads in the packing loops            *)
op vc (m : global_mem_t) (a j : int) : int = W32.to_sint (cf m a j).

lemma pk_rd n s N r m0 m k (a i : W64.t) :
  pkinv s N r m0 m k => disjN r N (to_uint a) 1024 => okp a =>
  0 < n <= 13 => n * to_uint i + n <= 256 => forall t, 0 <= t < n =>
  u_sext32 (loadW32 m (u_addr32 a (u_add (u_mul (W64.of_int n) i) (W64.of_int t))))
  = W64.of_int (vc m0 (to_uint a) (n * to_uint i + t)).
proof.
move=> h hd ha hn hL t ht; have h0 := W64.to_uint_cmp i.
by rewrite (adr32i n a i hn hL ha t ht) (pkinv_cf _ _ _ _ _ _ _ _ h hd) /#.
qed.

lemma pk_rd0 n s N r m0 m k (a i : W64.t) :
  pkinv s N r m0 m k => disjN r N (to_uint a) 1024 => okp a =>
  0 < n <= 13 => n * to_uint i + n <= 256 =>
  u_sext32 (loadW32 m (u_addr32 a (u_mul (W64.of_int n) i))) = W64.of_int (vc m0 (to_uint a) (n * to_uint i)).
proof.
move=> h hd ha hn hL; have := pk_rd n _ _ _ _ _ _ _ _ h hd ha hn hL 0 _; 1: smt().
by rewrite /u_add /=.
qed.

(* B - x, masked to d bits                                                    *)
op bv (B : int) (v : int -> int) (k : int) : int = B - v k.

lemma bvE d B msk v k : 0 < d <= 32 => msk = 2 ^ d - 1 => vrng d (bv B v) => 0 <= k < 256 =>
  u_and (u_sub (W64.of_int B) (W64.of_int (v k))) (W64.of_int msk) = W64.of_int (bv B v k).
proof.
move=> hd -> hv hk; have := hv k hk; rewrite /bv => hb.
have /= h32 := ler_weexpn2l 2 _ d 32 _ => //; 1: smt().
by rewrite /u_sub W64.of_intS' and_of 1,2:/# pmod_small.
qed.

lemma bvE0 B v k : u_sub (W64.of_int B) (W64.of_int (v k)) = W64.of_int (bv B v k).
proof. by rewrite /u_sub W64.of_intS'. qed.

hoare polyt1_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
    vrng 10 (vc _m (to_uint _a)) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 320 = mkseq (sby (cst 10 (vc _m (to_uint _a)))) 320 /\
        frameN _m Glob.mem (to_uint _r) 320 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
       vrng 10 (vc _m (to_uint _a)) /\ UGhost.safe /\ 0 <= to_uint v_i <= 64 /\
       pkinv (cst 10 (vc _m (to_uint _a))) 320 (to_uint _r) _m Glob.mem (5 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 4 * to_uint v_i{hr} + 4 <= 256 by smt().
  have hb: 5 * to_uint v_i{hr} + 5 <= 320 by smt().
  rewrite !(pk_rd 4 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 5 _ _ 320 _ hb _ hr) //.
  rewrite !(ixw 5 _ 320 _ hb) // !(ixw 4 _ 256 _ hc) //.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (vc _m (to_uint _a)) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (5 * i + 4)); 1,2: smt(); 1: by apply (by1 10 v (4 * i + 3) 2); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 3)); 1,2: smt(); 1: by apply (by2 10 v (4 * i + 2) (4 * i + 3) 4 6); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 2)); 1,2: smt(); 1: by apply (by2 10 v (4 * i + 1) (4 * i + 2) 6 4); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 1)); 1,2: smt(); 1: by apply (by2 10 v (4 * i + 0) (4 * i + 1) 8 2); smt().
  by apply (pkinvS _ _ _ _ _ (5 * i + 0)); 1,2: smt(); 1: by apply (by0 10 v (4 * i + 0)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyt0_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt0_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
    vrng 13 (bv 4096 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 416 = mkseq (sby (cst 13 (bv 4096 (vc _m (to_uint _a))))) 416 /\
        frameN _m Glob.mem (to_uint _r) 416 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
       vrng 13 (bv 4096 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       pkinv (cst 13 (bv 4096 (vc _m (to_uint _a)))) 416 (to_uint _r) _m Glob.mem (13 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
  have hb: 13 * to_uint v_i{hr} + 13 <= 416 by smt().
  rewrite !(pk_rd 8 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 13 _ _ 416 _ hb _ hr) //.
  rewrite !(ixw 13 _ 416 _ hb) // !(ixw 8 _ 256 _ hc) //.
  rewrite !(bvE 13 4096 8191 _ _ _ _ hv) // 1..8:/#.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 4096 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (13 * i + 12)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 7) 5); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 11)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 6) (8 * i + 7) 10 3); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 10)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 6) 2); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 9)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 5) (8 * i + 6) 7 6); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 8)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 4) (8 * i + 5) 12 1); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 7)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 4) 4); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 6)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 3) (8 * i + 4) 9 4); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 5)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 3) 1); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 4)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 2) (8 * i + 3) 6 7); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 3)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 1) (8 * i + 2) 11 2); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 2)); 1,2: smt(); 1: by apply (by1 13 v (8 * i + 1) 3); smt().
  apply (pkinvS _ _ _ _ _ (13 * i + 1)); 1,2: smt(); 1: by apply (by2 13 v (8 * i + 0) (8 * i + 1) 8 5); smt().
  by apply (pkinvS _ _ _ _ _ (13 * i + 0)); 1,2: smt(); 1: by apply (by0 13 v (8 * i + 0)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyz_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyz_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 640 (to_uint _a) 1024 /\
    vrng 20 (bv 524288 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 640 = mkseq (sby (cst 20 (bv 524288 (vc _m (to_uint _a))))) 640 /\
        frameN _m Glob.mem (to_uint _r) 640 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 640 <= 18446744073709551616 /\ disjN (to_uint _r) 640 (to_uint _a) 1024 /\
       vrng 20 (bv 524288 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       pkinv (cst 20 (bv 524288 (vc _m (to_uint _a)))) 640 (to_uint _r) _m Glob.mem (5 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  have hb: 5 * to_uint v_i{hr} + 5 <= 640 by smt().
  rewrite !(pk_rd 2 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 5 _ _ 640 _ hb _ hr) //.
  rewrite !(ixw 5 _ 640 _ hb) // !(ixw 2 _ 256 _ hc) //.
  rewrite !(bvE 20 524288 1048575 _ _ _ _ hv) // 1..2:/#.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 524288 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (5 * i + 4)); 1,2: smt(); 1: by apply (by1 20 v (2 * i + 1) 12); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 3)); 1,2: smt(); 1: by apply (by1 20 v (2 * i + 1) 4); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 2)); 1,2: smt(); 1: by apply (by2 20 v (2 * i + 0) (2 * i + 1) 16 4); smt().
  apply (pkinvS _ _ _ _ _ (5 * i + 1)); 1,2: smt(); 1: by apply (by1 20 v (2 * i + 0) 8); smt().
  by apply (pkinvS _ _ _ _ _ (5 * i + 0)); 1,2: smt(); 1: by apply (by0 20 v (2 * i + 0)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyeta_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyeta_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 96 (to_uint _a) 1024 /\
    vrng 3 (bv 2 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 96 = mkseq (sby (cst 3 (bv 2 (vc _m (to_uint _a))))) 96 /\
        frameN _m Glob.mem (to_uint _r) 96 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 96 (to_uint _a) 1024 /\
       vrng 3 (bv 2 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 32 /\
       pkinv (cst 3 (bv 2 (vc _m (to_uint _a)))) 96 (to_uint _r) _m Glob.mem (3 * to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 8 * to_uint v_i{hr} + 8 <= 256 by smt().
  have hb: 3 * to_uint v_i{hr} + 3 <= 96 by smt().
  rewrite !(pk_rd 8 _ _ _ _ _ _ _ _ h hd ha _ hc) // !(adr8i 3 _ _ 96 _ hb _ hr) //.
  rewrite !(ixw 3 _ 96 _ hb) // !(ixw 8 _ 256 _ hc) //.
  rewrite !(bvE 3 2 7 _ _ _ _ hv) // 1..8:/#.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 2 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  apply (pkinvS _ _ _ _ _ (3 * i + 2)); 1,2: smt(); 1: by apply (by3_2 v (8 * i + 5) (8 * i + 6) (8 * i + 7)); smt().
  apply (pkinvS _ _ _ _ _ (3 * i + 1)); 1,2: smt(); 1: by apply (by3_1 v (8 * i + 2) (8 * i + 3) (8 * i + 4) (8 * i + 5)); smt().
  by apply (pkinvS _ _ _ _ _ (3 * i + 0)); 1,2: smt(); 1: by apply (by3_0 v (8 * i + 0) (8 * i + 1) (8 * i + 2)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyeta_pack_65_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyeta_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
    vrng 4 (bv 4 (vc _m (to_uint _a))) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 128 = mkseq (sby (cst 4 (bv 4 (vc _m (to_uint _a))))) 128 /\
        frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
       vrng 4 (bv 4 (vc _m (to_uint _a))) /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       pkinv (cst 4 (bv 4 (vc _m (to_uint _a)))) 128 (to_uint _r) _m Glob.mem (to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  rewrite (pk_rd 2 _ _ _ _ _ _ _ _ h hd ha _ hc 1) // (pk_rd0 2 _ _ _ _ _ _ _ _ h hd ha _ hc) //.
  have e8: u_addr8 _r v_i{hr} = to_uint _r + to_uint v_i{hr} by apply (adr8 _ _ 128); smt().
  have e2: to_uint (u_mul (W64.of_int 2) v_i{hr}) = 2 * to_uint v_i{hr} by apply mulc; smt().
  rewrite e8 e2 (ixw 2 _ 256 _ hc _ 1) // !(bvE0 4 (vc _m (to_uint _a))).
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (bv 4 (vc _m (to_uint _a))) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  by apply (pkinvS _ _ _ _ _ i); 1,2: smt(); 1: by apply (by2x v (2 * i) (2 * i + 1)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

hoare polyw1_pack_h (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyw1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
    vrng 4 (vc _m (to_uint _a)) /\ UGhost.safe
    ==> bytes Glob.mem (to_uint _r) 128 = mkseq (sby (cst 4 (vc _m (to_uint _a)))) 128 /\
        frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ okp _a /\
       to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
       vrng 4 (vc _m (to_uint _a)) /\ UGhost.safe /\ 0 <= to_uint v_i <= 128 /\
       pkinv (cst 4 (vc _m (to_uint _a))) 128 (to_uint _r) _m Glob.mem (to_uint v_i)).
- auto => /> &hr ha hr hd hv hs hi0 hi1 h; rewrite ltc 1,2:/# => hn.
  have hc: 2 * to_uint v_i{hr} + 2 <= 256 by smt().
  rewrite !(pk_rd 2 _ _ _ _ _ _ _ _ h hd ha _ hc) //.
  have e8: u_addr8 _r v_i{hr} = to_uint _r + to_uint v_i{hr} by apply (adr8 _ _ 128); smt().
  rewrite e8 !(ixw 2 _ 256 _ hc) //.
  have [_ [_ [-> _]]] := cnt v_i{hr} _; 1: smt().
  split; first by smt().
  split; first by smt().
  move: hv h; move: (vc _m (to_uint _a)) (to_uint v_i{hr}) hn hi0 => v i hn hi0 hv h.
  by apply (pkinvS _ _ _ _ _ i); 1,2: smt(); 1: by apply (by2w 4 v (2 * i + 0) (2 * i + 1)); smt().
auto => /> &hr ha hr hd hv hs; split; first by apply pkinv0.
move=> m safe i hi hs' hi0 hi1 h; have [_ [rlt _]] := cnt i _; 1: smt().
by apply (pkinv_end _ _ _ _ _ _ h); move: hi; rewrite ltc 1,2:/# /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPack_UAGL_Proof.ec ◇
║  kapsam ─ 24777 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fc3c30feb8aaecb967b3d391f7c7ca9da2f18312516bddcd27d3a495f686194e4088593a1df159fd7f9bb6bb88f3eb91f96116d54c5c2b0b2187492d4e989009
║
║  344bbd3d6c2cc45b7e0c55c77856a3494e9f5b09891e215a46df1bb40a0b0b2704ad59bb7a3692ac02ea9be59319466cde58aee2dd4b07c70dfa29c7954b2af2
║  85a9a958aa8bb12891864ea84caeeae257e57d6c29e939fbf9010e63ef8dd6a6d04830baea8ef5f5566d2ee2a6e0c229b6f03d8b43073a030ee7fbe101d3224b
║  d8436c83f0e2f353960161b23fda8b9dd9716f0958b5b5a9e273ad575af10be3fa9f50dde0b287becea80bd121142bad379262ff7067bb10bef0e2f63f0653f6
║  94d021b27d361c983fd191f8760de66ff784b2365a8f5336171e5f4e8409cf7e779cace08d35d0f8d5b1eb03e8558b74383f919271bde60fa94b95091b540b95
║  43a5c330ea19c798238a8f023187f7241e48b0864710d7aafeaf26a0da18e59526c0880dbceeba748dd23b4291e1f003c1e43f902305c547b4c01c8634269f0c
║  c1fe2c93d29ac5ac2fccf47d01be7277e45ec291451f6ca4b27694067953d4f005045d86e0b3585056cfd1b669782e7867b57987e24e8a0e5add4eb87368f20e
║  464eb4bd55b8107f4a35f1d43df55652dfc4edecb68041980697e543eb88b60c20e0be132c32b1e50485b1594d32901bff3665c0290d04658e8c02c322762914
║  16381fb190cfcfe7cc0492eb0a9c55cf4ecec23f63b85b47bd22ffe502bfd24578b9aa90e5bc3afca185762ce4fb776f4ae89986218ddb56652895f87b666388
║  fc437a7c759027050d39d5322b81314b505c958fb36ff1c64b62420c9b83efb34d0f15145c54ee4550aba63edaf9ae370517b30ee8699c9edeb3cdef11e86e63
║  fbd243fd220e4700e84c278a2074dfcb1d53f58cb4485694bdc7a193803e4239378d1ebb61d14c406de667ffc3d285af407e0142bddca87399784e01f27ef573
║  00e23a6919f1a5e878bbfcf9d99f364e6c904a8c3c245111ff4235b3192e684a380f0b8463dea047bcad1f9bc37f8cc31812888b6ac24b51bb00e9f83cdc732e
║  a58dd7b53d37fa4f5f0676e6496c0949bc6b4c4044df664c4a590d1de7690bb97e32db7174ee354aac94b385816f42a65f54c68b532fd585cf78bd7bc0d0b655
║  8bb2bb84ee5301ff39ab2a0ed845730c01a938264fb74fb4983d2f83d82e758ccc87c108e2f2b9ff2ad5273cf7b396ac7293fd3c890854dce2507f5926b9a69b
║  31e2b515ec26aa23e0c842575327149a9def5ac084778c3051dabbf1cc6792d090055cbb15ce4427017af48be4a94a99f77dfc6a587e8a33661b8c7c25fda648
║  d7cf7d746ffdaffcac6a134bae5c33a758b806bd97326e56b5c4640d9b8e008c02ddc830a7ffe9b2cd105a2e89ecc98b0b4b19f10debaaa9fb693692565be8f0
║  6df11e73947a039ff5393ddf75cfd36f00730034baff51f6dc4e1a3d4734c0218d47bd96b35d72d2fa62f4ce94599203125f25980a958caf93795054058fe21f
║  a2a2f4769dcd9fc1bd97edbd3f9d17020d579bb0cb91ee406a7da40b21a88f8cd9c211f5c5c4fc828644f2f72b85fd7f37d2bdd0862c38753f5d1a69b490c53d
║  0d3404aafcba5bee7588721a6707b890307a8f1fdb595547c8252a3c06fd9e947229187e0ec984e36a1b2076e5195070845e31eb8ca28e800179138db5ea6a42
║  fb79108ccd406285c22e16d9e224f7c54ba16cdd2d2bbb38397f31b0e6b20625199799720174abb5aa018d9acbcd154ae2250036de5c281a9568825f15ec9888
║  6aaffa50ad8a433982e328539f6d7a3d0380f181cc5c4f81d8a6bf8b9327408ed519a594d192f573d5805a79c4fc440faeee29d96fe773605801dc00d67caeba
║  5fcad659b289a9c05f12e218881b231bcefc8dfe5d521e9f135270cb9ccb11318778503696cac3198c829c5698544f7d31af1805f9310e74394e3ec01c00f163
║  8d61fe1750e024f902a22e2442d9be3d3a1496a9e61e2caa8afe6aaf9c21d8087f67871666aba62111aef8a6b5505c3ee6acbcd631e2c665251bc34035ac6e87
║  af9253e10c5b4c70d4ddff63764a4e826bdac8afea052e14d84e582a027f63d47be7a0e0726bc2e7a7d1f3f27c985a32b848d07690a10d1a1f0781168909a599
║  36b34ae5e4afd905bca6601bf055a5f7ee4aa1c8ec34972e270c6bdae689576811a28eb88137b4a56c760017739af02c2a5571e1408feaae190adf96d0cba653
║  587f049197ce2751c4b10c19de849892b2435773fd7cb15315d466adda4d5272d3bd6b4c753361840c0bf370ea3c425399669048817dc9d28a6ea4b678ecff53
║  d4c639d0ffb019ae96a41fa1a7b34292cbdc2ceefc7c2910e668d623c1c7fd1aa8c090d9a2b62ac88da66f66298db10eba9bfb97b77803b8de950b2d73320a02
║  838a11a8a044ff651c18ff27fddf7e47cdac6df0a171a28f63014c0e46b6d9bfa55144d07e6215c68a8ceff461721c10e54b75957187439fcfd1baa1589759cc
║  e6dd50ab7f8663134a24b6e226d8de35fa1f373176fd665d3723754f5e242403dfb59b06dae398bf581f5b0eb5a7f67a8c0c8606b9b8bcc037bf36dde342e4ea
║  75581c18b131cfc75a1042bb0f9a591d0ade957faa6d78bb946910be76ae90186fafc7757bc7a99e2f510cc152e163601771057008cf41230ea71d9dd849a4c3
║  466a27b99b8c65413b22ca1557b750770391e2f3d3f2f0c2fa9b3a7847df96b7651a253d33e14e5f9492c9bc96a753cb73d3db1763dc0d3adb07115e6af09202
║  a0b447c00cc910b29c986f73874032a6a2d1c93e9e85f2fe3f2f98c67f20c47a5d57201e90bf6fed14aec27327adddd126d9ba2cb597edcb7bd3c2ee9cd4d0a6
║  108b31d2722c920938b4eebbcd8116856f3e38c56f9511bd8380442d595b5353d81f6b0c5fd3d4c35cc30efd32967ec5a0146a8cf3d740e7e0d9234ec58d5e21
║  19c3ea1357ddb1641c3093c19f21260d9584dedb042a8909a790de737a3e54876d651bbb2e0e0b6a189b8ec3c9c94af586fb86275a6dd55e9a4cc89581bff28b
║  97efba7279e922092f2aaddd9719d00dd17e02dbe093ec4341458433e68f1d9f4f44ba5fe10cd28e6ff2fbb6a2d2286a685e522374b93100e23b18b2ff2d40da
║  2635e10ad27ee9e289a7e9a460ad34d75c2a06aeec14c87bb06e9dbb97b3ac330ca0b4cb2ad1a467f90c772a199e76392f6eccca472c44a9e98a7e734531aeb0
║  3124b6321c0454a198bedaa6a02b5ef9027fb34e9fa81b35d949dc77ff9a1198577bfc412a90f9988f361b90d8430394dc1782cfc405ea27b297df51755de906
║  790f2b5c08817de13330ed81c4c4a775d6a5a16ee831f24ebe2763f3dc8b56ea6e9b5aa3026e9d38a5e3741ecc054651e669f0d7463e8f8abe885ce30dc61e35
║  60f780abdc46740d2c5dceeba0a144915d0ddea88f64c19e6ac5ab4ddb8871df74abbc0eaa080be63339588e241be668244b8818fc48e38b7ab586aea7f3baa8
║  a6c438ca4ec3b1aac65defae36903e36180e65c2311a59d3c53201ea5d634123d14306356aba794793382b2b9dcc3835a751d0840adde0568dba0d28e16836ee
║  eef68ddf0ebc117ef088b8608fc50adc0089decc507e1ffd5b8712415f20002964d96bcfd99d20729f8b0a001ebe4033527beeab101502d79453a8c9f6f0d324
║  db701e92a117bc96a3515c79d0bc16a9335cd8ea34c66276514320a879ecc953b158f2c20ac45601181d1f2d86a607c47b1e082d338aa5b1cd4c88f867c364bb
║  88ba569cd91990a7a29b9f52ef5a23398d882b86cd51226620cd66816ce996dfe1c33e9640589c227f82cf3867bc7564ceb73b20c24e9336101684fd16ac2ced
║  ba27227cbb66b4a22b0d1a98f86865101089efebbe338f6a27c253ae121295281913dca22f6d2b48500066f2e20fb333f5cff28a4e97dc90b83e2aeb20b047d3
║  e483eaea0810783ffcb813f0a4964fa0979e5d6aeeac257c58ec7b18304ddc2f7674a3a631e3b23317c07119d0d11f8059d9eb2c36f8fdd1810f18ced4e0a5be
║  f32b99ed038c83ea955563fd7cd0e0a0a03d7c05f052b8ec4a5dac6a93b7c6258548ec2bb939e5edf2fda0f15c7e4ade67710c8ca39400b48385f821a4bac164
║  ef1d89eb48b6f8de48a8b049fbc9f735af47fa24af9d1b404e8c392f3b27b220657810a6498e5ed4b32ba7c2efb5fab7252178788996f7e3d93c6d710b74e915
║  ace6c3578d5ed97671f54f46ef0ddd1010aeea85fb265c20540d26e317ec39c1df16a2e069cfdbebf4d6a644300df51dde91c3c563aa6305c47d0bc834444818
║  6739fe191b9cc10cb88f56ed81d518621b670640a8c0188fd1c992f0c3ff8ee51d06a14d2299bb10b674ff548bc908ae502add5c2421264e51a71f2e9573674e
║  a53539c7fbea36e004c54aaf7bf57b64845a12b2385ee7a33a6cfec508349b88fea0139d154e96a4e5f25019d9574eb7e7ef6c2f54906b0097f451dafdd9f785
║  aa3a6e75e2c9c20c732479f4df5e4af24ff58ab346c0fc5451f759151863edee63246dd3ef07a57412c2859e759963b01aeb9fb5e82e206afc890a83cc3d153a
║  088524531bbe1f5c6eaf4ee0534aa5169a6e018e18ffcf0e9e538b65b31259f7117637741ba986c5b221e0aacdb3b8cb3382852ea4b429e9f3423ed6d357561b
║  fcab0f74c6d5f05d57cad953ffb52bb63f812f9387e6f92fed6d83f8c66926a3ddaa830bd40be5bbd3ff5127871fa7af1a56d80e2710f15e9f415b4d5b09c240
║  fbce2dc4238577706883eb30daf42b9fee15b1f121b9d09a318d371c03bc33e78796a6882f3b8c3f52a7e66d5d2fd85eb2fee9e3de45581a04f4e7ce4374f2eb
║  dc5e1e5ca3810b5ff4ee0fe621f7db1a8855530c27073b5178e63e984ad46d377bf4ae239c7e7aaf46c2764a633a7e87e2de009afdd3489a294811921dd79fba
║  943d9cce605c5b72128b9b9c635b9743218c66154261062c9b431ba8e19d5e9d575f1f4c3e435072974f586f56778a28d6adc707c6a33017e509977ef342022b
║  5bc7e434b377b7a572e7c7a9a59f0188f46d6fdca0d54f3b28c9fdbba5ed950270cfb6baeb9eac70b8f1c9cbdeeb3a21b8ef5093a016316cefb50dd5d6871cc5
║  de24bca2263f22b1a7c99f1911da301bf9231aa8940aa7ec6a14f23a746635678c3a9ee6c0cea746790429af33dbd701cd9aaedaa714cbd30d3beeef5fc4edc0
║  9142c2e18778ffe09adbf57777199d4e1536f8bc95ac7110534649be3990f0b33020dd222bf0b473bbf8ca160eb7d6a99ef7099190e528caec6e1c2e48c53610
║  acb8ef3927600c0e79cf1e6f4de7c64e9e942267fb9da1f217a487e23449721f77e938517d6555bebc0895456575c1ac9d79e4e81b711d11232679f4668a7231
║  116f56279e3c83508498daa0099217178d5f0e333c832016149e73979c7bf65c192f10f99ec0199882c44d377e65fa3f9179793ad3a66248c7773d284edc8271
║  f8a3aabf3b9756fcd69c8b2acf4f1a7e9bb23869d37decfa8503d25fa5bff086fb8f5f3c1b88efac4f9045e26af6c8e336d6b26b0e9255f79a7f533357c20e34
║  e362c5531b375fe05657c440594a11490630d3b297b60822d0a8de92561e3ee2af11dc51d00a7c3b39ec04e887532beb8bb86da6f64ec5888998b0910d05723f
║  89466efd8c924a59d63761901c9a7e1c06f65e8a0fad0475d126d5d275b4bb9522575fb4cd3bd4344504f276dbb47a542cc19f5f68d1dfd71e27fb3044fc857b
║  29e01c00e3c84608394c4b54fe5b810a2ec074b2dbc5c8d0b5f71a96fa768d6ad2da8fbeea8e15602739b6e72330dcc635e094bbff8e506f75c65fbfec4e2755
║  8c845214240a4b42b6160da510a3d8c74d2a9552a90dd2583d3743f9d23d4041f9dbad9d5b353f70d0f9d99ee21917a67359b91be799486e93110198c9aefb18
║  50f6e30ef1ef66b4d3afee210ea3182687362f368ccf2f2cd7f044219d67dae40c9d13d44adb795af5a845270b60235bdbcd83554db55449a3b2c5ea5c412d37
║  1669de53a72813e529f01d3686f40b91b67a0b7d336660c5efac9f62ca09a774cf282e28c59c5458bc0cab91c886ad2438d546002b5065cd9aedbf41748b12e1
║  f735669b93aa9d243ca7461b65e1cc7010440053c97594ab324247bf9c290a9d50071f4efea9e998f018aca61a5406cf87dd275a4bbace7c7708aa8d44407990
║  66b6b29ee0d2580ce21eb2f4a797d857dd83e1df1e6638a4e86f37e6a7e360a5c409cbd1f1bee73cf319c4c59b0e8cde021df699daf5befc2d2e74aa70f68eaa
║  400722e10a2bd071b2e637db00a4b9d1df26d90f778dc7d41fc3d8b20eafd031279d86382d862e8a2bca75526667a8dfde2f371d80f61c1bd90af24af6cfb6bf
║  e4a147b1344afb8a7089c8e261b87d061e0ca05681197108d143265503990c608800c4de1859c4a71bf8d533f456321ec3c17d404dea8813bc934775abb229b6
║  2964a0afb9dfeafafb196f86a3b0cfeb01203fc9df181c4048676972c4f9176f91969ab2beedf112395074798fa5bdc4d9353d87a8bec3c5dce6000000000000
║  00000000000000000000000910151e2731393a
╚═══ 1 ═══╝
*)
