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
