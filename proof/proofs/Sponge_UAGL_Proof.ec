(*
UAGL ─ Sponge_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* Keccak sponge, SHAKE128, SHAKE256, SHA3-256, SHA3-512 (model USponge)
   against the byte-level specification of FIPS 202 (CryptoSpecs/Keccak1600_Spec.ec). *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
require import BitEncoding.
(*---*) import BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array25 WArray200.
from CryptoSpecs require import FIPS202_SHA3_Spec Keccak1600_Spec.
require import EclibExtra JWordList.
require import UAGL_Sem UAGL_Lib Keccakf1600_UAGL Sponge_UAGL Keccakf1600_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* load64_le, store64_le                                                      *)

lemma load64_bit m p b :
  0 <= b < 64 => (loadW64 m p).[b] = bbit (bat m p) b.
proof.
move=> hb; rewrite /bbit /bat -loadW64_bits8 1:/# W8u8.bits8E W8.initiE 1:/# /=.
by congr; smt().
qed.

lemma acb_load64 m p (r : W64.t) : acb (bbit (bat m p)) r 0 64 => r = loadW64 m p.
proof. by move=> h; apply W64.wordP => b hb; rewrite load64_bit // h hb. qed.

hoare load64_le_h (_p : W64.t) (_m : global_mem_t) :
  USponge.f_load64_le :
    v_src = _p /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= W64.modulus
    ==>
    res = loadW64 _m (to_uint _p) /\ Glob.mem = _m /\ UGhost.safe.
proof.
proc.
while (v_src = _p /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= 18446744073709551616 /\
       to_uint v_i <= 8 /\ acb (bbit (bat _m (to_uint _p))) v_r 0 (8 * to_uint v_i)); last first.
+ auto => /> &hr hs hp; split; first by apply acb0.
  move=> safe i r hn _ hi h; have e: to_uint i = 8 by move: hn; rewrite ltc //; smt().
  by apply acb_load64; move: h; rewrite e.
auto => /> &hr hs hp hi h hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}.
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
have em: to_uint (u_mul v_i{hr} (W64.of_int 8)) = 8 * to_uint v_i{hr}.
+ by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
rewrite ei addr8 1:/#; split; first by smt().
split; first by smt().
have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + 8 by ring.
by apply (bb_push (bat _m (to_uint _p)) _ _ _ _ (to_uint v_i{hr})) => //; smt().
qed.

lemma byte_of (u : W64.t) (J : W64.t) (i : int) :
  0 <= i < 8 => to_uint J = 8 * i =>
  u_trunc8 (u_and (u_shr u J) (W64.of_int 255)) = u \bits8 i.
proof.
move=> hi hJ; have h: acb (fun b => u.[b]) u 0 64 by move=> b /=; smt(W64.get_out).
have h2 := acb_shr _ _ _ _ _ _ h _ _ hJ; 1,2: smt().
rewrite (acb_byte _ _ _ _ h2) 1:/# W8u8.bits8E; apply W8.init_ext => b hb /=.
by congr; ring.
qed.

hoare store64_le_h (_p _u : W64.t) (_m : global_mem_t) :
  USponge.f_store64_le :
    v_dst = _p /\ v_u = _u /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= W64.modulus
    ==>
    Glob.mem = storeW64 _m (to_uint _p) _u /\ UGhost.safe.
proof.
proc.
while (v_dst = _p /\ v_u = _u /\ UGhost.safe /\ to_uint _p + 8 <= 18446744073709551616 /\
       to_uint v_i <= 8 /\
       (forall x, Glob.mem.[x] = if to_uint _p <= x < to_uint _p + to_uint v_i
                                 then _u \bits8 (x - to_uint _p) else _m.[x])); last first.
+ auto => /> &hr hs hp; split; first by smt().
  move=> mem safe i hn _ hi h; have e: to_uint i = 8 by move: hn; rewrite ltc //; smt().
  by apply mem_eq_ext => x; rewrite h get_sto64 e.
auto => /> &hr hs hp hi h hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp _p.
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
have em: to_uint (u_mul v_i{hr} (W64.of_int 8)) = 8 * to_uint v_i{hr}.
+ by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
rewrite ei addr8 1:/# (byte_of _ _ (to_uint v_i{hr})) 1:/# 1:em //.
split; first by smt().
split; first by smt().
by move=> x; rewrite storeW8E get_setE h; smt().
qed.

lemma load64_le_ll : islossless USponge.f_load64_le.
proof.
proc; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

lemma store64_le_ll : islossless USponge.f_store64_le.
proof.
proc; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The state as 200 bytes                                                     *)

op stb (A : state) (i : int) : W8.t = (stbytes A).[i].

lemma stbE (A : state) i : 0 <= i < 200 => stb A i = A.[i %/ 8] \bits8 (i %% 8).
proof. by move=> hi; rewrite /stb WArray200.initiE. qed.

lemma stb_inj (A B : state) : (forall i, 0 <= i < 200 => stb A i = stb B i) => A = B.
proof. by move=> h; apply stbytes_inj; apply WArray200.tP => i hi; apply h. qed.

lemma lanes_byte m p i : 0 <= i < 200 => stb (lanes_at m p) i = m.[p + i].
proof.
move=> hi; rewrite stbE // /lanes_at Array25.initiE 1:/# /= loadW64_bits8 1:/# /loadW8.
by congr; smt().
qed.

lemma lanes_ext m m' p :
  (forall x, p <= x < p + 200 => m'.[x] = m.[x]) => lanes_at m' p = lanes_at m p.
proof. by move=> h; apply stb_inj => i hi; rewrite !lanes_byte // h /#. qed.

lemma stb_absorb (A : state) (l : W8.t list) i :
  0 <= i < 200 => stb (stateabsorb A l) i = stb A i `^` nth W8.zero l i.
proof.
move=> hi; rewrite /stb /stateabsorb stbytes_addstate WArray200.map2iE //; congr.
by rewrite -bytes2stbytesP stwordsK WArray200.get_of_list.
qed.

(* ------------------------------------------------------------------------- *)
(* One block                                                                  *)

op [opaque] rate_ok (r : int) = 0 < r <= 200 /\ r %% 8 = 0.

lemma rateP r : rate_ok r => 8 <= r <= 200 /\ r %% 8 = 0.
proof. by rewrite /rate_ok /#. qed.

lemma lane_count (r : int) :
  rate_ok r => to_uint (u_div (W64.of_int r) (W64.of_int 8)) = r %/ 8.
proof. by move=> h; have h' := rateP r h; rewrite /u_div !to_uint_small //; smt(). qed.

lemma idx8m (i : W64.t) :
  to_uint i <= 25 => to_uint (u_mul i (W64.of_int 8)) = 8 * to_uint i.
proof.
move=> h; have h0 := W64.to_uint_cmp i.
by rewrite /u_mul W64.to_uintM_small to_uint_small //; smt().
qed.

lemma lea8 (p i : W64.t) :
  to_uint p + to_uint i < 18446744073709551616 => to_uint (u_lea8 p i) = to_uint p + to_uint i.
proof. by move=> h; rewrite /u_lea8 W64.to_uintD_small. qed.

(* lanes 0 .. n-1 of A xored with the block at b                              *)
op xlanes (A : state) (m : global_mem_t) (b n : int) : state =
  Array25.init (fun j => if j < n then A.[j] `^` loadW64 m (b + 8 * j) else A.[j]).

lemma xlanes0 A m b : xlanes A m b 0 = A.
proof. by apply Array25.tP => j hj; rewrite /xlanes Array25.initiE //= ifF 1:/#. qed.

lemma xlanesS A m b n :
  0 <= n < 25 =>
  (xlanes A m b n).[n <- (xlanes A m b n).[n] `^` loadW64 m (b + 8 * n)] = xlanes A m b (n + 1).
proof.
move=> hn; apply Array25.tP => j hj; rewrite Array25.get_setE // /xlanes !Array25.initiE //=.
by case: (j = n) => [->> /= | hne]; smt().
qed.

lemma xlanes_absorb A m b r :
  rate_ok r => xlanes A m b (r %/ 8) = stateabsorb A (mbytes m b r).
proof.
move=> hr; have hr' := rateP r hr; apply stb_inj => i hi; rewrite stb_absorb // !stbE //.
rewrite /xlanes Array25.initiE 1:/# /=; case: (i %/ 8 < r %/ 8) => h.
+ rewrite W8u8.xorb8E loadW64_bits8 1:/# nth_mkseq 1:/# /= /bat; congr; congr; smt().
by rewrite nth_out ?size_mkseq 1:/# W8.xorw0.
qed.

hoare absorb_block_h (_s _b : W64.t) (_r : int) (_m : global_mem_t) :
  USponge.f_keccak_absorb_block :
    v_s = _s /\ v_block = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r
    ==>
    lanes_at Glob.mem (to_uint _s)
      = keccak_f1600_op (stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)) /\
    frameN _m Glob.mem (to_uint _s) 200 /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 200 <= 18446744073709551616 /\
         frameN _m Glob.mem (to_uint _s) 200 /\
         lanes_at Glob.mem (to_uint _s)
           = stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)); last first.
+ exists* Glob.mem; elim* => m1.
  call (uagl_keccak_f1600_h (stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)) _s m1).
  by auto => /> &hr hs hsb hf hl mem safe _ hf2 hs2 x hx; rewrite hf2 // hf.
while (v_s = _s /\ v_block = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _b) _r /\
       v_lane_count = u_div v_rate (W64.of_int 8) /\ to_uint v_i <= _r %/ 8 /\
       frameN _m Glob.mem (to_uint _s) 200 /\
       lanes_at Glob.mem (to_uint _s)
         = xlanes (lanes_at _m (to_uint _s)) _m (to_uint _b) (to_uint v_i)); last first.
+ auto => /> &hr hrk hs hsb hbb hd; have hr' := rateP _r hrk; split; first by rewrite xlanes0 /=; smt().
  move=> mem safe i hn _ hi hf ->; have hc := lane_count _r hrk.
  have ->: to_uint i = _r %/ 8.
  + by move: hn; rewrite ltv ?hc; smt(W64.to_uint_cmp).
  by rewrite xlanes_absorb.
exists* v_i, Glob.mem; elim* => i m1; wp.
call (load64_le_h (u_lea8 _b (u_mul i (W64.of_int 8))) m1).
auto => /> &hr hrk hs hsb hbb hd hi hf hl hlt; have hc := lane_count _r hrk; have hr' := rateP _r hrk.
have hi': to_uint i < _r %/ 8 by move: hlt; rewrite ltv ?hc; smt(W64.to_uint_cmp).
have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _b.
have em := idx8m i _; 1: smt().
have el: to_uint (u_lea8 _b (u_mul i (W64.of_int 8))) = to_uint _b + 8 * to_uint i by rewrite lea8 em //;
  smt().
have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
rewrite el em to_uint_small 1:/# ei (addr64 _s i) 1:modulusE 1:/# 1:/# /=.
split; first by smt().
move=> _ _ _ _ _ _ _; split; first by smt().
split.
+ by move=> x hx; rewrite get_sto64 hf // /#.
have ->: loadW64 m1 (to_uint _b + 8 * to_uint i) = loadW64 _m (to_uint _b + 8 * to_uint i).
+ by apply loadW64_ext => x hx; apply hf; move: hd; rewrite /disjN /#.
by rewrite lanes_store 1:/# lanes_load 1:/# hl -xlanesS 1:/#.
qed.

lemma absorb_block_ll : islossless USponge.f_keccak_absorb_block.
proof.
proc; call uagl_keccak_f1600_ll; while (0 <= to_uint v_i) (to_sint v_lane_count - to_sint v_i).
+ move=> z; wp; call load64_le_ll; auto => /> &hr h0; rewrite /u_lt => hlt.
  have /= hc := W64.to_sint_cmp v_lane_count{hr}; have /= hc' := W64.to_sint_cmp v_i{hr}.
  split; first by smt(W64.to_uint_cmp).
  have ->: to_sint (u_add v_i{hr} W64.one) = to_sint v_i{hr} + 1; last by smt().
  have e: W64.of_int (to_sint v_i{hr} + 1) = u_add v_i{hr} W64.one by rewrite W64.of_intD sintK.
  by rewrite -e sint_small //; smt().
by auto => /> &hr i h; rewrite /u_lt; smt().
qed.

phoare absorb_block_ph (_s _b : W64.t) (_r : int) (_m : global_mem_t) :
  [ USponge.f_keccak_absorb_block :
    v_s = _s /\ v_block = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r
    ==>
    lanes_at Glob.mem (to_uint _s)
      = keccak_f1600_op (stateabsorb (lanes_at _m (to_uint _s)) (mbytes _m (to_uint _b) _r)) /\
    frameN _m Glob.mem (to_uint _s) 200 /\ UGhost.safe ] = 1%r.
proof. by conseq absorb_block_ll (absorb_block_h _s _b _r _m). qed.

(* the first n bytes of A at p, the rest of the memory unchanged              *)
op outb (m0 m : global_mem_t) (p : int) (A : state) (n : int) =
  forall x, m.[x] = if p <= x < p + n then stb A (x - p) else m0.[x].

lemma outb0 m0 p A : outb m0 m0 p A 0.
proof. by move=> x; rewrite ifF 1:/#. qed.

lemma outbS m0 m p A i :
  outb m0 m p A (8 * i) => 0 <= i < 25 =>
  outb m0 (storeW64 m (p + 8 * i) A.[i]) p A (8 * (i + 1)).
proof.
move=> h hi x; rewrite get_sto64 h; case: (p + 8 * i <= x < p + 8 * i + 8) => hx.
+ rewrite ifT 1:/# stbE 1:/#.
  have ->: (x - p) %/ 8 = i by smt().
  by congr; smt().
by smt().
qed.

lemma outb_lanes m0 m p A n s :
  outb m0 m p A n => disjN s 200 p n => lanes_at m s = lanes_at m0 s.
proof. by move=> h hd; apply lanes_ext => x hx; rewrite h ifF //; move: hd; rewrite /disjN /#. qed.

hoare squeeze_block_h (_s _o : W64.t) (_r : int) (_m : global_mem_t) :
  USponge.f_keccak_squeeze_block :
    v_s = _s /\ v_out = _o /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) _r
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (lanes_at _m (to_uint _s)) /\
    (forall i, 0 <= i < _r => Glob.mem.[to_uint _o + i] = stb (lanes_at _m (to_uint _s)) i) /\
    (forall x, !(to_uint _s <= x < to_uint _s + 200) => !(to_uint _o <= x < to_uint _o + _r) =>
       Glob.mem.[x] = _m.[x]) /\
    UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 200 <= 18446744073709551616 /\
         disjN (to_uint _s) 200 (to_uint _o) _r /\
         outb _m Glob.mem (to_uint _o) (lanes_at _m (to_uint _s)) _r); last first.
+ exists* Glob.mem; elim* => m1.
  call (uagl_keccak_f1600_h (lanes_at _m (to_uint _s)) _s m1).
  auto => /> &hr hs hsb hd ho; rewrite (outb_lanes _ _ _ _ _ _ ho hd) /=.
  move=> mem safe _ hf _; split.
  + move=> i hi0 hi1; rewrite hf; first by move: hd; rewrite /disjN /#.
    by rewrite ho ifT 1:/#; congr; ring.
  by move=> x hx hx'; rewrite hf // ho ifF.
while (v_s = _s /\ v_out = _o /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _o + _r <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _o) _r /\
       v_lane_count = u_div v_rate (W64.of_int 8) /\ to_uint v_i <= _r %/ 8 /\
       outb _m Glob.mem (to_uint _o) (lanes_at _m (to_uint _s)) (8 * to_uint v_i)); last first.
+ auto => /> &hr hrk hs hsb hbb hd; have hr' := rateP _r hrk; split; first by split; [smt() | apply outb0].
  move=> mem safe i hn _ hi hf; have hc := lane_count _r hrk.
  have hi': to_uint i = _r %/ 8.
  + by move: hn; rewrite ltv ?hc; smt(W64.to_uint_cmp).
  by have ->: _r = 8 * to_uint i by smt().
exists* v_i, Glob.mem; elim* => i m1; wp.
call (store64_le_h (u_lea8 _o (u_mul i (W64.of_int 8))) (loadW64 m1 (u_addr64 _s i)) m1).
auto => /> &hr hrk hs hsb hbb hd hi ho hlt; have hc := lane_count _r hrk; have hr' := rateP _r hrk.
have hi': to_uint i < _r %/ 8 by move: hlt; rewrite ltv ?hc; smt(W64.to_uint_cmp).
have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _o.
have em := idx8m i _; 1: smt().
have el: to_uint (u_lea8 _o (u_mul i (W64.of_int 8))) = to_uint _o + 8 * to_uint i by rewrite lea8 em //;
  smt().
have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
rewrite el em to_uint_small 1:/# ei (addr64 _s i) 1:modulusE 1:/# 1:/# /=.
split; first by smt().
move=> _ _ _ _ _ _ _; split; first by smt().
rewrite lanes_load 1:/# (outb_lanes _ _ _ _ _ _ ho); first by move: hd; rewrite /disjN /#.
by apply outbS => // /#.
qed.

lemma squeeze_block_ll : islossless USponge.f_keccak_squeeze_block.
proof.
proc; call uagl_keccak_f1600_ll; while (0 <= to_uint v_i) (to_sint v_lane_count - to_sint v_i).
+ move=> z; wp; call store64_le_ll; auto => /> &hr h0; rewrite /u_lt => hlt.
  have /= hc := W64.to_sint_cmp v_lane_count{hr}; have /= hc' := W64.to_sint_cmp v_i{hr}.
  split; first by smt(W64.to_uint_cmp).
  have ->: to_sint (u_add v_i{hr} W64.one) = to_sint v_i{hr} + 1; last by smt().
  have e: W64.of_int (to_sint v_i{hr} + 1) = u_add v_i{hr} W64.one by rewrite W64.of_intD sintK.
  by rewrite -e sint_small //; smt().
by auto => /> &hr i h; rewrite /u_lt; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Absorbing: A holds the whole blocks of l, f 0 .. f (pos-1) the rest        *)

op [opaque] xof (r : int) (A : state) (f : int -> W8.t) (pos : int) (l : W8.t list) =
     A = stateabsorb_iblocks (chunk r l) st0 /\ pos = size l %% r
  /\ (forall i, 0 <= i < pos => f i = nth W8.zero (chunkremains r l) i).

lemma iblocks_rcons r (l b : W8.t list) st :
  0 < r => size (chunkremains r l ++ b) = r =>
     stateabsorb_iblocks (chunk r (l ++ b)) st
     = keccak_f1600_op (stateabsorb (stateabsorb_iblocks (chunk r l) st) (chunkremains r l ++ b))
  /\ chunkremains r (l ++ b) = [].
proof.
move=> hr hs; split.
+ by rewrite chunk_cat' // (chunk_size _ (chunkremains r l ++ b)) // /stateabsorb_iblocks foldl_cat.
by rewrite chunkremains_cat // chunkremains_nil // hs dvdzz.
qed.

lemma xof0 r f : 0 < r => xof r st0 f 0 [].
proof.
by move=> hr; rewrite /xof /= (chunk0 r []) 1:/# /stateabsorb_iblocks /=; smt().
qed.

lemma xof_pos r A f pos l : 0 < r => xof r A f pos l => 0 <= pos < r /\ pos = size l %% r.
proof. by move=> hr; rewrite /xof => [#] _ -> _; smt(). qed.

lemma xof_ext r A f g pos l :
  xof r A f pos l => (forall i, 0 <= i < pos => g i = f i) => xof r A g pos l.
proof. by rewrite /xof => [#] -> -> h hg /= i hi; rewrite hg // h. qed.

(* one byte into the buffer                                                   *)
lemma xof_byte r A f g pos l x :
  0 < r => xof r A f pos l => pos + 1 < r =>
  (forall i, 0 <= i <= pos => g i = if i = pos then x else f i) =>
  xof r A g (pos + 1) (l ++ [x]).
proof.
move=> hr; rewrite /xof => [#] -> hp h hp1 hg.
have hs: size (chunkremains r l) = pos by rewrite size_chunkremains hp.
have hc: size (chunkremains r l ++ [x]) < r by rewrite size_cat hs /= /#.
split; first by rewrite chunk_cat' // (chunk0 r (chunkremains r l ++ [x])) // cats0.
split; first by rewrite size_cat /= -modzDml -hp modz_small //; smt(modz_ge0).
move=> i hi; rewrite hg 1:/# chunkremains_cat // chunkremains_small // nth_cat hs.
by case: (i = pos) => [-> // | hne]; rewrite ifT 1:/# h /#.
qed.

(* the byte that completes the buffer                                         *)
lemma xof_full r A f g h pos l x :
  0 < r => xof r A f pos l => pos + 1 = r =>
  (forall i, 0 <= i <= pos => g i = if i = pos then x else f i) =>
  xof r (keccak_f1600_op (stateabsorb A (mkseq g r))) h 0 (l ++ [x]).
proof.
move=> hr; rewrite /xof => [#] -> hp hf hp1 hg.
have hs: size (chunkremains r l) = pos by rewrite size_chunkremains hp.
have hc: size (chunkremains r l ++ [x]) = r by rewrite size_cat hs /=.
have [-> hz] := iblocks_rcons r l [x] st0 hr hc.
have ->: mkseq g r = chunkremains r l ++ [x].
+ apply (eq_from_nth W8.zero); first by rewrite size_mkseq hc /#.
  move=> i; rewrite size_mkseq => hi; rewrite nth_mkseq 1:/# /= hg 1:/# nth_cat hs.
  by case: (i = pos) => [-> // | hne]; rewrite ifT 1:/# hf /#.
split => //; split; last by smt().
by have := size_chunkremains r (l ++ [x]); rewrite hz.
qed.

(* a whole block with an empty buffer                                         *)
lemma xof_block r A f h l b :
  0 < r => xof r A f 0 l => size b = r =>
  xof r (keccak_f1600_op (stateabsorb A b)) h 0 (l ++ b).
proof.
move=> hr; rewrite /xof => [#] -> hp _ hb.
have hs: chunkremains r l = [] by rewrite -size_eq0 size_chunkremains -hp.
have [-> hz] := iblocks_rcons r l b st0 hr _; first by rewrite hs.
rewrite hs /=; split; last by smt().
by have := size_chunkremains r (l ++ b); rewrite hz.
qed.

(* memory unchanged outside [p, p+n) and [q, q+l)                             *)

lemma mbytes_add m p n k : 0 <= n => 0 <= k => mbytes m p (n + k) = mbytes m p n ++ mbytes m (p + n) k.
proof.
move=> hn hk; rewrite mkseq_add //; congr; apply eq_in_mkseq => i hi /=.
by rewrite /bat; congr; ring.
qed.

lemma mbytes_ext m m' p n :
  (forall x, p <= x < p + n => m'.[x] = m.[x]) => mbytes m' p n = mbytes m p n.
proof. by move=> h; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 h /#. qed.

lemma lec (x : W64.t) (c : int) :
  0 <= c < 9223372036854775808 => to_uint x < 9223372036854775808 =>
  (u_le x (W64.of_int c) <=> to_uint x <= c).
proof. by move=> hc hx; rewrite /u_le !W64.to_sintE /W64.smod /= to_uint_small //; smt(). qed.

hoare xof_absorb_h (_s _b _d : W64.t) (_pos _r _n : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_keccak_xof_absorb :
    v_s = _s /\ v_buf = _b /\ v_buf_pos = W64.of_int _pos /\ v_rate = W64.of_int _r /\
    v_data = _d /\ v_len = W64.of_int _n /\ rate_ok _r /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\
    xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r /\ disjN (to_uint _s) 200 (to_uint _d) _n /\
    disjN (to_uint _b) _r (to_uint _d) _n
    ==>
    xof _r (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _b)) (to_uint res)
        (_l ++ mbytes _m (to_uint _d) _n) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _b) _r /\ UGhost.safe.
proof.
proc.
while (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ v_data = _d /\ v_len = W64.of_int _n /\
       rate_ok _r /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
       to_uint _d + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _b) _r /\ disjN (to_uint _s) 200 (to_uint _d) _n /\
       disjN (to_uint _b) _r (to_uint _d) _n /\ to_uint v_i <= _n /\
       xof _r (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _b)) (to_uint v_pos)
           (_l ++ mbytes _m (to_uint _d) (to_uint v_i)) /\
       fr2 _m Glob.mem (to_uint _s) 200 (to_uint _b) _r); last first.
+ auto => /> &hr hrk hn0 hn1 hs hx hsb hbb hdb hd1 hd2 hd3; have hr := rateP _r hrk.
  have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
  split; first by rewrite to_uint_small 1:/# mkseq0 cats0.
  move=> mem safe i pos hn _ hi hx' hf; have ->: _n = to_uint i; last by [].
  by move: hn; rewrite ltc //; smt().
exists* v_i, v_pos, Glob.mem; elim* => i pos m1.
if.
+ wp; call (absorb_block_h _s (u_lea8 _d i) _r m1).
  auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hx hf hlt hz hle; have hr := rateP _r hrk.
  have hi': to_uint i < _n by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _d.
  have ei: to_uint (u_add i (W64.of_int _r)) = to_uint i + _r by rewrite uaddc //; smt().
  have hle': to_uint i + _r <= _n by move: hle; rewrite lec ?ei //; smt().
  have el: to_uint (u_lea8 _d i) = to_uint _d + to_uint i by rewrite lea8 //; smt().
  rewrite el ei to_uint_small 1:/# to_uint_small 1:/#.
  split; first by move: hd2; rewrite /disjN /#.
  move=> _ _ _ hd4 mem safe hA hf2 _; split; first by smt().
  have hp0: to_uint pos = 0 by move: hz; rewrite /u_eq => ->; rewrite to_uint_small.
  have eb: mbytes m1 (to_uint _d + to_uint i) _r = mbytes _m (to_uint _d + to_uint i) _r.
  + by apply mbytes_ext => x hx1; apply hf; move: hd2 hd3; rewrite /disjN /#.
  split; last by move=> x hx1 hx2; rewrite hf2 // hf.
  rewrite hA hp0 mbytes_add 1,2:/# catA -eb.
  by apply (xof_block _ _ (bat m1 (to_uint _b))); [smt() | rewrite -hp0 | rewrite size_mkseq /#].
seq 5 : (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ v_data = _d /\ v_len = W64.of_int _n /\
       rate_ok _r /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
       to_uint _d + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 200 (to_uint _b) _r /\ disjN (to_uint _s) 200 (to_uint _d) _n /\
       disjN (to_uint _b) _r (to_uint _d) _n /\
       to_uint v_i = to_uint i + 1 /\ to_uint i + 1 <= _n /\
       to_uint v_pos = to_uint pos + 1 /\ to_uint pos + 1 <= _r /\
       xof _r (lanes_at m1 (to_uint _s)) (bat m1 (to_uint _b)) (to_uint pos)
           (_l ++ mbytes _m (to_uint _d) (to_uint i)) /\
       fr2 _m m1 (to_uint _s) 200 (to_uint _b) _r /\
       Glob.mem = storeW8 m1 (to_uint _b + to_uint pos) (bat _m (to_uint _d) (to_uint i))).
+ auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hx hf hlt _; have hr := rateP _r hrk.
  have hi': to_uint i < _n by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _d; have h2 := W64.to_uint_cmp _b.
  have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  have ep: to_uint (u_add pos W64.one) = to_uint pos + 1 by rewrite uaddc //; smt().
  rewrite ei ep !addr8 1,2:/# to_uint_small 1:/# to_uint_small 1:/# trunc_zext8.
  split; first by smt().
  split; first by smt().
  split; first by smt().
  split; [by [] | split; first by smt()].
  by congr; rewrite /loadW8 /bat /loadW8 hf //; move: hd2 hd3; rewrite /disjN /#.
have hstep: 0 <= to_uint i =>
  mbytes _m (to_uint _d) (to_uint i + 1) =
    mbytes _m (to_uint _d) (to_uint i) ++ [bat _m (to_uint _d) (to_uint i)].
+ by move=> h; rewrite mkseqS // cats1.
exists* Glob.mem; elim* => m2; if.
+ wp; call (absorb_block_h _s _b _r m2).
  auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hi1 hp hp1 hx hf he; have hr := rateP _r hrk.
  have hp0 := W64.to_uint_cmp pos.
  have hpr: to_uint pos + 1 = _r by move: he; rewrite /u_eq => he; rewrite -hp he to_uint_small /#.
  have hl: lanes_at (storeW8 m1 (to_uint _b + to_uint pos) (bat _m (to_uint _d) (to_uint i))) (to_uint _s)
           = lanes_at m1 (to_uint _s).
  + by apply lanes_ext => x hx1; rewrite storeW8E get_setE ifF //; move: hd1; rewrite /disjN /#.
  move=> mem safe hA hf2 _; split; first by smt().
  split.
  + rewrite hA hl hi hstep; first by smt(W64.to_uint_cmp).
    rewrite catA; apply (xof_full _ _ _ _ _ _ _ _ _ hx hpr); first by smt().
    by move=> j hj; rewrite bat_store /#.
  move=> x hx1 hx2; rewrite hf2 // storeW8E get_setE ifF; first by smt().
  by apply hf.
auto => /> &hr hrk hn0 hn1 hs hsb hbb hdb hd1 hd2 hd3 hi hi1 hp hp1 hx hf he; have hr := rateP _r hrk.
have hpr: to_uint pos + 1 < _r.
+ case: (to_uint pos + 1 = _r) => [e | hne]; last by smt().
  by move: he; rewrite /u_eq -(W64.to_uintK v_pos{hr}) hp e.
have hl: lanes_at (storeW8 m1 (to_uint _b + to_uint pos) (bat _m (to_uint _d) (to_uint i))) (to_uint _s)
         = lanes_at m1 (to_uint _s).
+ by apply lanes_ext => x hx1; rewrite storeW8E get_setE ifF //; move: hd1; rewrite /disjN /#.
split; first by smt().
split.
+ rewrite hl hi hp hstep; first by smt(W64.to_uint_cmp).
  rewrite catA.
  by apply (xof_byte _ _ _ _ _ _ _ _ hx hpr); [smt() | move=> j hj; rewrite bat_store /#].
move=> x hx1 hx2; rewrite storeW8E get_setE ifF; first by smt(W64.to_uint_cmp).
by apply hf.
qed.

phoare xof_absorb_ll (_r _n : int) :
  [ USponge.f_keccak_xof_absorb :
    v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof.
proc; while (v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
             to_uint v_i <= _n) (_n - to_uint v_i); last first.
+ by auto => /> hrk h0 h1 i hi hn; rewrite ltc //; smt().
move=> z; if.
+ wp; call absorb_block_ll; auto => /> &hr hrk h0 h1 hi hlt _ hle; have hr := rateP _r hrk.
  have hu := W64.to_uint_cmp v_i{hr}.
  have ei: to_uint (u_add v_i{hr} (W64.of_int _r)) = to_uint v_i{hr} + _r by rewrite uaddc //; smt().
  by move: hle; rewrite lec ?ei //; smt().
seq 5 : (v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
         to_uint v_i <= _n /\ _n - to_uint v_i < z) 1%r 1%r 0%r 1%r => //.
+ auto => /> &hr hrk h0 h1 hi hlt _; have hi': to_uint v_i{hr} < _n by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
+ by if => //; wp; call absorb_block_ll.
hoare; auto => /> &hr hrk h0 h1 hi hlt _.
have hi': to_uint v_i{hr} < _n by move: hlt; rewrite ltc //; smt().
by rewrite uaddc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The last block: trail byte, zeros, top bit of byte r-1                     *)

lemma or128 (w : W8.t) : !w.[7] => w `|` W8.of_int 128 = w `^` W8.of_int 128.
proof.
move=> h; apply W8.wordP => i hi; rewrite W8.orwE W8.xorwE W8.of_intwE hi /= /W8.int_bit /=.
have: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 by smt().
by case => [->|[->|[->|[->|[->|[->|[->|->]]]]]]] //=; rewrite h.
qed.

lemma or128_of (w : W8.t) : u_trunc8 (u_or (u_zext8 w) (W64.of_int 128)) = w `|` W8.of_int 128.
proof.
apply W8.wordP => i hi; rewrite trunc8_bit // /u_or W64.orwE W8.orwE; congr.
+ have [-> h] := zext8_of w; rewrite (of_int_bit _ 8) 1..3:/# W8.get_to_uint /ibit /#.
by rewrite W64.of_intwE W8.of_intwE hi /= /W64.int_bit /W8.int_bit /= /#.
qed.

(* memory after the bytes pos .. n-1 of the buffer at b are t, 0, 0, ...      *)
op padm (m0 : global_mem_t) (b pos : int) (t : W8.t) (n x : int) : W8.t =
  if b + pos <= x < b + n then (if x = b + pos then t else W8.zero) else m0.[x].

lemma last_block r A (m0 m : global_mem_t) b pos l t :
  rate_ok r => xof r A (bat m0 b) pos l => !t.[7] =>
  (forall i, 0 <= i < r =>
     m.[b + i] = if i = r - 1 then padm m0 b pos t r (b + i) `|` W8.of_int 128
                 else padm m0 b pos t r (b + i)) =>
  stateabsorb A (mbytes m b r) = ABSORB1600 t r l.
proof.
move=> hrk; have hr := rateP r hrk; rewrite /xof => [#] -> hp hf ht hm.
have hs: size (chunkremains r l) = pos by rewrite size_chunkremains hp.
rewrite /ABSORB1600 /stateabsorb_last; apply stb_inj => i hi.
rewrite {2}/stb /addratebit stwordsK /addratebit8 WArray200.get_setE 1:/# -/(stb _ i) -/(stb _ (r - 1)).
have hb: forall j, 0 <= j < r => nth W8.zero (rcons (chunkremains r l) t) j = padm m0 b pos t r (b + j).
+ move=> j hj; rewrite nth_rcons hs /padm; case: (j < pos) => h1; first by rewrite ifF 1:/# -hf /#.
  by smt().
rewrite !stb_absorb // 1:/#; case: (i = r - 1) => [-> | hne].
+ rewrite nth_mkseq 1:/# /= /bat /loadW8 hm 1:/# /= or128; first by rewrite /padm; smt(W8.zerowE).
  by rewrite hb 1:/# W8.xorwA.
congr; case: (i < r) => hir; first by rewrite nth_mkseq 1:/# /= /bat /loadW8 hm 1:/# hne /= hb /#.
by rewrite !nth_out ?size_mkseq ?size_rcons ?hs /#.
qed.

lemma padmS (m0 m : global_mem_t) b pos t n x v :
  (forall x, m.[x] = padm m0 b pos t n x) => pos < n => 0 <= pos =>
  v = W8.zero =>
  (storeW8 m (b + n) v).[x] = padm m0 b pos t (n + 1) x.
proof. by move=> h hn hp ->; rewrite storeW8E get_setE h /padm; smt(). qed.

(* the write of byte r-1                                                      *)
lemma pad_top (m0 m : global_mem_t) b pos t r j :
  (forall x, m.[x] = padm m0 b pos t r x) => 0 <= j < r =>
  (storeW8 m (b + (r - 1)) (m.[b + (r - 1)] `|` W8.of_int 128)).[b + j]
  = if j = r - 1 then padm m0 b pos t r (b + j) `|` W8.of_int 128 else padm m0 b pos t r (b + j).
proof. by move=> h hj; rewrite storeW8E get_setE !h; smt(). qed.

lemma pad_out (m0 m : global_mem_t) b pos t r x v :
  (forall x, m.[x] = padm m0 b pos t r x) => 0 <= pos < r => !(b <= x < b + r) =>
  (storeW8 m (b + (r - 1)) v).[x] = m0.[x].
proof. by move=> h hp hx; rewrite storeW8E get_setE h /padm; smt(). qed.

hoare xof_finalize_h (_s _b : W64.t) (_pos _r : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_keccak_xof_finalize :
    v_s = _s /\ v_buf = _b /\ v_buf_pos = W64.of_int _pos /\ v_rate = W64.of_int _r /\ rate_ok _r /\
    Glob.mem = _m /\ UGhost.safe /\
    xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _b + _r <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _b) _r
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (ABSORB1600 SHAKE_DS_BYTE _r _l) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _b) _r /\ UGhost.safe.
proof.
proc.
seq 5 : (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\ 0 <= _pos < _r /\
         xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
         to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
         disjN (to_uint _s) 200 (to_uint _b) _r /\
         (forall x, Glob.mem.[x] = padm _m (to_uint _b) _pos SHAKE_DS_BYTE _r x)).
+ while (v_s = _s /\ v_buf = _b /\ v_rate = W64.of_int _r /\ rate_ok _r /\ UGhost.safe /\ 0 <= _pos < _r /\
         xof _r (lanes_at _m (to_uint _s)) (bat _m (to_uint _b)) _pos _l /\
         to_uint _s + 200 <= 18446744073709551616 /\ to_uint _b + _r <= 18446744073709551616 /\
         disjN (to_uint _s) 200 (to_uint _b) _r /\ _pos + 1 <= to_uint v_pos <= _r /\
         (forall x, Glob.mem.[x] = padm _m (to_uint _b) _pos SHAKE_DS_BYTE (to_uint v_pos) x)).
  + auto => /> &hr hrk hs hp0 hp1 hx hsb hbb hd hn0 hn1 hm hlt; have hr := rateP _r hrk.
    have hlt': to_uint v_pos{hr} < _r by move: hlt; rewrite ltc //; smt().
    have h1 := W64.to_uint_cmp _b.
    rewrite uaddc //; first by smt().
    rewrite addr8 1:/# !to_uint_small 1:/#; split; first by smt().
    split; first by smt().
    by move=> x; apply (padmS _ _ _ _ _ _ _ _ hm) => //; smt().
  auto => /> &hr hrk hs hx hsb hbb hd; have hr := rateP _r hrk.
  have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
  have h1 := W64.to_uint_cmp _b.
  have ep: to_uint (W64.of_int _pos) = _pos by rewrite to_uint_small //; smt().
  have ep1: to_uint (u_add (W64.of_int _pos) W64.one) = _pos + 1 by rewrite uaddc ?ep //; smt().
  rewrite ep1 addr8 ep 1:/# to_uint_small 1:/#; split.
  + split; first by smt().
    split; first by smt().
    split; first by smt().
    by move=> x; rewrite storeW8E get_setE /padm /SHAKE_DS_BYTE trunc8_of; smt().
  move=> mem safe p hn _ _ _ hp0 hp1 hm; have ->: _r = to_uint p; last by [].
  by move: hn; rewrite ltc //; smt().
exists* Glob.mem; elim* => m1.
call (absorb_block_h _s _b _r
        (storeW8 m1 (to_uint _b + (_r - 1)) (m1.[to_uint _b + (_r - 1)] `|` W8.of_int 128))).
auto => /> &hr hrk hs hp0 hp1 hx hsb hbb hd hm; have hr := rateP _r hrk.
have h1 := W64.to_uint_cmp _b.
have er: to_uint (u_sub (W64.of_int _r) W64.one) = _r - 1 by rewrite subc to_uint_small /#.
rewrite er addr8 er 1:/# or128_of /loadW8 to_uint_small 1:/#.
split; first by smt().
move=> _ _ _ mem safe hA hf _; split.
+ rewrite hA; congr.
  rewrite -(last_block _ _ _ (storeW8 m1 (to_uint _b + (_r - 1)) (m1.[to_uint _b + (_r - 1)] `|` W8.of_int
    128))
              (to_uint _b) _ _ SHAKE_DS_BYTE hrk hx).
  + by rewrite /SHAKE_DS_BYTE W8.of_intwE.
  + by move=> i hi; apply pad_top.
  congr; apply lanes_ext => x hx1; apply (pad_out _ _ _ _ _ _ _ _ hm); first by smt().
  by move: hd; rewrite /disjN /#.
move=> x hx1 hx2; rewrite hf //.
by apply (pad_out _ _ _ _ _ _ _ _ hm); smt().
qed.

lemma sint_incr (i n : W64.t) :
  to_sint i < to_sint n => to_sint (u_add i W64.one) = to_sint i + 1.
proof.
move=> h; have /= hc := W64.to_sint_cmp n; have /= hc' := W64.to_sint_cmp i.
have e: W64.of_int (to_sint i + 1) = u_add i W64.one by rewrite W64.of_intD sintK.
by rewrite -e sint_small //; smt().
qed.

lemma xof_finalize_ll : islossless USponge.f_keccak_xof_finalize.
proof.
proc; call absorb_block_ll; wp; while (true) (to_sint v_rate - to_sint v_pos).
+ by move=> z; auto => /> &hr; rewrite /u_lt => hlt; rewrite (sint_incr _ _ hlt) /#.
by auto => /> &hr p; rewrite /u_lt /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Zero state                                                                 *)

hoare state_init_h (_s : W64.t) (_m : global_mem_t) :
  USponge.f_keccak_state_init :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _s + 200 <= W64.modulus
    ==>
    (forall x, Glob.mem.[x] = if to_uint _s <= x < to_uint _s + 200 then W8.zero else _m.[x]) /\ UGhost.safe.
proof.
proc.
while (v_s = _s /\ UGhost.safe /\ to_uint _s + 200 <= 18446744073709551616 /\ to_uint v_i <= 25 /\
       (forall x, Glob.mem.[x] =
         if to_uint _s <= x < to_uint _s + 8 * to_uint v_i then W8.zero else _m.[x])); last first.
+ auto => /> &hr hs hb; split; first by smt().
  move=> mem safe i hn _ hi h; have e: to_uint i = 25 by move: hn; rewrite ltc //; smt().
  by move=> x; rewrite h e.
auto => /> &hr hs hb hi h hlt; have hi': to_uint v_i{hr} < 25 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}.
rewrite uaddc //; first by smt().
rewrite addr64 1:modulusE 1:/# 1:/#; split; first by smt().
split; first by smt().
by move=> x; rewrite get_sto64 h W8u8.get_zero; smt().
qed.

lemma state_init_ll : islossless USponge.f_keccak_state_init.
proof.
proc; while (to_uint v_i <= 25) (25 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 25 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

lemma lanes_zero m p : (forall x, p <= x < p + 200 => m.[x] = W8.zero) => lanes_at m p = st0.
proof.
move=> h; apply stb_inj => i hi; rewrite lanes_byte // h 1:/# stbE // /st0 Array25.initiE 1:/# /=.
by rewrite W8u8.get_zero.
qed.

(* ------------------------------------------------------------------------- *)
(* Shake128State (r = 168), Shake256State (r = 136): lanes at s, buf at
   s + 200, buf_pos at s + 200 + r, squeezing, squeeze_pos behind it          *)

(* l has been absorbed                                                        *)
op absd (r : int) (m : global_mem_t) (s : int) (l : W8.t list) =
  xof r (lanes_at m s) (bat m (s + 200)) (to_uint (loadW32 m (s + 200 + r))) l.

lemma loadW32_ext (m m' : global_mem_t) (p : int) :
  (forall x, p <= x < p + 4 => m.[x] = m'.[x]) => loadW32 m p = loadW32 m' p.
proof. by move=> h; rewrite /loadW32; congr; apply W4u8.Pack.init_ext => i hi /=; apply h => /#. qed.

lemma fld_at (s : W64.t) (o n : int) :
  to_uint s + n <= 18446744073709551616 => 0 <= o < n => to_uint (u_fld s o) = to_uint s + o.
proof.
move=> h ho; have h0 := W64.to_uint_cmp s.
by rewrite /u_fld W64.to_uintD_small to_uint_small //; smt(modulusE).
qed.

(* stores to the three U32 fields                                             *)
lemma absd_pos_store r m s l (v : W64.t) f :
  0 < r <= 200 => xof r (lanes_at m s) (bat m (s + 200)) (to_uint v) l => f = s + 200 + r =>
  absd r (storeW32 m f (u_trunc32 v)) s l.
proof.
move=> hr h ->; have hp := xof_pos _ _ _ _ _ _ h; 1: smt().
rewrite /absd store_load32_eq.
have ->: to_uint (u_trunc32 v) = to_uint v by rewrite /u_trunc32 W32.of_uintK pmod_small //; smt().
have ->: lanes_at (storeW32 m (s + 200 + r) (u_trunc32 v)) s = lanes_at m s.
+ by apply lanes_ext => x hx; rewrite get_storeW32E ifF 1:/#.
by apply (xof_ext _ _ _ _ _ _ h) => i hi; rewrite /bat /loadW8 get_storeW32E ifF 1:/#.
qed.

hoare shake128_init_h (_s : W64.t) (_m : global_mem_t) :
  USponge.f_shake128_init :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _s + 380 <= W64.modulus
    ==>
    absd 168 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem (to_uint _s) 380 /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 380 <= 18446744073709551616 /\
         (forall x, Glob.mem.[x] = if to_uint _s <= x < to_uint _s + 200 + 168 then W8.zero else _m.[x])).
+ while (v_s = _s /\ UGhost.safe /\ to_uint _s + 380 <= 18446744073709551616 /\ to_uint v_i <= 168 /\
         (forall x, Glob.mem.[x] =
           if to_uint _s <= x < to_uint _s + 200 + to_uint v_i then W8.zero else _m.[x])).
  + auto => /> &hr hs hb hi h hlt; have hi': to_uint v_i{hr} < 168 by move: hlt; rewrite ltc //; smt().
    have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp _s.
    have hf := fld_at _s 200 380 hb _; 1: smt().
    rewrite uaddc //; first by smt().
    rewrite addr8 hf 1:/#; split; first by smt().
    split; first by smt().
    by move=> x; rewrite storeW8E get_setE h /u_trunc8 /=; smt().
  wp; call (state_init_h _s _m); auto => /> &hr hs hb; split; first by smt().
  move=> _ mem safe h hsf mem' safe' i hn _ hi h'; have e: to_uint i = 168 by move: hn; rewrite ltc //; smt().
  by move=> x; rewrite h' e.
auto => /> &hr hs hb h; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 380) 1,3,5:/# 1..3:/#; split.
+ have hx: forall x, to_uint _s <= x < to_uint _s + 200 + 168 =>
    (storeW32 (storeW32 (storeW32 Glob.mem{hr} (to_uint _s + (200 + 168)) (u_trunc32 W64.zero))
      (to_uint _s + (204 + 168)) (u_trunc32 W64.zero)) (to_uint _s + (208 + 168)) (u_trunc32 W64.zero)).[x] =
        W8.zero.
  + by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifT.
  move: hx => /= hx; rewrite /absd lanes_zero; first by move=> x hx1; apply hx => /#.
  rewrite -addzA /= store_load32_neq 1:/# store_load32_neq 1:/# store_load32_eq.
  have ->: to_uint (u_trunc32 W64.zero) = 0 by rewrite /u_trunc32.
  by apply xof0.
by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifF 1:/#.
qed.

lemma shake128_init_ll : islossless USponge.f_shake128_init.
proof.
proc; wp; while (to_uint v_i <= 168) (168 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 168 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
wp; call state_init_ll; auto => /> i h1 h2; rewrite ltc //; smt().
qed.

hoare shake128_absorb_h (_s _d : W64.t) (_n : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake128_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ absd 168 _m (to_uint _s) _l /\
    to_uint _s + 380 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 380 (to_uint _d) _n
    ==>
    absd 168 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem (to_uint _s) 380 /\ UGhost.safe.
proof.
proc; wp.
call (xof_absorb_h _s (u_fld _s 200) _d (to_uint (loadW32 _m (to_uint _s + 200 + 168))) 168 _n _l _m).
auto => /> &hr hn0 hn1 hs ha hb hdb hd; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 380) 1,3:/# 1,2:/# lea80 /u_zext32 -addzA /=.
split.
+ split; first by rewrite /rate_ok.
  move: hd; rewrite /disjN => hd; split; first by move: ha; rewrite /absd /=.
  by smt().
move=> _ _ _ _ _ _ _ v mem safe h hf hsf; split; first by apply absd_pos_store => //; ring.
by move=> x hx1; rewrite get_storeW32E ifF 1:/# hf /#.
qed.

phoare shake128_absorb_ll (_n : int) :
  [ USponge.f_shake128_absorb : v_len = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof. by proc; wp; call (xof_absorb_ll 168 _n); auto => /> _ _; rewrite /rate_ok. qed.

hoare shake128_finalize_h (_s : W64.t) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake128_finalize :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ absd 168 _m (to_uint _s) _l /\
    to_uint _s + 380 <= W64.modulus
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE128_ABSORB _l) /\
    to_uint (loadW32 Glob.mem (to_uint _s + 208 + 168)) = 0 /\
    frameN _m Glob.mem (to_uint _s) 380 /\ UGhost.safe.
proof.
proc; wp.
call (xof_finalize_h _s (u_fld _s 200) (to_uint (loadW32 _m (to_uint _s + 200 + 168))) 168 _l _m).
auto => /> &hr hs ha hb; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 380) 1,3,5,7:/# 1..4:/# lea80 /u_zext32 -!addzA /=.
split.
+ split; first by rewrite /rate_ok.
  split; first by move: ha; rewrite /absd /=.
  by rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf hsf; split.
+ rewrite -h; apply lanes_ext => x hx; rewrite !get_storeW32E !ifF /#.
split; first by rewrite store_load32_eq /u_trunc32.
by move=> x hx1; rewrite !get_storeW32E !ifF 1..3:/# hf /#.
qed.

hoare shake256_init_h (_s : W64.t) (_m : global_mem_t) :
  USponge.f_shake256_init :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _s + 348 <= W64.modulus
    ==>
    absd 136 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem (to_uint _s) 348 /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\
         (forall x, Glob.mem.[x] = if to_uint _s <= x < to_uint _s + 200 + 136 then W8.zero else _m.[x])).
+ while (v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\ to_uint v_i <= 136 /\
         (forall x, Glob.mem.[x] =
           if to_uint _s <= x < to_uint _s + 200 + to_uint v_i then W8.zero else _m.[x])).
  + auto => /> &hr hs hb hi h hlt; have hi': to_uint v_i{hr} < 136 by move: hlt; rewrite ltc //; smt().
    have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp _s.
    have hf := fld_at _s 200 348 hb _; 1: smt().
    rewrite uaddc //; first by smt().
    rewrite addr8 hf 1:/#; split; first by smt().
    split; first by smt().
    by move=> x; rewrite storeW8E get_setE h /u_trunc8 /=; smt().
  wp; call (state_init_h _s _m); auto => /> &hr hs hb; split; first by smt().
  move=> _ mem safe h hsf mem' safe' i hn _ hi h'; have e: to_uint i = 136 by move: hn; rewrite ltc //; smt().
  by move=> x; rewrite h' e.
auto => /> &hr hs hb h; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 348) 1,3,5:/# 1..3:/#; split.
+ have hx: forall x, to_uint _s <= x < to_uint _s + 200 + 136 =>
    (storeW32 (storeW32 (storeW32 Glob.mem{hr} (to_uint _s + (200 + 136)) (u_trunc32 W64.zero))
      (to_uint _s + (204 + 136)) (u_trunc32 W64.zero)) (to_uint _s + (208 + 136)) (u_trunc32 W64.zero)).[x] =
        W8.zero.
  + by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifT.
  move: hx => /= hx; rewrite /absd lanes_zero; first by move=> x hx1; apply hx => /#.
  rewrite -addzA /= store_load32_neq 1:/# store_load32_neq 1:/# store_load32_eq.
  have ->: to_uint (u_trunc32 W64.zero) = 0 by rewrite /u_trunc32.
  by apply xof0.
by move=> x hx; rewrite !get_storeW32E !ifF 1..3:/# h ifF 1:/#.
qed.

lemma shake256_init_ll : islossless USponge.f_shake256_init.
proof.
proc; wp; while (to_uint v_i <= 136) (136 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 136 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
wp; call state_init_ll; auto => /> i h1 h2; rewrite ltc //; smt().
qed.

hoare shake256_absorb_h (_s _d : W64.t) (_n : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ absd 136 _m (to_uint _s) _l /\
    to_uint _s + 348 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 348 (to_uint _d) _n
    ==>
    absd 136 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem (to_uint _s) 348 /\ UGhost.safe.
proof.
proc; wp.
call (xof_absorb_h _s (u_fld _s 200) _d (to_uint (loadW32 _m (to_uint _s + 200 + 136))) 136 _n _l _m).
auto => /> &hr hn0 hn1 hs ha hb hdb hd; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 348) 1,3:/# 1,2:/# lea80 /u_zext32 -addzA /=.
split.
+ split; first by rewrite /rate_ok.
  move: hd; rewrite /disjN => hd; split; first by move: ha; rewrite /absd /=.
  by smt().
move=> _ _ _ _ _ _ _ v mem safe h hf hsf; split; first by apply absd_pos_store => //; ring.
by move=> x hx1; rewrite get_storeW32E ifF 1:/# hf /#.
qed.

phoare shake256_absorb_ll (_n : int) :
  [ USponge.f_shake256_absorb : v_len = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof. by proc; wp; call (xof_absorb_ll 136 _n); auto => /> _ _; rewrite /rate_ok. qed.

hoare shake256_finalize_h (_s : W64.t) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_finalize :
    v_s = _s /\ Glob.mem = _m /\ UGhost.safe /\ absd 136 _m (to_uint _s) _l /\
    to_uint _s + 348 <= W64.modulus
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE256_ABSORB _l) /\
    to_uint (loadW32 Glob.mem (to_uint _s + 208 + 136)) = 0 /\
    frameN _m Glob.mem (to_uint _s) 348 /\ UGhost.safe.
proof.
proc; wp.
call (xof_finalize_h _s (u_fld _s 200) (to_uint (loadW32 _m (to_uint _s + 200 + 136))) 136 _l _m).
auto => /> &hr hs ha hb; have h1 := W64.to_uint_cmp _s.
rewrite !(fld_at _s _ 348) 1,3,5,7:/# 1..4:/# lea80 /u_zext32 -!addzA /=.
split.
+ split; first by rewrite /rate_ok.
  split; first by move: ha; rewrite /absd /=.
  by rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf hsf; split.
+ rewrite -h; apply lanes_ext => x hx; rewrite !get_storeW32E !ifF /#.
split; first by rewrite store_load32_eq /u_trunc32.
by move=> x hx1; rewrite !get_storeW32E !ifF 1..3:/# hf /#.
qed.


(* ------------------------------------------------------------------------- *)
(* Squeezing                                                                  *)

hoare shake128_squeezeblock_h (_s _o : W64.t) (_m : global_mem_t) :
  USponge.f_shake128_squeezeblock :
    v_s = _s /\ v_out = _o /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + 168 <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) 168
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (lanes_at _m (to_uint _s)) /\
    (forall i, 0 <= i < 168 => Glob.mem.[to_uint _o + i] = stb (lanes_at _m (to_uint _s)) i) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) 168 /\ UGhost.safe.
proof.
proc; call (squeeze_block_h _s _o 168 _m).
by auto => /> *; rewrite /rate_ok.
qed.

lemma shake128_squeezeblock_ll : islossless USponge.f_shake128_squeezeblock.
proof. by proc; call squeeze_block_ll; auto. qed.

(* byte n of the SHAKE256 output for the absorbed state A                     *)
op sbyte (A : state) (n : int) : W8.t = stb (st_i A (n %/ 136 + 1)) (n %% 136).

lemma sbyteE A len : 0 <= len => mkseq (sbyte A) len = SQUEEZE1600 136 len A.
proof.
move=> h; apply (eq_from_nth W8.zero); first by rewrite size_mkseq size_SQUEEZE1600 // /#.
by move=> i; rewrite size_mkseq => hi; rewrite nth_mkseq 1:/# /= nth_SQUEEZE1600 // /#.
qed.

(* n bytes have been squeezed: L holds the current block, f the copy in buf,
   p bytes of it are used                                                     *)
op [opaque] sqs (L : state) (f : int -> W8.t) (p : int) (A : state) (n : int) =
     0 <= p <= 136 /\ 0 <= n - p /\ (n - p) %% 136 = 0 /\ L = st_i A ((n - p) %/ 136 + 1)
  /\ (0 < p => forall j, 0 <= j < 136 => f j = stb L j).

lemma sqs0 A f : sqs (keccak_f1600_op A) f 0 A 0.
proof. by rewrite /sqs /= /st_i iter1. qed.

lemma sqs_pos L f p A n : sqs L f p A n => 0 <= p <= 136.
proof. by rewrite /sqs. qed.

lemma sqs_full L f p A n :
  sqs L f p A n => 0 < p => forall j, 0 <= j < 136 => f j = stb L j.
proof. by rewrite /sqs => [#] _ _ _ _ _ h hp; apply h. qed.

lemma sqs_zero L f g A n : sqs L f 0 A n => sqs L g 0 A n.
proof. by rewrite /sqs. qed.

lemma sqs_ext L f g p A n :
  sqs L f p A n => (forall j, 0 <= j < 136 => g j = f j) => sqs L g p A n.
proof. by rewrite /sqs => [#] h1 h2 h3 h4 -> h hg; do! split => //; move=> hp j hj; rewrite hg // h. qed.

lemma sqs_next L f g A n : sqs L f 136 A n => sqs (keccak_f1600_op L) g 0 A n.
proof.
rewrite /sqs => [#] _ _ h2 h3 -> _ /=; split; first by smt().
split; first by smt().
have ->: n %/ 136 + 1 = (n - 136) %/ 136 + 1 + 1 by smt().
by rewrite /st_i (iterS ((n - 136) %/ 136 + 1)) 1:/#.
qed.

lemma sqs_step L f p A n :
  sqs L f p A n => p < 136 => (forall j, 0 <= j < 136 => f j = stb L j) =>
  f p = sbyte A n /\ sqs L f (p + 1) A (n + 1).
proof.
rewrite /sqs => [#] h0 _ h2 h3 hL _ hp hf; split; last by smt().
by rewrite hf 1:/# hL /sbyte; congr; [congr; congr |]; smt().
qed.

hoare shake256_squeeze_h (_s _o : W64.t) (_n _k : int) (_A : state) (_m : global_mem_t) :
  USponge.f_shake256_squeeze :
    v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\
    sqs (lanes_at _m (to_uint _s)) (bat _m (to_uint _s + 200))
        (to_uint (loadW32 _m (to_uint _s + 344))) _A _k /\
    to_uint _s + 348 <= W64.modulus /\ to_uint _o + _n <= W64.modulus /\
    disjN (to_uint _s) 348 (to_uint _o) _n
    ==>
    (forall i, 0 <= i < _n => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
    sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200))
        (to_uint (loadW32 Glob.mem (to_uint _s + 344))) _A (_k + _n) /\
    fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n /\ UGhost.safe.
proof.
proc.
seq 3 : (v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= 18446744073709551616 /\
         disjN (to_uint _s) 348 (to_uint _o) _n /\ 0 <= _n /\
         (forall i, 0 <= i < _n => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
         sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos) _A (_k +
           _n) /\
         fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n); last first.
+ auto => /> &hr hs hsb hd hn ho hq hf; have hp := sqs_pos _ _ _ _ _ hq.
  rewrite (fld_at _s 344 348) 1,2:/#; split.
  + by move=> i hi0 hi1; rewrite get_storeW32E ifF; [move: hd; rewrite /disjN /# | apply ho].
  split.
  + rewrite store_load32_eq.
    have ->: to_uint (u_trunc32 v_src_pos{hr}) = to_uint v_src_pos{hr}.
    + by rewrite /u_trunc32 W32.of_uintK pmod_small //; smt().
    rewrite (lanes_ext Glob.mem{hr}); first by move=> x hx; rewrite get_storeW32E ifF 1:/#.
    by apply (sqs_ext _ _ _ _ _ _ hq) => j hj; rewrite /bat /loadW8 get_storeW32E ifF 1:/#.
  by move=> x hx1 hx2; rewrite get_storeW32E ifF 1:/# hf.
while (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 348 <= 18446744073709551616 /\ to_uint _o + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_written <= _n /\
       (forall i, 0 <= i < to_uint v_written => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
       sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos)
           _A (_k + to_uint v_written) /\
       fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n); last first.
+ auto => /> &hr hn0 hn1 hs hq hsb hob hd;
    rewrite (fld_at _s 344 348) 1,2:/# /u_zext32 W64.of_uintK pmod_small.
  + by have /= := W32.to_uint_cmp (loadW32 _m (to_uint _s + 344)); smt().
  split; first by split => //; smt().
  move=> mem safe p w hn _ hw ho hq' hf; have ew: to_uint w = _n by move: hn; rewrite ltc //; smt().
  split; [by move=> i h0 h1; apply ho => /# | by move: hq'; rewrite ew].
seq 1 : (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 348 <= 18446744073709551616 /\ to_uint _o + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_written < _n /\
       (forall i, 0 <= i < to_uint v_written => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
       sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos)
           _A (_k + to_uint v_written) /\
       fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_src_pos < 136).
+ exists* Glob.mem, v_src_pos; elim* => m1 p; if.
  + wp; call (squeeze_block_h _s (u_fld _s 200) 136 m1).
    auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hlt he; have h1 := W64.to_uint_cmp _s.
    have hlt': to_uint v_written{hr} < _n by move: hlt; rewrite ltc //; smt().
    have ep: to_uint p = 136 by move: he; rewrite /u_eq => ->; rewrite to_uint_small.
    rewrite (fld_at _s 200 348) 1,2:/# lea80 /=; split.
    + by split; [rewrite /rate_ok | rewrite /disjN /#].
    move=> _ _ _ _ mem safe hA hb hr hsf; split => //; split.
    + move=> i hi0 hi1; rewrite hr; first 2 by move: hd; rewrite /disjN /#.
      by apply ho.
    split; first by rewrite hA; move: hq; rewrite ep; apply sqs_next.
    by move=> x hx1 hx2; rewrite hr 1,2:/# hf.
  auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hlt he; have hp := sqs_pos _ _ _ _ _ hq.
  split; first by move: hlt; rewrite ltc //; smt().
  case: (to_uint p = 136) => [e | hne]; last by smt().
  by move: he; rewrite /u_eq -(W64.to_uintK p) e.
seq 1 : (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
       to_uint _s + 348 <= 18446744073709551616 /\ to_uint _o + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_written < _n /\
       (forall i, 0 <= i < to_uint v_written => Glob.mem.[to_uint _o + i] = sbyte _A (_k + i)) /\
       sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200)) (to_uint v_src_pos)
           _A (_k + to_uint v_written) /\
       fr2 _m Glob.mem (to_uint _s) 348 (to_uint _o) _n /\ to_uint v_src_pos < 136 /\
         (forall j, 0 <= j < 136 =>
           bat Glob.mem (to_uint _s + 200) j = stb (lanes_at Glob.mem (to_uint _s)) j)).
+ exists* Glob.mem, v_src_pos, v_written; elim* => m1 p w; if; last first.
  + auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hp hne.
    have hp0: 0 < to_uint p.
    + case: (to_uint p = 0) => [e | h]; last by smt(W64.to_uint_cmp).
      by move: hne; rewrite /u_eq -(W64.to_uintK p) e.
    by move=> j hj0 hj1; have h := sqs_full _ _ _ _ _ hq hp0; apply h.
  while (v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ UGhost.safe /\ v_src_pos = p /\
  v_written = w /\
         to_uint _s + 348 <= 18446744073709551616 /\ to_uint v_li <= 17 /\
         outb m1 Glob.mem (to_uint _s + 200) (lanes_at m1 (to_uint _s)) (8 * to_uint v_li)); last first.
  + auto => /> &hr hn0 hn1 hs hsb hob hd hw ho hq hf hp he; split; first by apply outb0.
    move=> mem safe li hn _ hl hb; have el: to_uint li = 17 by move: hn; rewrite ltc //; smt().
    move: hb; rewrite el /= => hb.
    have hL := outb_lanes _ _ _ _ _ (to_uint _s) hb _; first by rewrite /disjN /#.
    have hB: forall j, 0 <= j < 136 => bat mem (to_uint _s + 200) j = stb (lanes_at mem (to_uint _s)) j.
    + by move=> j hj; rewrite hL /bat /loadW8 hb ifT 1:/#; congr; ring.
    split.
    + by move=> i hi0 hi1; rewrite hb ifF; [move: hd; rewrite /disjN /# | apply ho].
    split.
    + by rewrite hL; move: hq; have ->: to_uint p = 0; [move: he; rewrite /u_eq => -> | apply sqs_zero].
    split; last by move=> j hj0 hj1; apply hB.
    by move=> x hx1 hx2; rewrite hb ifF 1:/# hf.
  exists* v_li, Glob.mem; elim* => i m2; wp.
  call (store64_le_h (u_lea8 (u_fld _s 200) (u_mul i (W64.of_int 8))) (loadW64 m2 (u_addr64 _s i)) m2).
  auto => /> &hr hs hsb hi ho hlt; have h1 := W64.to_uint_cmp _s; have h0 := W64.to_uint_cmp i.
  have hi': to_uint i < 17 by move: hlt; rewrite ltc //; smt().
  have em := idx8m i _; 1: smt().
  have ef := fld_at _s 200 348 hsb _; 1: smt().
  have el: to_uint (u_lea8 (u_fld _s 200) (u_mul i (W64.of_int 8))) = to_uint _s + 200 + 8 * to_uint i.
  + by rewrite lea8 em ef //; smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  rewrite el em ei (addr64 _s i) 1:modulusE 1:/# 1:/#; split; first by smt().
  move=> _ _ _ _ _ _ _; split; first by smt().
  rewrite lanes_load 1:/# (outb_lanes _ _ _ _ _ _ ho); first by rewrite /disjN /#.
  by apply outbS => // /#.
auto => /> &hr hn0 hn1 hs hsb hob hd hw' ho hq hf hp hB.
have h1 := W64.to_uint_cmp _s; have h2 := W64.to_uint_cmp _o; have h3 := W64.to_uint_cmp v_src_pos{hr}.
have h4 := W64.to_uint_cmp v_written{hr}; have ef := fld_at _s 200 348 hsb _; 1: smt().
have [hv hq'] := sqs_step _ _ _ _ _ hq hp hB.
have e1: to_uint (u_add v_src_pos{hr} W64.one) = to_uint v_src_pos{hr} + 1 by rewrite uaddc //; smt().
have e2: to_uint (u_add v_written{hr} W64.one) = to_uint v_written{hr} + 1 by rewrite uaddc //; smt().
rewrite e1 e2 !addr8 ?ef 1,2:/# trunc_zext8 to_uint_small 1:/#.
split; first by smt().
split; first by smt().
have ho1: forall x, to_uint _s <= x < to_uint _s + 348 =>
  (storeW8 Glob.mem{hr} (to_uint _o + to_uint v_written{hr})
     (loadW8 Glob.mem{hr} (to_uint _s + 200 + to_uint v_src_pos{hr}))).[x] = Glob.mem{hr}.[x].
+ by move=> x hx; rewrite storeW8E get_setE ifF //; move: hd; rewrite /disjN /#.
split.
+ move=> i hi0 hi1; rewrite storeW8E get_setE; case: (i = to_uint v_written{hr}) => [-> /= | hne].
  + by move: hv; rewrite /bat.
  by rewrite ifF 1:/# ho /#.
split.
+ rewrite (lanes_ext Glob.mem{hr}); first by move=> x hx; apply ho1 => /#.
  by rewrite addzA; apply (sqs_ext _ _ _ _ _ _ hq') => j hj; rewrite /bat /loadW8 ho1 /#.
by move=> x hx1 hx2; rewrite storeW8E get_setE ifF 1:/# hf.
qed.

phoare shake256_squeeze_ll (_n : int) :
  [ USponge.f_shake256_squeeze : v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 ==> true ] = 1%r.
proof.
proc; wp; while (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written <= _n)
                (_n - to_uint v_written); last first.
+ by auto => /> h0 h1 w hw hn; rewrite ltc //; smt().
move=> z; wp.
seq 2 : (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written < _n /\
         _n - to_uint v_written = z) 1%r 1%r 0%r 1%r => //.
+ seq 1 : (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written < _n /\
           _n - to_uint v_written = z) 1%r 1%r 0%r 1%r => //.
  + if; first by wp; call squeeze_block_ll; auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
    by auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
  + if => //; while (to_uint v_li <= 17) (17 - to_uint v_li).
    + move=> z'; wp; call store64_le_ll; auto => /> &hr hi hlt.
      have hi': to_uint v_li{hr} < 17 by move: hlt; rewrite ltc //; smt().
      by rewrite uaddc //; smt().
    by auto => /> &hr h0 h1 hw _ i hi hn; rewrite ltc //; smt().
  hoare; if; first by wp; call (_: true ==> true) => //; auto => /> &hr h0 h1 hw hlt _; move: hlt;
    rewrite ltc //; smt().
  by auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
+ by auto => /> &hr h0 h1 hw; rewrite uaddc //; smt().
hoare; seq 1 : (v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ to_uint v_written < _n /\
                _n - to_uint v_written = z).
+ if; first by wp; call (_: true ==> true) => //; auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //;
    smt().
  by auto => /> &hr h0 h1 hw hlt _; move: hlt; rewrite ltc //; smt().
if => //; while (#post); last by auto.
by wp; call (_: true ==> true) => //; auto.
qed.

(* ------------------------------------------------------------------------- *)
(* State in a stack frame [F, F+L)                                            *)

lemma frame_back (s0 : W64.t) (F : int) : u_add (u_sub s0 (W64.of_int F)) (W64.of_int F) = s0.
proof. by rewrite /u_add /u_sub; ring. qed.

op [opaque] inside (s n F L : int) = F <= s /\ s + n <= F + L.

hoare init256_fr (_s : W64.t) (_F _L : int) (_m : global_mem_t) :
  USponge.f_shake256_init :
    v_s = _s /\ UGhost.safe /\ to_uint _s + 348 <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    absd 136 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_init_h _s m1) => />.
by move=> &hr hs hb hi hf mem safe _ hf2 _ x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

hoare absorb256_fr (_s _d : W64.t) (_n _F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
    absd 136 Glob.mem (to_uint _s) _l /\ to_uint _s + 348 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ disjN _F _L (to_uint _d) _n /\ frameN _m Glob.mem _F _L
    ==>
    absd 136 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_absorb_h _s _d _n _l m1) => />.
+ by move=> &hr _ h0 h1 hs ha hb hdb hi hd hf; move: hi hd; rewrite /inside /disjN /#.
move=> &hr _ h0 h1 hs ha hb hdb hi hd hf mem safe h hf2 _; split.
+ have <- // : mbytes m1 (to_uint v_data{hr}) _n = mbytes _m (to_uint v_data{hr}) _n.
  by apply mbytes_ext => x hx; apply hf; move: hd; rewrite /disjN /#.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

hoare finalize256_fr (_s : W64.t) (_F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_finalize :
    v_s = _s /\ UGhost.safe /\ absd 136 Glob.mem (to_uint _s) _l /\ to_uint _s + 348 <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200))
        (to_uint (loadW32 Glob.mem (to_uint _s + 344))) (SHAKE256_ABSORB _l) 0 /\
    frameN _m Glob.mem _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_finalize_h _s _l m1) => />.
move=> &hr hs ha hb hi hf mem safe -> /= -> hf2 _; split; first by apply sqs0.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

hoare squeeze256_fr (_s _o : W64.t) (_n _F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  USponge.f_shake256_squeeze :
    v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
    sqs (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint _s + 200))
        (to_uint (loadW32 Glob.mem (to_uint _s + 344))) (SHAKE256_ABSORB _l) 0 /\
    to_uint _s + 348 <= W64.modulus /\ to_uint _o + _n <= W64.modulus /\
    inside (to_uint _s) 348 _F _L /\ disjN _F _L (to_uint _o) _n /\ frameN _m Glob.mem _F _L
    ==>
    mbytes Glob.mem (to_uint _o) _n = SHAKE256 _l _n /\
    fr2 _m Glob.mem (to_uint _o) _n _F _L /\ UGhost.safe.
proof.
exists* Glob.mem; elim* => m1; conseq (shake256_squeeze_h _s _o _n 0 (SHAKE256_ABSORB _l) m1) => />.
+ by move=> &hr _ h0 h1 hs hq hb hob hi hd hf; move: hi hd; rewrite /inside /disjN /#.
move=> &hr _ h0 h1 hs hq hb hob hi hd hf mem safe ho _ hf2 _; split.
+ rewrite /SHAKE256 /KECCAK1600 -sbyteE //; apply eq_in_mkseq => j hj /=.
  by rewrite /bat /loadW8 ho.
by move=> x hx1 hx2; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Fills and copies                                                           *)

(* ------------------------------------------------------------------------- *)
(* SHAKE256 on one and on two inputs                                          *)

hoare shake256_h (_o _i _sp : W64.t) (_n _len : int) (_m : global_mem_t) :
  USponge.f_shake256 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in = _i /\ v_inlen = W64.of_int _len /\
    0 <= _n < 4294967296 /\ 0 <= _len < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 400 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _i + _len <= W64.modulus /\
    disjN (to_uint _sp - 400) 400 (to_uint _o) _n /\ disjN (to_uint _sp - 400) 400 (to_uint _i) _len
    ==>
    mbytes Glob.mem (to_uint _o) _n = SHAKE256 (mbytes _m (to_uint _i) _len) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 400) 400 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
pose S := u_frame (u_sub _sp (W64.of_int 400)) 32.
call (squeeze256_fr S _o _n (to_uint _sp - 400) 400 (mbytes _m (to_uint _i) _len) _m).
call (finalize256_fr S (to_uint _sp - 400) 400 (mbytes _m (to_uint _i) _len) _m).
call (absorb256_fr S _i _len (to_uint _sp - 400) 400 [] _m).
call (init256_fr S (to_uint _sp - 400) 400 _m).
auto => /> &hr hn0 hn1 hl0 hl1 hs hsp ho hi hd1 hd2; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 400 32 hsp _ => //.
rewrite -/S eS; have hin: inside (to_uint _sp - 400 + 32) 348 (to_uint _sp - 400) 400 by rewrite /inside /#.
rewrite hin /=; split.
+ split; first by smt().
  by move=> x hx; rewrite zero_get // ifF 1:/#.
by rewrite frame_back /#.
qed.

hoare shake256_2_h (_o _a _b _sp : W64.t) (_n _la _lb : int) (_m : global_mem_t) :
  USponge.f_mlkem_shake256_2 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in1 = _a /\ v_len1 = W64.of_int _la /\
    v_in2 = _b /\ v_len2 = W64.of_int _lb /\
    0 <= _n < 4294967296 /\ 0 <= _la < 4294967296 /\ 0 <= _lb < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 432 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _a + _la <= W64.modulus /\ to_uint _b + _lb <= W64.modulus /\
    disjN (to_uint _sp - 432) 432 (to_uint _o) _n /\ disjN (to_uint _sp - 432) 432 (to_uint _a) _la /\
    disjN (to_uint _sp - 432) 432 (to_uint _b) _lb
    ==>
    mbytes Glob.mem (to_uint _o) _n
      = SHAKE256 (mbytes _m (to_uint _a) _la ++ mbytes _m (to_uint _b) _lb) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 432) 432 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
pose S := u_frame (u_sub _sp (W64.of_int 432)) 56.
pose l1 := mbytes _m (to_uint _a) _la; pose l2 := mbytes _m (to_uint _b) _lb.
seq 9 : (v_fp = u_sub _sp (W64.of_int 432) /\ UGhost.safe /\ 432 <= to_uint _sp /\
         disjN (to_uint _sp - 432) 432 (to_uint _o) _n /\
         mbytes Glob.mem (to_uint _o) _n = SHAKE256 (l1 ++ l2) _n /\
         fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 432) 432); last first.
+ exists* Glob.mem; elim* => m1; call (shake256_init_h S m1).
  auto => /> &hr hs hsp hd ho hf; have /= h0 := W64.to_uint_cmp _sp.
  have [eS _] := frame_at _sp 432 56 hsp _ => //.
  rewrite -/S eS /=; split; first by smt().
  move=> _ mem safe _ hf2 _; split.
  + by rewrite -ho; apply mbytes_ext => x hx; apply hf2; move: hd; rewrite /disjN /#.
  by rewrite frame_back /=; move=> x hx1 hx2; rewrite hf2 1:/# hf.
call (squeeze256_fr S _o _n (to_uint _sp - 432) 432 (l1 ++ l2) _m).
call (finalize256_fr S (to_uint _sp - 432) 432 (l1 ++ l2) _m).
call (absorb256_fr S _b _lb (to_uint _sp - 432) 432 l1 _m).
call (absorb256_fr S _a _la (to_uint _sp - 432) 432 [] _m).
call (init256_fr S (to_uint _sp - 432) 432 _m).
auto => /> &hr hn0 hn1 hl0 hl1 hl2 hl3 hs hsp ho ha hb hd1 hd2 hd3; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 432 56 hsp _ => //.
rewrite -/S eS; have hin: inside (to_uint _sp - 432 + 56) 348 (to_uint _sp - 432) 432 by rewrite /inside /#.
rewrite hin /=; split; first by smt().
by move=> x hx; rewrite zero_get // ifF 1:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* SHA3-256, SHA3-512                                                         *)

(* state [s, s+200) of the caller, frame [F, F+240), output, input            *)
op [opaque] geo (s o n d l F : int) =
     s + 200 <= 18446744073709551616 /\ o + n <= 18446744073709551616 /\ d + l <= 18446744073709551616
  /\ 0 <= F /\ F + 240 <= 18446744073709551616
  /\ disjN F 240 s 200 /\ disjN F 240 o n /\ disjN F 240 d l /\ disjN s 200 o n /\ disjN s 200 d l.

op fr3 (m0 m : global_mem_t) (s o n F : int) =
  forall x, !(s <= x < s + 200) => !(o <= x < o + n) => !(F <= x < F + 240) => m.[x] = m0.[x].

hoare sha3_core_h (_s _o _d _sp : W64.t) (_n _r _l : int) (_m : global_mem_t) :
  USponge.f_mlkem_sha3_core :
    v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\ v_rate = W64.of_int _r /\
    v_data = _d /\ v_len = W64.of_int _l /\ rate_ok _r /\ _r <= 144 /\
    0 <= _n <= _r /\ _n %% 8 = 0 /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 240 <= to_uint _sp /\
    geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240)
    ==>
    mbytes Glob.mem (to_uint _o) _n = KECCAK1600 _r (mbytes _m (to_uint _d) _l) SHA3_DS_BYTE _n /\
    fr3 _m Glob.mem (to_uint _s) (to_uint _o) _n (to_uint _sp - 240) /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
pose B := u_frame (u_sub _sp (W64.of_int 240)) 72; pose msg := mbytes _m (to_uint _d) _l.
(* absorb *)
seq 9 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_rate = W64.of_int _r /\ v_i = W64.zero /\ rate_ok _r /\ _r <= 144 /\ 0 <= _n <= _r /\
         _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         xof _r (lanes_at Glob.mem (to_uint _s)) (bat Glob.mem (to_uint B)) (to_uint v_pos) msg /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240)).
+ seq 7 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ v_rate = W64.of_int _r /\ _r <= 144 /\ v_data = _d /\
         v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\ rate_ok _r /\ 0 <= _n <= _r /\ _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         lanes_at Glob.mem (to_uint _s) = st0 /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240)).
  + call (state_init_h _s (u_zero _m (to_uint B) 144)).
    auto => /> &hr hrk hr1 hn0 hn1 hn8 hl0 hl1 hs hsp hg.
    have [eB _] := frame_at _sp 240 72 hsp _ => //; rewrite -/B.
    split; first by move: hg; rewrite /geo /#.
    move=> _ _ mem safe h _; split; first by apply lanes_zero => x hx; rewrite h ifT.
    by move=> x hx1 hx2 hx3; rewrite h ifF // zero_get // eB ifF 1:/#.
  exists* Glob.mem; elim* => m1; call (xof_absorb_h _s B _d 0 _r _l [] m1).
  auto => /> &hr hn0 hn1 hn8 hrk hr1 hl0 hl1 hs hsp hg hL hf; have hr := rateP _r hrk.
  have [eB _] := frame_at _sp 240 72 hsp _ => //.
  rewrite eB hL to_uint_small 1:/#; split.
  + split; first by smt().
    split; first by apply xof0 => /#.
    by move: hg; rewrite /geo /disjN /#.
  move=> _ _ hx0 _ _ _ _ _ _ v mem safe hx hf2 _; split.
  + move: hx => /=; have -> // : mbytes m1 (to_uint _d) _l = msg.
    by apply mbytes_ext => x hx1; apply hf; move: hg; rewrite /geo /disjN /#.
  by move=> x hx1 hx2 hx3; rewrite hf2 1,2:/# hf.
(* padding *)
seq 10 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ rate_ok _r /\ 0 <= _n <= _r /\ _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (ABSORB1600 SHA3_DS_BYTE _r msg) /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240)).
+ exists* Glob.mem, v_pos; elim* => m0 p0.
  seq 4 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ v_rate = W64.of_int _r /\ _r <= 144 /\ rate_ok _r /\ 0 <= _n <= _r /\
         _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         0 <= to_uint p0 < _r /\
         xof _r (lanes_at m0 (to_uint _s)) (bat m0 (to_uint B)) (to_uint p0) msg /\
         fr3 _m m0 (to_uint _s) (to_uint _o) 0 (to_uint _sp - 240) /\
         (forall x, Glob.mem.[x] = padm m0 (to_uint B) (to_uint p0) SHA3_DS_BYTE _r x)).
  + while (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         v_i = W64.zero /\ v_rate = W64.of_int _r /\ _r <= 144 /\ rate_ok _r /\ 0 <= _n <= _r /\
         _n %% 8 = 0 /\
         UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         0 <= to_uint p0 < _r /\ to_uint p0 + 1 <= to_uint v_pos <= _r /\
         (forall x, Glob.mem.[x] = padm m0 (to_uint B) (to_uint p0) SHA3_DS_BYTE (to_uint v_pos) x)).
    + auto => /> &hr hr1 hrk hn0 hn1 hn8 hs hsp hg hp0 hp1 hq0 hq1 hm hlt; have hr := rateP _r hrk.
      have hlt': to_uint v_pos{hr} < _r by move: hlt; rewrite ltc //; smt().
      have /= h1 := W64.to_uint_cmp _sp; have [eB _] := frame_at _sp 240 72 hsp _ => //.
      rewrite uaddc //; first by smt().
      rewrite -/B addr8 ?eB 1:/#; split; first by smt().
      split; first by smt().
      by move=> x; rewrite -eB; apply (padmS _ _ _ _ _ _ _ _ hm) => //; smt().
    auto => /> &hr hrk hr1 hn0 hn1 hn8 hs hsp hg hx hf; have hr := rateP _r hrk.
    have hp := xof_pos _ _ _ _ _ _ hx; 1: smt().
    have /= h1 := W64.to_uint_cmp _sp; have [eB _] := frame_at _sp 240 72 hsp _ => //.
    rewrite uaddc //; first by smt().
    rewrite -/B addr8 ?eB 1:/#; split.
    + split; first by smt().
      split; first by smt().
      split; first by smt().
      by move=> x; rewrite storeW8E get_setE /padm /SHA3_DS_BYTE trunc8_of; smt().
    move=> mem safe p hn _ _ _ hq0 hq1 hm; have ->: _r = to_uint p; last by [].
    by move: hn; rewrite ltc //; smt().
  exists* Glob.mem; elim* => m1.
  call (absorb_block_h _s B _r
          (storeW8 m1 (to_uint B + (_r - 1)) (m1.[to_uint B + (_r - 1)] `|` W8.of_int 128))).
  auto => /> &hr hr1 hrk hn0 hn1 hn8 hs hsp hg hp0 hp1 hx hf hm; have hr := rateP _r hrk.
  have /= h1 := W64.to_uint_cmp _sp; have [eB _] := frame_at _sp 240 72 hsp _ => //.
  have er: to_uint (u_sub (W64.of_int _r) W64.one) = _r - 1 by rewrite subc to_uint_small /#.
  have hD: disjN (to_uint _s) 200 (to_uint B) _r by rewrite eB; move: hg; rewrite /geo /disjN /#.
  rewrite -/B er addr8 ?er 1:/# or128_of /loadW8 to_uint_small 1:/# hD /=.
  split; first by move: hg; rewrite /geo /#.
  move=> _ _ _ _ _ mem safe hA hf2 _; split.
  + rewrite hA; congr.
    rewrite -(last_block _ _ _ (storeW8 m1 (to_uint B + (_r - 1)) (m1.[to_uint B + (_r - 1)] `|` W8.of_int
      128))
                (to_uint B) _ _ SHA3_DS_BYTE hrk hx).
    + by rewrite /SHA3_DS_BYTE W8.of_intwE.
    + by move=> i hi; apply pad_top.
    congr; apply lanes_ext => x hx1; apply (pad_out _ _ _ _ _ _ _ _ hm); first by smt().
    by move: hD; rewrite /disjN /#.
  move=> x hx1 hx2 hx3; rewrite hf2 //.
  by rewrite (pad_out _ _ _ _ _ _ _ _ hm) 1,2:/# hf.
(* output *)
seq 2 : (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ UGhost.safe /\ 240 <= to_uint _sp /\ 0 <= _n /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         mbytes Glob.mem (to_uint _o) _n = KECCAK1600 _r msg SHA3_DS_BYTE _n /\
         fr3 _m Glob.mem (to_uint _s) (to_uint _o) _n (to_uint _sp - 240)).
+ exists* Glob.mem; elim* => m1.
  while (v_fp = u_sub _sp (W64.of_int 240) /\ v_s = _s /\ v_out = _o /\ v_outlen = W64.of_int _n /\
         rate_ok _r /\ 0 <= _n <= _r /\ _n %% 8 = 0 /\ UGhost.safe /\ 240 <= to_uint _sp /\
         geo (to_uint _s) (to_uint _o) _n (to_uint _d) _l (to_uint _sp - 240) /\
         v_nl = W64.of_int (_n %/ 8) /\ to_uint v_i <= _n %/ 8 /\
         outb m1 Glob.mem (to_uint _o) (lanes_at m1 (to_uint _s)) (8 * to_uint v_i)); last first.
  + auto => /> &hr hrk hn0 hn1 hn8 hs hsp hg hA hf; have hr := rateP _r hrk.
    rewrite shr_of 1:/# //=; split; first by split; [smt() | apply outb0].
    move=> mem safe i hn _ hi ho; have ei: to_uint i = _n %/ 8 by move: hn; rewrite ltc //; smt().
    have en: 8 * (_n %/ 8) = _n by smt().
    move: ho; rewrite ei en => ho; split.
    + rewrite /KECCAK1600; apply (eq_from_nth W8.zero); first by rewrite size_mkseq size_SQUEEZE1600 // /#.
      move=> j; rewrite size_mkseq => hj; rewrite nth_mkseq 1:/# /= /bat /loadW8 ho ifT 1:/#.
      rewrite nth_SQUEEZE1600 1,2:/# hA /stb; congr; [congr; congr | ]; last by smt().
      by rewrite divz_small 1:/# /= /st_i iter1.
    by move=> x hx1 hx2 hx3; rewrite ho ifF // hf // /#.
  exists* v_i, Glob.mem; elim* => i m2; wp.
  call (store64_le_h (u_lea8 _o (u_mul i (W64.of_int 8))) (loadW64 m2 (u_addr64 _s i)) m2).
  auto => /> &hr hrk hn0 hn1 hn8 hs hsp hg hi ho hlt; have hr := rateP _r hrk.
  have hi': to_uint i < _n %/ 8 by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp _o.
  have em := idx8m i _; 1: smt().
  have ho': to_uint _o + _n <= 18446744073709551616 by move: hg; rewrite /geo.
  have hs': to_uint _s + 200 <= 18446744073709551616 by move: hg; rewrite /geo.
  have el: to_uint (u_lea8 _o (u_mul i (W64.of_int 8))) = to_uint _o + 8 * to_uint i by rewrite lea8 em //;
    smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  rewrite el em to_uint_small 1:/# ei (addr64 _s i) 1:modulusE 1:/# 1:/# /=.
  split; first by smt().
  move=> *; split; first by smt().
  rewrite lanes_load 1:/# (outb_lanes _ _ _ _ _ _ ho); first by move: hg; rewrite /geo /disjN /#.
  by apply outbS => // /#.
exists* Glob.mem; elim* => m1; wp; call (state_init_h _s m1).
auto => /> &hr hs hsp hn0 hg ho hf; have [eB eB'] := frame_at _sp 240 72 hsp _ => //.
rewrite eB' frame_back /=; split; first by move: hg; rewrite /geo.
move=> _ mem safe h _; split.
+ rewrite -ho; apply mbytes_ext => x hx; rewrite memset_get // ifF; first by move: hg; rewrite /geo /disjN /#.
  by rewrite h ifF //; move: hg; rewrite /geo /disjN /#.
by move=> x hx1 hx2 hx3; rewrite memset_get // ifF 1:/# h ifF // hf.
qed.

lemma shake128_finalize_ll : islossless USponge.f_shake128_finalize.
proof. by proc; wp; call xof_finalize_ll; auto. qed.

lemma shake256_finalize_ll : islossless USponge.f_shake256_finalize.
proof. by proc; wp; call xof_finalize_ll; auto. qed.

phoare sha3_core_ll (_r _l : int) :
  [ USponge.f_mlkem_sha3_core :
    v_rate = W64.of_int _r /\ rate_ok _r /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true ] = 1%r.
proof.
proc; wp; call state_init_ll; while (true) (to_sint v_nl - to_sint v_i).
+ by move=> z; wp; call store64_le_ll; auto => /> &hr; rewrite /u_lt => hlt; rewrite (sint_incr _ _ hlt) /#.
wp; call absorb_block_ll; wp; while (true) (to_sint v_rate - to_sint v_pos).
+ by move=> z; auto => /> &hr; rewrite /u_lt => hlt; rewrite (sint_incr _ _ hlt) /#.
wp; call (xof_absorb_ll _r _l); wp; call state_init_ll; auto => /> &hr *.
by split => [p | *]; rewrite /u_lt /#.
qed.

hoare sha3_256_h (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  USponge.f_mlkem_sha3_256 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 32 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 32 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 32 = SHA3_256 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 32 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp; pose S := u_frame (u_sub _sp (W64.of_int 256)) 32.
call (sha3_core_h S _o _d (u_sub _sp (W64.of_int 256)) 32 136 _l (u_zero _m (to_uint S) 200)).
auto => /> &hr hl0 hl1 hs hsp ho hd hd1 hd2; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 256 32 _ _ => //; 1: smt().
have es: to_uint (u_sub _sp (W64.of_int 256)) = to_uint _sp - 256 by rewrite subc /#.
rewrite -/S eS es; split.
+ split; first by rewrite /rate_ok.
  split; first by smt().
  by rewrite /geo; move: hd1 hd2; rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf _; rewrite frame_back /=; split.
+ rewrite h /SHA3_256 /c512_r8 /c1024_r8; congr; apply mbytes_ext => x hx; rewrite zero_get // ifF //.
  by move: hd2; rewrite /disjN /#.
by move=> x hx1 hx2; rewrite hf 1..3:/# zero_get // ifF /#.
qed.

phoare sha3_256_ph (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  [ USponge.f_mlkem_sha3_256 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 32 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 32 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 32 = SHA3_256 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 32 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_len = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true) (sha3_256_h _o _d _sp _l _m) => //.
by proc; wp; call (sha3_core_ll 136 _l); auto => />; rewrite /rate_ok.
qed.

hoare sha3_512_h (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  USponge.f_mlkem_sha3_512 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 64 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 64 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA3_512 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 64 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp; pose S := u_frame (u_sub _sp (W64.of_int 256)) 32.
call (sha3_core_h S _o _d (u_sub _sp (W64.of_int 256)) 64 72 _l (u_zero _m (to_uint S) 200)).
auto => /> &hr hl0 hl1 hs hsp ho hd hd1 hd2; have /= h0 := W64.to_uint_cmp _sp.
have [eS _] := frame_at _sp 256 32 _ _ => //; 1: smt().
have es: to_uint (u_sub _sp (W64.of_int 256)) = to_uint _sp - 256 by rewrite subc /#.
rewrite -/S eS es; split.
+ split; first by rewrite /rate_ok.
  split; first by smt().
  by rewrite /geo; move: hd1 hd2; rewrite /disjN /#.
move=> _ _ _ _ _ mem safe h hf _; rewrite frame_back /=; split.
+ rewrite h /SHA3_512 /c512_r8 /c1024_r8; congr; apply mbytes_ext => x hx; rewrite zero_get // ifF //.
  by move: hd2; rewrite /disjN /#.
by move=> x hx1 hx2; rewrite hf 1..3:/# zero_get // ifF /#.
qed.

phoare sha3_512_ph (_o _d _sp : W64.t) (_l : int) (_m : global_mem_t) :
  [ USponge.f_mlkem_sha3_512 :
    v_out = _o /\ v_data = _d /\ v_len = W64.of_int _l /\ 0 <= _l < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 496 <= to_uint _sp /\
    to_uint _o + 64 <= W64.modulus /\ to_uint _d + _l <= W64.modulus /\
    disjN (to_uint _sp - 496) 496 (to_uint _o) 64 /\ disjN (to_uint _sp - 496) 496 (to_uint _d) _l
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA3_512 (mbytes _m (to_uint _d) _l) /\
    fr2 _m Glob.mem (to_uint _o) 64 (to_uint _sp - 496) 496 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_len = W64.of_int _l /\ 0 <= _l < 4294967296 ==> true) (sha3_512_h _o _d _sp _l _m) => //.
by proc; wp; call (sha3_core_ll 72 _l); auto => />; rewrite /rate_ok.
qed.


phoare shake256_ph (_o _i _sp : W64.t) (_n _len : int) (_m : global_mem_t) :
  [ USponge.f_shake256 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in = _i /\ v_inlen = W64.of_int _len /\
    0 <= _n < 4294967296 /\ 0 <= _len < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 400 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _i + _len <= W64.modulus /\
    disjN (to_uint _sp - 400) 400 (to_uint _o) _n /\ disjN (to_uint _sp - 400) 400 (to_uint _i) _len
    ==>
    mbytes Glob.mem (to_uint _o) _n = SHAKE256 (mbytes _m (to_uint _i) _len) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 400) 400 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ v_inlen = W64.of_int _len /\
          0 <= _len < 4294967296 ==> true) (shake256_h _o _i _sp _n _len _m) => //.
proc; wp; call (shake256_squeeze_ll _n); call shake256_finalize_ll.
by call (shake256_absorb_ll _len); call shake256_init_ll; auto.
qed.

phoare shake256_2_ph (_o _a _b _sp : W64.t) (_n _la _lb : int) (_m : global_mem_t) :
  [ USponge.f_mlkem_shake256_2 :
    v_out = _o /\ v_outlen = W64.of_int _n /\ v_in1 = _a /\ v_len1 = W64.of_int _la /\
    v_in2 = _b /\ v_len2 = W64.of_int _lb /\
    0 <= _n < 4294967296 /\ 0 <= _la < 4294967296 /\ 0 <= _lb < 4294967296 /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\ 432 <= to_uint _sp /\
    to_uint _o + _n <= W64.modulus /\ to_uint _a + _la <= W64.modulus /\ to_uint _b + _lb <= W64.modulus /\
    disjN (to_uint _sp - 432) 432 (to_uint _o) _n /\ disjN (to_uint _sp - 432) 432 (to_uint _a) _la /\
    disjN (to_uint _sp - 432) 432 (to_uint _b) _lb
    ==>
    mbytes Glob.mem (to_uint _o) _n
      = SHAKE256 (mbytes _m (to_uint _a) _la ++ mbytes _m (to_uint _b) _lb) _n /\
    fr2 _m Glob.mem (to_uint _o) _n (to_uint _sp - 432) 432 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq (: v_outlen = W64.of_int _n /\ 0 <= _n < 4294967296 /\ v_len1 = W64.of_int _la /\
          0 <= _la < 4294967296 /\ v_len2 = W64.of_int _lb /\ 0 <= _lb < 4294967296 ==> true)
       (shake256_2_h _o _a _b _sp _n _la _lb _m) => //.
proc; wp; call shake256_init_ll; call (shake256_squeeze_ll _n); call shake256_finalize_ll.
call (shake256_absorb_ll _lb); call (shake256_absorb_ll _la).
by call shake256_init_ll; auto.
qed.

(* ------------------------------------------------------------------------- *)
(* SHAKE128 calls that change only [F, F+L)                                   *)

phoare init128_fr (_s : W64.t) (_F _L : int) (_m : global_mem_t) :
  [ USponge.f_shake128_init :
    v_s = _s /\ UGhost.safe /\ to_uint _s + 380 <= W64.modulus /\
    inside (to_uint _s) 380 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    absd 168 Glob.mem (to_uint _s) [] /\ frameN _m Glob.mem _F _L /\ UGhost.safe ] = 1%r.
proof.
conseq shake128_init_ll (: _ ==> _) => //.
exists* Glob.mem; elim* => m1; conseq (shake128_init_h _s m1) => />.
by move=> &hr hs hb hi hf mem safe _ hf2 _ x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

phoare absorb128_fr (_s _d : W64.t) (_n _F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  [ USponge.f_shake128_absorb :
    v_s = _s /\ v_data = _d /\ v_len = W64.of_int _n /\ 0 <= _n < 4294967296 /\ UGhost.safe /\
    absd 168 Glob.mem (to_uint _s) _l /\ to_uint _s + 380 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    inside (to_uint _s) 380 _F _L /\ disjN _F _L (to_uint _d) _n /\ frameN _m Glob.mem _F _L
    ==>
    absd 168 Glob.mem (to_uint _s) (_l ++ mbytes _m (to_uint _d) _n) /\
    frameN _m Glob.mem _F _L /\ UGhost.safe ] = 1%r.
proof.
conseq (shake128_absorb_ll _n) (: _ ==> _) => //.
exists* Glob.mem; elim* => m1; conseq (shake128_absorb_h _s _d _n _l m1) => />.
+ by move=> &hr _ h0 h1 hs ha hb hdb hi hd hf; move: hi hd; rewrite /inside /disjN /#.
move=> &hr _ h0 h1 hs ha hb hdb hi hd hf mem safe h hf2 _; split.
+ have <- // : mbytes m1 (to_uint v_data{hr}) _n = mbytes _m (to_uint v_data{hr}) _n.
  by apply mbytes_ext => x hx; apply hf; move: hd; rewrite /disjN /#.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

phoare finalize128_fr (_s : W64.t) (_F _L : int) (_l : W8.t list) (_m : global_mem_t) :
  [ USponge.f_shake128_finalize :
    v_s = _s /\ UGhost.safe /\ absd 168 Glob.mem (to_uint _s) _l /\ to_uint _s + 380 <= W64.modulus /\
    inside (to_uint _s) 380 _F _L /\ frameN _m Glob.mem _F _L
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE128_ABSORB _l) /\
    frameN _m Glob.mem _F _L /\ UGhost.safe ] = 1%r.
proof.
conseq shake128_finalize_ll (: _ ==> _) => //.
exists* Glob.mem; elim* => m1; conseq (shake128_finalize_h _s _l m1) => />.
move=> &hr hs ha hb hi hf mem safe _ _ hf2 _.
by move=> x hx; rewrite hf2 ?hf //; move: hi; rewrite /inside /#.
qed.

(* the squeezed block as the pair of Spec/Symmetric.ec                        *)
phoare squeezeblock128_ph (_s _o : W64.t) (_A : state) (_m : global_mem_t) :
  [ USponge.f_shake128_squeezeblock :
    v_s = _s /\ v_out = _o /\ Glob.mem = _m /\ UGhost.safe /\
    lanes_at _m (to_uint _s) = keccak_f1600_op _A /\
    to_uint _s + 200 <= W64.modulus /\ to_uint _o + 168 <= W64.modulus /\
    disjN (to_uint _s) 200 (to_uint _o) 168
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op (SHAKE128_SQUEEZEBLOCK _A).`1 /\
    (forall i, 0 <= i < 168 => Glob.mem.[to_uint _o + i] = nth W8.zero (SHAKE128_SQUEEZEBLOCK _A).`2 i) /\
    fr2 _m Glob.mem (to_uint _s) 200 (to_uint _o) 168 /\ UGhost.safe ] = 1%r.
proof.
conseq shake128_squeezeblock_ll (: _ ==> _) => //.
conseq (shake128_squeezeblock_h _s _o _m) => />.
move=> &hr hs hA h1 h2 h3 mem safe hL ho _ _; split; first by rewrite hL hA /st_i iter1.
move=> i hi0 hi1; rewrite ho // hA /squeezestate_i /squeezestate nth_take 1,2:/# state2bytesE /stb.
by rewrite /st_i iter1.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ Sponge_UAGL_Proof.ec ◇
║  kapsam ─ 91388 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  7683ca4fff0928fdc0e90e5186c0126d72e568946283aab0a08af44e95a0fa68ea8fe1c1c54972282ffb5ead5515c1a1da9836aa95ab11a224fc9e749b462b02
║
║  46393d3cc17a278b6f64c933ae7236882549decd85150ecebee912d6652347d29c13e532368f5d919d3b48a949f4e270516738026d07e526eda1fd3e2c3f6d31
║  183721c9ed92989800224d685f53a448c9e08a231c6c3fbc8b3c3102062b12e33356f7e747d099c70f5db4f2c2fe1cb2fab53be0fca311c89e50d745cd3e83d0
║  c59111b4bea636f1b2830f96bde55138e7d87d4ff33b6e4722dd0c5a5997c64596847a5f78b4646b5814d84793970cc3d87e7dcf2b458a55e93853c408881d32
║  daf3f8c695bb752169c4a291d793773570495632a9b6ebe42d2be615ca00f0d44ab7f89c7234269ec377c138d93482ffe59382c782c2cc0e6dbc516fac9cece8
║  25e30107d47331695014732cb515503a2173df49ada3d1df2c4564386a47eb85b3ede969710864be23147674ec19552acbb1ad4664b32987d67a2b720a551243
║  f7fc42b828b05fae08519aacf68c86a71f376f8f7bfb6478ffa02b1043f7604339fba18862a766b1c8d2c169095e4d48f095bc1324da09c76fc15c4166f56006
║  0530e95725ebec5ae6fa5b6e4ec93c74a9135ff7e4d751edac5b46ad474e4886f290023f669b508e4f610720ae53de9c6d7e2f4929ffa1220ed3fcf7be0bb66c
║  75cf78213947c78174f35cb7c0ddc7aa1fabe464f58759f3dec5b8c69e1409ab3a38f3932fd5481c03dff121cd3eb164945d076f594196727d639b0f7a710f39
║  84585d2d6eb27d2a2fc1457db7dbf41419bf50547d80b52ebbe752f4033407babb0246faf6d06ea7cabb5b56ec6e1cd5e72d0e70ca11ff187c54f6d9c2fe075c
║  4f944d03e0ff700439dcceaab697970a1e6c1354f16da66c7430429c7b39030d19580c84374b3734644133c141f845b0c392fa9a03b9b575c6e31b236a0ca327
║  a5c17b44cfee959f0062f0d2f2c3ca3bc490093a437439dba1859af3b4300a876d0a9c750739545461ccc6c8b34e3d5a110d651e31b8831abff368f68b34f32f
║  06120f34c39c3afcbb486737507421611039d120e19a59387365c20286f98ca6048410ebc4fe2963566904550429267846acf8d0d4bcf8c924ee8f34db64ef38
║  4c647aa682e0efbf01304e8cfb6a955c9e0e8ae979a554dbfec177aa0a139437b8729d206f34a3927215fdbb5046936e65e662f841ebe9f368bb20bee639e193
║  c8590e30cef5acde2d709119e5fed60ebe933dccfc73f77cecdfe1b7c8d08ea2f066d686b30b4bb785889dd007e25f69586787cbbec7f1746e5266449147790b
║  cd6403f712c0c1eb8a7af521e68db0ebad313a8c0e552c280fde3241f3f529ece88a259f9abd2dc5cdce0be088953fa89fff88ce80aa8b367ff2d158c7aecf27
║  c40e571c6326d9d82b132b0da313e04cbb979aa40b0dd8a5518fae2d519950efb184e30f9b8249a0dee1f333a3fb127fa1cbf4b535a44972c8ca07e2836e55a9
║  2ba0cd6eb813a2d7a024faf353c848ad98e386fc803518294abbb9b28081c0d0a189d681be27eb17151142d4ab6af45e585b9962e569cb0915541e3e49f5b60d
║  1366bf657f86b39353c712c240a178ed17aad3c9efaf211ce5de1033e92bdec27a6b402289456ae4ff28bb5535c6d7211592ded977edd0869cb029b0f01a2583
║  f276a7d6ac7eccb7e491ce2cd3f0725e8271b7911180b73073ab02a0edc56b84f59369c08447a48f830b51a4c669512b0c36c48e3e05e11c535cb9594e384738
║  43c107a6cdb9956869a02d097f5afe9e094738e73c88900e1abe231674642f9e89bfe61f7c7d891f583365d932ede622a33f13301e2297a4287f8527f99b862c
║  47eda86948e7e01d2d385b0df29acac0ed4d8995a3d31a2ae094238d710a61f829810a09e3cfbc4b7ba02657759ed76e29b71e4b4e0628334f2d182e36310424
║  2e578e705a4da77702e9fe667d76171601f1fb16bd08a4b705f2f73a41e1d618c6ea56be2843dee4268305a02bb79f63fd7a83070666e6ed2e8e6298d8292282
║  844b9bae2515adc9dcf80686e1f37a6946e5f82dd4fb90cf974c15759137979464fc0762af36fbd70ab707c4b9ed42c0d7aee3b5191dd2f194976822920e57b4
║  480c003192058d7e010ce39df3fd6806829ccdb890f773f19f70455e83d0bda8ed9712428e08edcbca9a679a1b1d139228479af43834f68e115d86267f405d02
║  88354e00b73fee132c18ac81984f28e8782b115aae2bd14c3faff5d54cebb1356028b88bdb2bb6ed5f9f73e76fb2b1a2d3f400107f38637534abdb1d573e6b22
║  2fb864282c3723ffbc7fe931bb5eaada02bf338a863bc61a5f321fcaab9f0bbc1d39cce0a0d156ed378dabb590e4592591d8d87e3650b050fd552591c793928f
║  6d2122ea1e6214a26b1b58caaf7255f74f5013e9e3caa37b3a15c21f435a9b383bebf755a2143e4aeac78e047676d3e29c2e8367b99c5dea786116dfc24413cf
║  d36cc9fd21f6df55ece9d6355d9b477f304b325b2ade3a6a316583d1dd3040d63dda819d443d1b154243ee7bc11a65796d01f32131049437ab77d765ec6b390c
║  2fd26cf7a00c4758eb72feb5a937953c2d8e1a8dee3a388a763d1205e97e3de3d5220a4173ed4e9e0ca1c79685fd9f9469721dd36de0d9e97fc74143132c97b5
║  e9ea163176bdb0d717a29e7d744a4fb2483e92e111fec71e510b1c7287d81184c1be57dad50f0f5d71966ac9db52ce58d71c330d1da5b95f958a4d4eebbf6995
║  b4812f75f777ddef9297ee2a763284225a1e64e956f8ab7348eb62a4a9570609c0e22b873b766d966a52e83fced266fcf42465ce72a1dc5b3216a3be319be6a6
║  5ab3a0e779554d5b8e125b1e19b9fbd241baa242282a17714aad677714e5df06ee72cc0f742e6d663fe0cee5a22506cdb8d063721db86a53177211afaa62501b
║  6aa675a3bdddce45b7cf03fd122aea472ac69ddc62f8351f1299a8470948f60cc5c137cbefacfcc19859ff233fb19000d224885b8e773b321c59d5be3f15d458
║  afbf61b1bef37e2630d752c019ccb47672107f4e291053a903e2dde8fb7fb197ec76cc452524c8ef2e8726b48dafdf83a21513d9759fcaf2c0d17818a369d490
║  8ad851be86234d8f24d3ed8310c1927bac0782503c2429cbf6898facb28b35b32e2f3032fdfb6c1099c12aec2df03dc373fbd3fd03d9912dc1a827a84bb64b97
║  89fe7b7f446ab8c7645db97c389caeb45aa51b75de6106ca3ba12d740f26bb950b0d467b270c6f29c253bdfba76ccf3f74a5f25e539d9ea0dd858d08179a017e
║  e7d4cb9321a6f57d0a94b859e43b769940896fbabc9c730093422bec0bb6a189f703b1ef08ab157ac40205cb2d6470b53047c2736e23832554fa67bcd7508706
║  32ac49459a21efaaee2c0e8ac7781e6a97d06048160a51bf93dd6eea942e8a966c9b8d05af0170c727e0b1f2453faf6f5dc682ca654f36d3cc04b151718daae3
║  1f32a955b9f5beb4c59f14c047e142652b7155e04bcd784fed81451399f9098f324bdec6de567e888dab85ffe3c2f5d0e0dceca695ea434d14d389ad2e820fc0
║  bc4091078246935c13670f1670ce1de48d724b153cd221a99153a759eeae7963d7341b5ab38bcf8ab11451b1a8f39a3c6244659db2bf3974d7b509ff8b2e68d1
║  088878e513bbdf38f3894acf1d3b32f1d679964b5e5952aa0f12a99f36589c74fcb41d4ac7a63f4c3f3f77fb4b64efdd638d7eae22ac158ad2c1e47828f4a038
║  6c0c5dc3bf2b5968624d6f0085f846dca5ad16039d06988e3a3b09856fdc2b9c04fc4e1ab59ac070090f993d81bbefe4c514d4efea8b59eb40ef66de16f162fa
║  5712809e31786a831f6a0276566d039c12953fd9d4ab51b993a999b6025849c8d0ae428504c905604be3d99df8d54731969784f2e85c0719fb95d06dd64b49e9
║  d350feb1d6f8e96863c37f6867d39115881cfa908a581109f9c51474344ac4d11614a34665647338404605b6176b33f01d959c08d9cd855dbbc091ab5836f126
║  b053f099b34ad610eed23d392146704f36fbad9c6a565c1d5400733f701f16105045d98f20a84246029319465f77a36705efebfdd613c5a8e77d15116959524c
║  611b9674e6febba304a96c44b5310f75d694df41fd17a9fb3f5c7074793834dfbb5278c8770fdb534ed563555d7f0e0dda8c97b7f58f7c7d79853e6e5f3461e1
║  640c59730acd6384c4aa45f40b075b60c05043ee109c572feee5b8074af76300dc55ee06dc63b576a58fed1601ffc7f88d497d12140403e79a14e3b41f274e83
║  16876734b9a6856ba92d6c493022d5f0ef438b1d36470a863b35444b4b199cc0036777fcca83a4cc60f06fc27fcfffe14fef3aa9104366f21bdbcb4cd6efb75f
║  0f508ecaf0c9e072b111bd82a24531a12bcb709e5a0937978e02af9863715777a572f836127bc251eb29d9c59e01b52b0779eaa4098e51c8891e68a70a7d58ed
║  1a0a8852913f66daec56041dfb45086a360bb3ed24cfd3167f6a5291865d4598a8a17ea1acd6a43ea55fd1bd51e0c7553588e2fe2725d747316437c2820a7ee8
║  ee4f044f72ef18efc86cf44212f96a0c26fc6d16df01c5bee3b3f584075e62bd550f3602f602b5e21b533737cc0c136ecdd7f8594f7604fa3016e2a5882dab85
║  fd193aaaa6ab80a1514cc108fe67c0bf7f8f63ca70be591a585d699a1f28422131c928929779cb0c62755571af35882bc6176f5f96ef41e087b66dc180f24993
║  2eedbe4ed82a519270dc3c8558ee28a6a39fb2cfe96131f4653ed1a063eb957a3b1e304509eeba12484a6ec3bdb12ab6858a52c3588e8f5cb454861879ca5611
║  6a31e7750cfe96de6ab7eefe59abeef60c768effb7685f5a63beeb7ad0b333931b110249e38a38095874ae871d8b7e54136f10f35667b37857aa76820f7df1f9
║  8ca0d732f84bdfb1f3617d7c02695fe14594d6de173e49ff512b505068a71f25bc3ae0f6b2a90a40e1c0bb3ff757eb68125a89f4b920d63eb6f9505dc02ca03e
║  eb0e449e0c82519ab57096adb152cabf244571dd08d6cb6485f16dd6ea78794a903110693a5617cf73d18180eb10a5bdbde02d8569f334ac28ba547a1c01f48e
║  ee2c6b1f46ea86cdcee89fb71f5e3cb9744953b24448f68e749875f992a05aa2e1af1584105d1d2953207955d34aeee0b1ef8d6c4aa4b4a94dccd8b682f8d958
║  2ab93fa05614161d88bbe0dafa939736decbac12e40fb3f9166ed94d33f1a47bc342aec5ebdf19c11dcbf3b1840919b7c74bb679b10547d44d3b97ed97c48cf9
║  938a57eb0d6228322270459c2d065507ad96d90dabfed565c5b8ac553c18b0216e59674a6d0541d426ba80e515c124f2def2fa0c944a280b3fd93f45038cd66c
║  d8a13301f1b3d222dd37d181364df71660bda2567a219606cb9441bfd9478232c1728b25322ba7b71782e3ec87792c530949a93c7f769f0cc0395498cc36b371
║  537fcd303e79aa3f613a6a795860a2030588e5d058a12b6fc8aa1659054b72787e5378b102f7f00e2cb7a0b3c35b1aff6c3f4671563e00efdd48575a6e46b198
║  6568992d53ea317f18dec4c776842c0a0f853c6347c6aea59dda3a632f31310e4144eec44c9b11a75080ed85afc776020a84903200c3d7a1f3956542b6c3a1f0
║  f4d0d27ec3195e018f4777f5ac053e9485b5e424d2b01361b683c107205c9601aff0be4a499d0301c747c429c7274cdef00a2da5f781b71b121bc213b29bfe25
║  683b22213bcf3e36a11ae37a8694a712f3c40fefb38e996872dc3dd779cc3d1bda17e7fafbe0aa6be9e443d05d7293e6dcef226764e42bc80bc286f6e5bbcfa9
║  7ab7e547333e799c5d30c13c8ceabf605adde0f85cb9477890b4b4ee4f7a7a0d4e5f43fdfe2eaf142f89f6183121f935177799da4692d93b723431f4a311b5bf
║  2f5ce21cd9b93765cc4aa17784e8dcd445ef5c085ed488320d2a21bdbb033183d7a8cd2e7a27b71ca3ba7b30e3fcc733c38f2badb9a688b4e5f1961fe69e38c4
║  cc3f1deb4cb7b0a62ff985649e4cc39f69ccd4b67e4f0d1d0ad5715cf52405577c34140bda9c409987027b6dbc7acf0946a8f12908f1b61fa8dd82bf648a1055
║  0b66e8244226f3754ff45dab49559d22da928e09ebbffc510989784be5b7f67781db06071f87ee469c71f695bc20a722a2627da6dbb5bb5da9264a45285efbda
║  14f7ca0bcfd5e4e8e9452e7fb511e976000dc320ba977925c214aab27587814c9ba6ef206e79679a11a1f0367387d3e3d62d68251af790dd63689edce824c76e
║  0ac81e2d039affa044e9555daab4dc0fc3e45ea50f04a7de90ca06c89a894e47b615916383cd8dc16d13855d0241379dd99e59e2bae44a14f5495808c0f749f0
║  ef685056a9b1af9e19dca984a80f650414ed13d1700c6e997be7359b38240970e1f3a8699e4f299e9549e1a1f8f243071c5ab5828dae8ccdba62ee4b746224f6
║  111e5c62818e9baeb4c7e9f030c5eef0f402034353667088b9c0e0fe2d454c79a3f3f7161f38464badc4eefb003d61b2c9ee068eb5bdd6ea0910b2cee6000000
║  00000000000000000000000c111c232c32383d
╚═══ 1 ═══╝
*)
