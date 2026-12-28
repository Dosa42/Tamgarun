(*
UAGL ─ MldsaRound_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* power2round, decompose, make_hint and use_hint of ML-DSA-87 and ML-DSA-65.
   gamma2 = (q - 1)/32 = 261888, d = 13 in both parameter sets.

   dhi, dlo      the two results of decompose as integer functions
   dec_spec      (dhi a, dlo a) = Decompose a                     0 <= a < q
   dhi_spec      dhi a = HighBits a             -gamma2 <= a < q + gamma2
   *_h, *_ph     the procedures: result, memory, frame, bounds, termination *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq.
from Spec require import Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.

lemma g87 : MLDSA87.gamma2 = 261888 by done.
lemma hb87 : MLDSA87.hb_range = 16 by rewrite /MLDSA87.hb_range g87.

(* ------------------------------------------------------------------------- *)
op dhi (a : int) : int = (((a + 127) %/ 128 * 1025 + 2097152) %/ 4194304) %% 16.
op dlo (a : int) : int =
  let o = a - dhi a * 523776 in if 4190208 < o then o - 8380417 else o.

op rngd (a : int) = -261888 <= a < q + 261888.

lemma dhi_cases (a : int) : rngd a =>
  exists t, 0 <= t <= 16 /\ dhi a = t %% 16 /\
            ((a + 127) %/ 128 * 1025 + 2097152) %/ 4194304 = t /\
            t * 523776 - 261888 <= a <= t * 523776 + 261888 /\
            (0 < t => t * 523776 - 261888 < a).
proof.
rewrite /rngd => ha; rewrite /dhi.
have hu: 128 * ((a + 127) %/ 128) <= a + 127 < 128 * ((a + 127) %/ 128) + 128 by smt(divz_eq modz_cmp).
move: hu; move: ((a + 127) %/ 128) => u hu.
have ht: 4194304 * ((u * 1025 + 2097152) %/ 4194304) <= u * 1025 + 2097152
         < 4194304 * ((u * 1025 + 2097152) %/ 4194304) + 4194304 by smt(divz_eq modz_cmp).
move: ht; move: ((u * 1025 + 2097152) %/ 4194304) => t ht.
by exists t; smt().
qed.

lemma dhi_bnd (a : int) : 0 <= dhi a < 16 by rewrite /dhi; smt(modz_cmp).

lemma dhi_spec (a : int) : rngd a => dhi a = MLDSA87.HighBits (incoeff a).
proof.
move=> ha; have [t [ht [-> [_ [h1 h2]]]]] := dhi_cases a ha.
have hu := MLDSA87.Decompose_unique; have hn := MLDSA87.Decompose_neg_gamma.
move: hu hn; rewrite g87 hb87 => hu hn; rewrite /MLDSA87.HighBits.
case: (t = 16) => [->> | ne].
+ case: (a = q - 261888) => [->> | ne2].
  + by rewrite (hn (incoeff (q - 261888))) // -(incoeffDq (- 261888)).
  rewrite (hu 0 (a - q) (incoeff a)) //=; 1: by smt().
  by rewrite -(incoeffDq (a - q)); congr; ring.
rewrite pmod_small 1:/#.
case: (a = - 261888) => [->> | ne2].
+ by rewrite (hn (incoeff (- 261888))) //=; smt().
rewrite (hu t (a - t * 523776) (incoeff a)) //=; 1,2: smt().
by congr; ring.
qed.

lemma dec_spec (a : int) : 0 <= a < q => MLDSA87.Decompose (incoeff a) = (dhi a, dlo a).
proof.
move=> ha; have [t [ht [e [_ [h1 h2]]]]] := dhi_cases a _; 1: smt().
have hu := MLDSA87.Decompose_unique; have hn := MLDSA87.Decompose_neg_gamma.
move: hu hn; rewrite g87 hb87 => hu hn; rewrite /dlo e /=.
case: (t = 16) => [->> | ne] /=.
+ rewrite ifT 1:/#.
  case: (a = q - 261888) => [->> | ne2].
  + by rewrite (hn (incoeff (q - 261888))) // -(incoeffDq (- 261888)).
  apply (hu 0 (a - q) (incoeff a)) => //=; 1: by smt().
  by rewrite -(incoeffDq (a - q)); congr; ring.
rewrite pmod_small 1:/# ifF 1:/#.
apply (hu t (a - t * 523776) (incoeff a)) => //=; 1,2: smt().
by congr; ring.
qed.

lemma dlo_bnd (a : int) : 0 <= a < q => -261888 <= dlo a <= 261888.
proof.
move=> ha; have [t [ht [e [_ [h1 h2]]]]] := dhi_cases a _; 1: smt().
by rewrite /dlo e /=; case: (t = 16) => [->> | ne] /=; 2: rewrite pmod_small 1:/#; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Words                                                                      *)

(* `>>` is LSR: on a negative 64-bit value the quotient is right in the low 32
   bits, and these are what the next LDRSW reads                              *)
lemma shr_low (x n : int) :
  -9223372036854775808 <= x < 9223372036854775808 => 0 <= n <= 32 =>
  u_ldrsw (u_shr (W64.of_int x) (W64.of_int n)) = u_ldrsw (W64.of_int (x %/ 2 ^ n)).
proof.
move=> hx hn; case: (0 <= x) => h; first by rewrite shr_of /#.
have ->: W64.of_int x = W64.of_int (x + 18446744073709551616).
+ by rewrite -(W64.of_int_mod x) -(W64.of_int_mod (x + _)) modulusE modzDr.
rewrite shr_of 1,2:/# !ldrsw_of /smod32; congr; congr.
have p1: 0 < 2 ^ n by apply expr_gt0.
have ->: 18446744073709551616 = (2 ^ (32 - n) * 4294967296) * 2 ^ n.
+ rewrite (_ : 2 ^ (32 - n) * 4294967296 * 2 ^ n = 2 ^ (32 - n) * 2 ^ n * 4294967296) 1:#ring.
  by rewrite -exprD_nneg 1,2:/# (_ : 32 - n + n = 32) 1:#ring.
rewrite divzMDr 1:/#.
have ->: 2 ^ (32 - n) * 4294967296 + x %/ 2 ^ n + 2147483648
         = x %/ 2 ^ n + 2147483648 + 2 ^ (32 - n) * 4294967296 by ring.
by rewrite modzMDr.
qed.

(* power2round: a = 8192 * p2hi a + p2lo a                                    *)
op p2hi (a : int) : int = (a + 4095) %/ 8192.
op p2lo (a : int) : int = a - p2hi a * 8192.

lemma p2_spec (a : int) : 0 <= a < q =>
  Power2Round (incoeff a) = (incoeff (p2hi a), incoeff (p2lo a)) /\
  0 <= p2hi a < 1024 /\ -4095 <= p2lo a <= 4096.
proof.
move=> ha; rewrite /Power2Round /= /smodem incoeffK (pmod_small a) 1:/#.
rewrite /p2lo /p2hi /=.
have h1 := divz_eq a 8192; have h2 := modz_cmp a 8192 _ => //.
have h3 := divz_eq (a + 4095) 8192; have h4 := modz_cmp (a + 4095) 8192 _ => //.
split; last by smt().
case: (4096 < a %% 8192) => h.
+ have e: (a + 4095) %/ 8192 = a %/ 8192 + 1 by smt().
  rewrite e (_ : a - (a %% 8192 - 8192) = (a %/ 8192 + 1) * 8192) 1:/# mulzK //=.
  by congr; smt().
have e: (a + 4095) %/ 8192 = a %/ 8192 by smt().
rewrite e (_ : a - a %% 8192 = a %/ 8192 * 8192) 1:/# mulzK //=.
by congr; smt().
qed.

lemma addr32_0 (p : W64.t) : u_addr32 p W64.zero = to_uint p.
proof.
rewrite /u_addr32; have ->: W64.zero `<<<` 2 = W64.zero by apply W64.to_uint_eq; rewrite W64.to_uint_shl.
by congr; ring.
qed.

op st2 (m : global_mem_t) (p1 p0 : W64.t) (v1 v0 : int) : global_mem_t =
  storeW32 (storeW32 m (to_uint p1) (W32.of_int v1)) (to_uint p0) (W32.of_int v0).

hoare power2round_h (_a : int) (_p0 _p1 : W64.t) (_m : global_mem_t) :
  UMldsa87.f_power2round :
    v_a0 = _p0 /\ v_a1 = _p1 /\ v_a = W64.of_int _a /\ 0 <= _a < q /\
    Glob.mem = _m /\ UGhost.safe
    ==> Glob.mem = st2 _m _p1 _p0 (p2hi _a) (p2lo _a) /\ UGhost.safe.
proof.
proc; auto => /> &hr h1 h2 _.
have [_ [hb1 hb2]] := p2_spec _a _; 1: smt().
rewrite !addr32_0 ldrsw_small 1:/# /u_add W64.of_intD' shr_of //= 1:/# -/(p2hi _a).
by rewrite ldrsw_small 1:/# shl_of //= /u_sub W64.of_intS' !trunc_of /st2 -/(p2lo _a).
qed.

lemma dec_w (a : int) : rngd a =>
  let t = u_shr (u_add (u_ldrsw (W64.of_int a)) (W64.of_int 127)) (W64.of_int 7) in
  let t = u_shr (u_add (u_mul (u_ldrsw t) (W64.of_int 1025)) (W64.of_int 2097152)) (W64.of_int 22) in
  let t = u_and (u_ldrsw t) (W64.of_int 15) in
  t = W64.of_int (dhi a) /\ u_ldrsw t = W64.of_int (dhi a) /\
  u_ldrsw (u_sub (u_ldrsw (W64.of_int a)) (u_mul (u_ldrsw t) (W64.of_int 523776)))
  = W64.of_int (a - dhi a * 523776) /\ -8646271 < a - dhi a * 523776 < 8642305.
proof.
move=> ha /=; have [t [ht [e [ed [h1 h2]]]]] := dhi_cases a ha.
have hb := dhi_bnd a; have ha' := ha; move: ha'; rewrite /rngd => ha'.
have hu: -2046 <= (a + 127) %/ 128 <= 67518 by smt().
rewrite (ldrsw_small a) 1:/# /u_add /u_mul /u_sub W64.of_intD' shr_low //= 1:/#.
rewrite ldrsw_small 1:/# W64.of_intM' W64.of_intD' shr_of //= 1:/# ed ldrsw_small 1:/#.
have := and_of t 4 _ _ => //=; 1: smt().
move=> ->; rewrite -e ldrsw_small 1:/# /= ldrsw_small 1:/#; smt().
qed.

(* ((4190208 - ofs) >> 31) & Q                                                *)
lemma maskq (y : int) : -2147483648 <= y < 2147483648 =>
  u_and (u_shr (W64.of_int y) (W64.of_int 31)) (W64.of_int 8380417)
  = W64.of_int (if y < 0 then 8380417 else 0).
proof.
move=> hy; case: (y < 0) => h.
+ have ->: W64.of_int y = W64.of_int (y + 18446744073709551616).
  + by rewrite -(W64.of_int_mod y) -(W64.of_int_mod (y + _)) modulusE modzDr.
  rewrite shr_of //= 1:/# (_ : (y + 18446744073709551616) %/ 2147483648 = 8589934591) 1:/#.
  by rewrite /u_and W64.andwC; have := and_of 8380417 33 _ _ => //=; rewrite /u_and.
by rewrite shr_of //= 1:/# (_ : y %/ 2147483648 = 0) 1:/# /u_and W64.and0w.
qed.

hoare decompose_87_h (_a : int) (_p0 _p1 : W64.t) (_m : global_mem_t) :
  UMldsa87.f_decompose :
    v_a0 = _p0 /\ v_a1 = _p1 /\ v_a = W64.of_int _a /\ rngd _a /\
    Glob.mem = _m /\ UGhost.safe
    ==> Glob.mem = st2 _m _p1 _p0 (dhi _a) (dlo _a) /\ UGhost.safe.
proof.
proc; auto => /> &hr h1 h2 _; have ha: rngd _a by smt().
have /= [e1 [e2 [-> hb]]] := dec_w _a ha.
rewrite !addr32_0 e2 /st2 (trunc_of (dhi _a)) /dlo /=.
have ->: u_and (u_shr (u_sub (W64.of_int 4190208) (W64.of_int (_a - dhi _a * 523776))) (W64.of_int 31))
               (W64.of_int 8380417)
         = W64.of_int (if 4190208 < _a - dhi _a * 523776 then 8380417 else 0).
+ by rewrite /u_sub /= maskq 1:/#; congr; smt().
rewrite /u_sub /= ldrsw_small 1:/# trunc_of /=.
by case: (4190208 < _a - dhi _a * 523776).
qed.

hoare decompose_65_h (_a : int) (_p0 _p1 : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_decompose :
    v_a0 = _p0 /\ v_a1 = _p1 /\ v_a = W64.of_int _a /\ rngd _a /\
    Glob.mem = _m /\ UGhost.safe
    ==> Glob.mem = st2 _m _p1 _p0 (dhi _a) (dlo _a) /\ UGhost.safe.
proof.
proc; auto => /> &hr h1 h2 _; have ha: rngd _a by smt().
have /= [e1 [e2 [-> hb]]] := dec_w _a ha.
rewrite !addr32_0 e2 /st2 (trunc_of (dhi _a)) /dlo /=.
have ->: u_and (u_shr (u_sub (W64.of_int 4190208) (W64.of_int (_a - dhi _a * 523776))) (W64.of_int 31))
               (W64.of_int 8380417)
         = W64.of_int (if 4190208 < _a - dhi _a * 523776 then 8380417 else 0).
+ by rewrite /u_sub /= maskq 1:/#; congr; smt().
rewrite /u_sub /= ldrsw_small 1:/# trunc_of /=.
by case: (4190208 < _a - dhi _a * 523776).
qed.

lemma power2round_ll : islossless UMldsa87.f_power2round by proc; auto.
lemma decompose_87_ll : islossless UMldsa87.f_decompose by proc; auto.
lemma decompose_65_ll : islossless UMldsa65.f_mldsa65_decompose by proc; auto.

equiv power2round_65 : UMldsa65.f_mldsa65_power2round ~ UMldsa87.f_power2round :
  ={arg, glob UGhost, Glob.mem} ==> ={res, glob UGhost, Glob.mem}.
proof. by proc; sim. qed.

(* ------------------------------------------------------------------------- *)
(* make_hint and use_hint                                                     *)

lemma frame_storeN (m0 m : global_mem_t) (p n x : int) (w : W32.t) :
  frameN m0 m p n => p <= x => x + 4 <= p + n => frameN m0 (storeW32 m x w) p n.
proof. by move=> h h1 h2 y hy; rewrite get_storeW32E ifF 1:/# h. qed.

lemma frame_storeN64 (m0 m : global_mem_t) (p n x : int) (w : W64.t) :
  frameN m0 m p n => p <= x => x + 8 <= p + n => frameN m0 (storeW64 m x w) p n.
proof.
move=> h h1 h2 y hy; rewrite /storeW64 get_storesE size_map /=.
by rewrite ifF 1:/# h.
qed.

op rngz (z : int) = -1073741824 <= z <= 1073741824.

op mhi (z r : int) : bool = dhi r <> dhi (r + z).

op uhi (a h : int) : int =
  if h = 0 then dhi a else if 0 < dlo a then (dhi a + 1) %% 16 else (dhi a - 1) %% 16.

(* the arguments of make_hint in signing: z = -ct0, r = w - cs2 + ct0, with
   w - cs2 in [0, q) and |ct0| < gamma2 from the preceding norm check         *)
lemma sign_rng (x c : int) : 0 <= x < q => `|c| < MLDSA87.gamma2 =>
  rngz (- c) /\ rngd (x + c) /\ rngd (x + c + - c).
proof. by rewrite g87 /rngz /rngd /#. qed.

lemma mhi_spec (z r : int) : rngd r => rngd (r + z) =>
  mhi z r = MLDSA87.MakeHint (incoeff z) (incoeff r).
proof. by move=> h1 h2; rewrite /mhi /MLDSA87.MakeHint /= -incoeffD !dhi_spec. qed.

lemma uhi_spec (a h : int) : 0 <= a < q =>
  incoeff (uhi a h) = MLDSA87.UseHint (h <> 0) (incoeff a) /\ 0 <= uhi a h < 16.
proof.
move=> ha; have hb := dhi_bnd a; split; last by rewrite /uhi; smt(modz_cmp).
rewrite /MLDSA87.UseHint dec_spec //= g87 /= /uhi.
by case: (h = 0) => //= _; smt().
qed.

lemma sext_low (x : int) : -2147483648 <= x < 2147483648 => u_sext32 (W32.of_int x) = W64.of_int x.
proof. by move=> h; rewrite /u_sext32 W32.to_sintK_small /=; 1: smt(). qed.

lemma xor_flag (x y : int) : 0 <= x < 16 => 0 <= y < 16 =>
  u_shr (u_sub W64.zero (u_xor (W64.of_int x) (W64.of_int y))) (W64.of_int 63)
  = W64.of_int (b2i (x <> y)).
proof.
move=> hx hy; case: (x = y) => [-> | ne] /=.
+ by rewrite /u_xor W64.xorwK /u_sub /= shr_of.
have [z [hz ez]]: exists z, 0 < z < 16 /\ u_xor (W64.of_int x) (W64.of_int y) = W64.of_int z.
+ pose w := u_xor (W64.of_int x) (W64.of_int y).
  have h15: forall v, 0 <= v < 16 => W64.andw (W64.of_int v) (W64.of_int 15) = W64.of_int v.
  + by move=> v hv; have := and_of v 4 _ _ => //=; [smt() | rewrite /u_and => ->; rewrite pmod_small].
  have e: w = W64.of_int (to_uint w %% 16).
  + have /= hw := W64.to_uint_cmp w; have := and_of (to_uint w) 4 _ _ => //=.
    by rewrite /u_and /w /u_xor W64.andwDl !h15.
  exists (to_uint w %% 16); split; last by exact e.
  have hm := modz_cmp (to_uint w) 16 _ => //.
  case: (to_uint w %% 16 = 0) => [h0 | /#].
  have hw: w = W64.zero by rewrite e h0.
  have: W64.of_int x = W64.of_int y.
  + by rewrite -(W64.xorw0 (W64.of_int x)) -(W64.xorwK (W64.of_int y)) W64.xorwA -/(u_xor (W64.of_int x) (W64.of_int y)) -/w hw W64.xor0w.
  by move/(congr1 W64.to_uint); rewrite !to_uint_small /#.
rewrite ez /u_sub /b2i /=.
have ->: W64.of_int (- z) = W64.of_int (18446744073709551616 - z).
+ by rewrite -(W64.of_int_mod (- z)) -(W64.of_int_mod (18446744073709551616 - z)) modulusE; congr; smt().
by rewrite shr_of //= 1:/#; congr; smt().
qed.

(* the slots of the frame that decompose writes                               *)
lemma st2_1 m p1 p0 v1 v0 :
  disjN (to_uint p1) 4 (to_uint p0) 4 =>
  loadW32 (st2 m p1 p0 v1 v0) (to_uint p1) = W32.of_int v1.
proof. by move=> h; rewrite /st2 store_load32_neq 1:/# store_load32_eq. qed.

lemma st2_0 m p1 p0 v1 v0 : loadW32 (st2 m p1 p0 v1 v0) (to_uint p0) = W32.of_int v0.
proof. by rewrite /st2 store_load32_eq. qed.

lemma st2_x m p1 p0 v1 v0 x :
  disjN (to_uint p1) 4 x 4 => disjN (to_uint p0) 4 x 4 =>
  loadW32 (st2 m p1 p0 v1 v0) x = loadW32 m x.
proof. by move=> h1 h0; rewrite /st2 !store_load32_neq /#. qed.

lemma st2_fr m0 m p1 p0 v1 v0 a n :
  frameN m0 m a n => a <= to_uint p1 => to_uint p1 + 4 <= a + n =>
  a <= to_uint p0 => to_uint p0 + 4 <= a + n => frameN m0 (st2 m p1 p0 v1 v0) a n.
proof. by move=> h h1 h2 h3 h4; rewrite /st2; apply frame_storeN => //; apply frame_storeN. qed.

hoare make_hint_87_h (_z _r : int) (_sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_make_hint :
    v_z = W64.of_int _z /\ v_r = W64.of_int _r /\ rngz _z /\ rngd _r /\ rngd (_r + _z) /\
    UStack.v_sp = _sp /\ 64 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
    ==> res = W64.of_int (b2i (mhi _z _r)) /\ frameN _m Glob.mem (to_uint _sp - 64) 64 /\
        UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
ecall (decompose_87_h (_r + _z) (u_frame v_fp 32) (u_frame v_fp 24) Glob.mem).
ecall (decompose_87_h _r (u_frame v_fp 32) (u_frame v_fp 16) Glob.mem).
auto => /> &hr hz1 hz2 hr1 hr2 hs1 hs2 hsp _.
have e16 := frame_o _sp 64 16 hsp _ => //; have e24 := frame_o _sp 64 24 hsp _ => //.
have e32 := frame_o _sp 64 32 hsp _ => //.
rewrite (ldrsw_small _r) 1:/# (ldrsw_small _z) 1:/# (_ : u_add (W64.of_int _r) (W64.of_int _z) = W64.of_int (_r + _z)) 1:/u_add //=.
move=> _ _ _ _.
pose f16 := u_frame _ 16; pose f24 := u_frame _ 24; pose f32 := u_frame _ 32.
have hf: frameN _m (storeW64 (storeW64 (storeW64 _m (to_uint f16) W64.zero) (to_uint f24) W64.zero) (to_uint f32) W64.zero)
                (to_uint _sp - 64) 64.
+ by do 3!(apply frame_storeN64; 2,3: smt()).
move: hf; move: (storeW64 _ _ _) => M hf.
rewrite (st2_x _ f24 f32) 1,2:/# (st2_1 M f16 f32) 1:/# (st2_1 _ f24 f32) 1:/#.
have hb1 := dhi_bnd _r; have hb2 := dhi_bnd (_r + _z).
rewrite !sext_low 1,2:/# xor_flag // /mhi /=; split; last by rewrite /u_add /u_sub; ring.
by do 2!(apply st2_fr; 2..5: smt()).
qed.

hoare make_hint_65_h (_z _r : int) (_sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_make_hint :
    v_z = W64.of_int _z /\ v_r = W64.of_int _r /\ rngz _z /\ rngd _r /\ rngd (_r + _z) /\
    UStack.v_sp = _sp /\ 64 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
    ==> res = W64.of_int (b2i (mhi _z _r)) /\ frameN _m Glob.mem (to_uint _sp - 64) 64 /\
        UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
ecall (decompose_65_h (_r + _z) (u_frame v_fp 32) (u_frame v_fp 24) Glob.mem).
ecall (decompose_65_h _r (u_frame v_fp 32) (u_frame v_fp 16) Glob.mem).
auto => /> &hr hz1 hz2 hr1 hr2 hs1 hs2 hsp _.
have e16 := frame_o _sp 64 16 hsp _ => //; have e24 := frame_o _sp 64 24 hsp _ => //.
have e32 := frame_o _sp 64 32 hsp _ => //.
rewrite (ldrsw_small _r) 1:/# (ldrsw_small _z) 1:/# (_ : u_add (W64.of_int _r) (W64.of_int _z) = W64.of_int (_r + _z)) 1:/u_add //=.
move=> _ _ _ _.
pose f16 := u_frame _ 16; pose f24 := u_frame _ 24; pose f32 := u_frame _ 32.
have hf: frameN _m (storeW64 (storeW64 (storeW64 _m (to_uint f16) W64.zero) (to_uint f24) W64.zero) (to_uint f32) W64.zero)
                (to_uint _sp - 64) 64.
+ by do 3!(apply frame_storeN64; 2,3: smt()).
move: hf; move: (storeW64 _ _ _) => M hf.
rewrite (st2_x _ f24 f32) 1,2:/# (st2_1 M f16 f32) 1:/# (st2_1 _ f24 f32) 1:/#.
have hb1 := dhi_bnd _r; have hb2 := dhi_bnd (_r + _z).
rewrite !sext_low 1,2:/# xor_flag // /mhi /=; split; last by rewrite /u_add /u_sub; ring.
by do 2!(apply st2_fr; 2..5: smt()).
qed.

lemma and15 (x : int) : -1 <= x <= 16 =>
  u_and (W64.of_int x) (W64.of_int 15) = W64.of_int (x %% 16).
proof.
move=> hx; case: (0 <= x) => h; first by apply (and_of x 4); smt().
have ->: W64.of_int x = W64.of_int 18446744073709551615.
+ by rewrite (_ : x = -1) 1:/# -(W64.of_int_mod (-1)) modulusE.
rewrite (_ : x %% 16 = 18446744073709551615 %% 16) 1:/#.
by apply (and_of 18446744073709551615 4).
qed.

hoare use_hint_87_h (_a : int) (_h _sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_use_hint :
    v_a = W64.of_int _a /\ v_hint = _h /\ 0 <= _a < q /\
    UStack.v_sp = _sp /\ 48 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
    ==> res = W64.of_int (uhi _a (to_uint _h)) /\ frameN _m Glob.mem (to_uint _sp - 48) 48 /\
        UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
ecall (decompose_87_h _a (u_frame v_fp 24) (u_frame v_fp 16) Glob.mem).
auto => /> &hr h1 h2 hsp _.
have e16 := frame_o _sp 48 16 hsp _ => //; have e24 := frame_o _sp 48 24 hsp _ => //.
rewrite (ldrsw_small _a) 1:/# //=; split; first by smt().
move=> _ _ _ _.
pose f16 := u_frame _ 16; pose f24 := u_frame _ 24.
have hf: frameN _m (storeW64 (storeW64 _m (to_uint f16) W64.zero) (to_uint f24) W64.zero)
                (to_uint _sp - 48) 48.
+ by do 2!(apply frame_storeN64; 2,3: smt()).
move: hf; move: (storeW64 _ _ _) => M hf.
rewrite (st2_1 M f16 f24) 1:/# st2_0.
have hb1 := dhi_bnd _a; have hb0 := dlo_bnd _a _; 1: smt().
have hfr: frameN _m (st2 M f16 f24 (dhi _a) (dlo _a)) (to_uint _sp - 48) 48.
+ by apply st2_fr; 2..5: smt().
have hsp2: u_add (u_sub _sp (W64.of_int 48)) (W64.of_int 48) = _sp by rewrite /u_add /u_sub; ring.
rewrite hsp2 !sext_low 1,2:/# /u_gt !sint_small 1,2:/# /u_add /u_sub /= !and15 1,2:/#.
have eh: u_eq _h W64.zero <=> to_uint _h = 0.
+ by rewrite /u_eq; split => [-> // | h]; apply W64.to_uint_eq; rewrite h.
by rewrite eh /uhi; smt().
qed.

hoare use_hint_65_h (_a : int) (_h _sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_use_hint :
    v_a = W64.of_int _a /\ v_hint = _h /\ 0 <= _a < q /\
    UStack.v_sp = _sp /\ 48 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
    ==> res = W64.of_int (uhi _a (to_uint _h)) /\ frameN _m Glob.mem (to_uint _sp - 48) 48 /\
        UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
ecall (decompose_65_h _a (u_frame v_fp 24) (u_frame v_fp 16) Glob.mem).
auto => /> &hr h1 h2 hsp _.
have e16 := frame_o _sp 48 16 hsp _ => //; have e24 := frame_o _sp 48 24 hsp _ => //.
rewrite (ldrsw_small _a) 1:/# //=; split; first by smt().
move=> _ _ _ _.
pose f16 := u_frame _ 16; pose f24 := u_frame _ 24.
have hf: frameN _m (storeW64 (storeW64 _m (to_uint f16) W64.zero) (to_uint f24) W64.zero)
                (to_uint _sp - 48) 48.
+ by do 2!(apply frame_storeN64; 2,3: smt()).
move: hf; move: (storeW64 _ _ _) => M hf.
rewrite (st2_1 M f16 f24) 1:/# st2_0.
have hb1 := dhi_bnd _a; have hb0 := dlo_bnd _a _; 1: smt().
have hfr: frameN _m (st2 M f16 f24 (dhi _a) (dlo _a)) (to_uint _sp - 48) 48.
+ by apply st2_fr; 2..5: smt().
have hsp2: u_add (u_sub _sp (W64.of_int 48)) (W64.of_int 48) = _sp by rewrite /u_add /u_sub; ring.
rewrite hsp2 !sext_low 1,2:/# /u_gt !sint_small 1,2:/# /u_add /u_sub /= !and15 1,2:/#.
have eh: u_eq _h W64.zero <=> to_uint _h = 0.
+ by rewrite /u_eq; split => [-> // | h]; apply W64.to_uint_eq; rewrite h.
by rewrite eh /uhi; smt().
qed.

lemma make_hint_87_ll : islossless UMldsa87.f_make_hint
  by proc; wp; call decompose_87_ll; call decompose_87_ll; auto.
lemma make_hint_65_ll : islossless UMldsa65.f_mldsa65_make_hint
  by proc; wp; call decompose_65_ll; call decompose_65_ll; auto.
lemma use_hint_87_ll : islossless UMldsa87.f_use_hint
  by proc; wp; call decompose_87_ll; auto.
lemma use_hint_65_ll : islossless UMldsa65.f_mldsa65_use_hint
  by proc; wp; call decompose_65_ll; auto.

(* ------------------------------------------------------------------------- *)
(* Total correctness, in the operators of FIPS 204                            *)

lemma dlo_spec (a : int) : 0 <= a < q => dlo a = MLDSA87.LowBits (incoeff a).
proof. by move=> h; rewrite /MLDSA87.LowBits dec_spec. qed.

lemma p2hi_spec (a : int) : 0 <= a < q => p2hi a = asint (Power2Round (incoeff a)).`1.
proof. by move=> h; have [-> hb] := p2_spec a h; rewrite /= incoeffK pmod_small /#. qed.

lemma p2lo_spec (a : int) : 0 <= a < q => p2lo a = crepr (Power2Round (incoeff a)).`2.
proof. by move=> h; have [-> hb] := p2_spec a h; rewrite /= incoeffK_centered /#. qed.

lemma uhi_val (a h : int) : 0 <= a < q => uhi a h = asint (MLDSA87.UseHint (h <> 0) (incoeff a)).
proof. by move=> ha; have [<- hb] := uhi_spec a h ha; rewrite incoeffK pmod_small /#. qed.

phoare power2round_87 (_a : int) (_p0 _p1 : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_power2round :
      v_a0 = _p0 /\ v_a1 = _p1 /\ v_a = W64.of_int _a /\ 0 <= _a < q /\ Glob.mem = _m /\ UGhost.safe
      ==> Glob.mem = st2 _m _p1 _p0 (asint (Power2Round (incoeff _a)).`1)
                                    (crepr (Power2Round (incoeff _a)).`2) /\ UGhost.safe ] = 1%r.
proof.
conseq power2round_ll (power2round_h _a _p0 _p1 _m) => /> &hr _ h1 h2 *.
by rewrite p2hi_spec // p2lo_spec.
qed.

phoare power2round_65_ph (_a : int) (_p0 _p1 : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_power2round :
      v_a0 = _p0 /\ v_a1 = _p1 /\ v_a = W64.of_int _a /\ 0 <= _a < q /\ Glob.mem = _m /\ UGhost.safe
      ==> Glob.mem = st2 _m _p1 _p0 (asint (Power2Round (incoeff _a)).`1)
                                    (crepr (Power2Round (incoeff _a)).`2) /\ UGhost.safe ] = 1%r.
proof. by conseq power2round_65 (power2round_87 _a _p0 _p1 _m) => /#. qed.

phoare decompose_87 (_a : int) (_p0 _p1 : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_decompose :
      v_a0 = _p0 /\ v_a1 = _p1 /\ v_a = W64.of_int _a /\ 0 <= _a < q /\ Glob.mem = _m /\ UGhost.safe
      ==> Glob.mem = st2 _m _p1 _p0 (MLDSA87.HighBits (incoeff _a)) (MLDSA87.LowBits (incoeff _a)) /\
          UGhost.safe ] = 1%r.
proof.
conseq decompose_87_ll (decompose_87_h _a _p0 _p1 _m) => />; 1: smt().
by move=> &hr _ h1 h2 *; rewrite -dhi_spec 1:/# -dlo_spec.
qed.

phoare decompose_65 (_a : int) (_p0 _p1 : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_decompose :
      v_a0 = _p0 /\ v_a1 = _p1 /\ v_a = W64.of_int _a /\ 0 <= _a < q /\ Glob.mem = _m /\ UGhost.safe
      ==> Glob.mem = st2 _m _p1 _p0 (MLDSA65.HighBits (incoeff _a)) (MLDSA65.LowBits (incoeff _a)) /\
          UGhost.safe ] = 1%r.
proof.
conseq decompose_65_ll (decompose_65_h _a _p0 _p1 _m) => />; 1: smt().
by move=> &hr _ h1 h2 *; rewrite dhi_spec 1:/# dlo_spec.
qed.

phoare make_hint_87 (_z _r : int) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_make_hint :
      v_z = W64.of_int _z /\ v_r = W64.of_int _r /\ rngz _z /\ rngd _r /\ rngd (_r + _z) /\
      UStack.v_sp = _sp /\ 64 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
      ==> res = W64.of_int (b2i (MLDSA87.MakeHint (incoeff _z) (incoeff _r))) /\
          frameN _m Glob.mem (to_uint _sp - 64) 64 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq make_hint_87_ll (make_hint_87_h _z _r _sp _m) => /> *.
by rewrite mhi_spec.
qed.

phoare make_hint_65 (_z _r : int) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_make_hint :
      v_z = W64.of_int _z /\ v_r = W64.of_int _r /\ rngz _z /\ rngd _r /\ rngd (_r + _z) /\
      UStack.v_sp = _sp /\ 64 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
      ==> res = W64.of_int (b2i (MLDSA65.MakeHint (incoeff _z) (incoeff _r))) /\
          frameN _m Glob.mem (to_uint _sp - 64) 64 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq make_hint_65_ll (make_hint_65_h _z _r _sp _m) => /> *.
by rewrite mhi_spec.
qed.

phoare use_hint_87 (_a : int) (_h _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_use_hint :
      v_a = W64.of_int _a /\ v_hint = _h /\ 0 <= _a < q /\
      UStack.v_sp = _sp /\ 48 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
      ==> res = W64.of_int (asint (MLDSA87.UseHint (to_uint _h <> 0) (incoeff _a))) /\
          frameN _m Glob.mem (to_uint _sp - 48) 48 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq use_hint_87_ll (use_hint_87_h _a _h _sp _m) => /> *.
by rewrite uhi_val.
qed.

phoare use_hint_65 (_a : int) (_h _sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_use_hint :
      v_a = W64.of_int _a /\ v_hint = _h /\ 0 <= _a < q /\
      UStack.v_sp = _sp /\ 48 <= to_uint _sp /\ Glob.mem = _m /\ UGhost.safe
      ==> res = W64.of_int (asint (MLDSA65.UseHint (to_uint _h <> 0) (incoeff _a))) /\
          frameN _m Glob.mem (to_uint _sp - 48) 48 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq use_hint_65_ll (use_hint_65_h _a _h _sp _m) => /> *.
by rewrite uhi_val.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaRound_UAGL_Proof.ec ◇
║  kapsam ─ 26380 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  6d95cc29eebff3f7f22b3f79f240cf18cc58ca74b5b112b7bce3c0ea0373bbeb05e105edff9e9760f4e7096eb64c149c0302007ce1d1f089ba284127a5337605
║
║  0d215837e583bbf917e2a6bf6312d28ac7732fde2dba011afc96b41c6e30851d156dbab83febdacaf73e931f9c68e1e7e7b82c6dc222a57ce806d6ec0c513d7b
║  5d125c091b127bb802372ba558d4fd2c8927378741057be01c2ec1e38a49c4f423015c08e6e7454cd1d7d64d9678955ed5f19982b6a2e64b75de7205ead1ae01
║  4e3ac871c4c9b3e5f33c4cb0f8a35b1cf0b55dd3947666437648dac4c8f26dc1df6ab74337b9392f9ec6a1e9dd20cbe442ed62bd26408cde7deb0c5a6d7249a9
║  7064d36c0d7af7ff659e3e9d3687dab5434e9024880831cc9bb022da611273de76bf20bc87ace4e3f31aba998419c69454e2deb3c70e1f80e9db144e23b48282
║  e4e59a9b65e1accd2c297d5eacfae4a87182ee64381f706c97399e875f3d9fa8daf67af508cc6f49dcdac9f3c4397268b0ddea6aed8ecb4397ee647709435465
║  41a6f43e839e5203609e004d57300db6c7d9ab24a85fe92dcdf98e7faa9e781404e33ef89234eca8facb0358fd55c017038ed8048c79984eeb840a6542101b64
║  be75f9a9f2822c0e4b69b22609cb99d4c520dbb8097fef5a8cfc0436d61b6107690bee91ea91dfa094a965a4b1428fb3dd17a255c4b41651cbb2618eefe906bc
║  ab74b8ab8790cabd9d1c00cb2aff5888af8ea7d9f9ed542c6ff27541417a4094a162df59c734415fcc21e59b69c73520bdf3499ae00ee07acc3e86d1027e9a8a
║  ac1e304b6d90379007142b52b75e19a8da32d656d3b1d9340cf3fb88b38f09fe6cece8da5c60ae78c113af739f48a1dab9379e7d5bbe3d1ff897d77ea29cbab3
║  5c6ff5a75c16e156a16f4a08c2f9a144698270f0dcc86fd9af89cc74683f57f1473d831a245c6c81a4a02db5f7ef882289579c0057e1d203e34fbcd51725c4bb
║  a4c8457afc5dba54a91eb94160b83784bc063c2f1416606147c8194866636b3af52903a4bd4818bcea97c9acdf53ea413353368036c33fd8c909a361f080dd8d
║  c380a095aae7361ccfa451096bb730eca659b10827dec4c1127da82070e99937b8c19a3a334d79e6c127d67076f95bff12138725b1a06db981e6885ab256c224
║  f62e7d0d62eea5674c6c9ced83a72d6303b2b881e3d68af4287c0dc15935c6a4ecd16bf32184ad96b46f91b596c806b3f2e03b10d6f7fdb1011318dde5667c28
║  cc2317208e417de7cf86e56cd02663295792f31060a82b3388ff0210c4b46dbae00ad2c09001ab05b0541b105398ff3aebe908942139ca57ebd4a858f3406990
║  b6109818eeb488ae3578abf2e490ba6f00f7701d46cf443103051e0c86c3c74b174e66137a4f3281273164ccb70341540fc14438462028801d2b85a582d7c017
║  3a81204df27aabaae7d77b235725e83d95d0426d50fae2a001815fa132777d671c727152d28d4719222b9f69cc35b38635d7df74f5cb7846438d46a4d6421daa
║  887c41e3afac511b02c3dd052f22c138b6a4e150595264eabd9ab2cd91ecd1f3e1537e1ba2561d1fc1b1255fd242293ac36fb20b322095771ec4149460dd65b3
║  4c7686dcb2b90b1695c45b881b88ff869378c72f89dc9f0b3b6f49013a3c8150f86733e7e98f6d342cf6d73e4806facdb23331cdbb03bdc9e51b9c705e3ca506
║  1bc7b6e1d44de36945756b5f551d2be04f6943873ca4fb722bcebb8509f5c25cad4b370be50b16a7852022d035aa442788cefaeec5dbdb5f73158a251ec535de
║  18c3dbab3b9ac084639fa1d2a67d365095cf8377e7b13047ad714565af1217199eeb1a9dbfeb408bee8cc2127acb826600656b62070328d0e45adef718738da7
║  3937ffec972accac244cf929d619a07ca8684d395a2e2c21a6780a6bf3c5563c14a8a5800e5ecbb44609f8dbec9c7b58a64251ca06cb49e94b2c8f512a172b7e
║  b5f6a52027c4683df32da2a0e8f2ddf1f461f155086cf5ff51d8612fb8d0b29312afef33bec510f31e08c30607df171eeae39a6067497335ced014767b26a0b8
║  717739d9fc556bbc88c5653a1edb7f1c0b52e02739a4668af127ccc50b5acc6b7b6ac3d7cf4b68de0ed6d32e980e9e0f21254ca8049037934c117dbae38f6647
║  90ad8844df0453360d9a75b6ba7e3c136cef18c221a32feb704dec48143a76b88551ccdce77aa87ff69f7f95bc73c3f2f378a020ba60057b3f7dac6d9a44dde9
║  db6246e992df2a3bb684ba267a6715011fac820b92dd0eb47c96284605c785b914e6f14202ff0c72a0d81c160f9dcfa87ea5981be278900aa49b1b94dce50b4a
║  a27b75f6bac37897c52e8128eaad8702db63c70cf437f9c5c50f15f61fe9ca2b23cb720423a54d7656c048792024998a875ca4467e789c552de5e5f76bb8749e
║  84b41cbc82677292f5f1b22067309c2ffb63e0ffe8d4964ff298472e5d8d64d08d7d9eff3b10603030556f4a8040ac17ef237d0cfec048bf2f653a4d7db0e1e2
║  8ed0e82785bb54a1f01b29bf5efd7d55a43f7eb707eb1dc98e01ddfa7298145e5725fc15c23f4ccfd7b24ef3de88c4ab027c2a624e96b008834740aa634d34e9
║  a3b0dcd32ba2c8017a023e25abd67bfffab23402d96498a1988d8c56e5e9df1c62699ecf681173433f0fdda6bca45a5d819eddf5fb275af9eced366837501879
║  ceb735751cfad4492392fd65b9f1c3f21ada0f4855825fb320cc60dbf716ec6d2b030462ed4ad1d5d349ff3442a71aaae79d8b628c875f4ba73232a820c52ab7
║  230302b450aac6724f6741b514f3075f81a6441d73b1fe1aee6e7e47bb83de3651daed12231b5fcf5f7b00ddb3b31fac0c83256200bfbe8e594bb6307a373ec1
║  cad439861fdfb73793695db6be674085bb55768115015747c5b3112d0943112588448305beed137d8180ebd91121532b1822dc9f46550cfbab4a2f54d76db680
║  f8aa5820065d3f7879b1cd0774af7112be65bb9858fc87db3e24a93c26aeb71879c073b7c226b9ccddf19a22d24295e71cb4494803d937d1e2f599f5071fbfd0
║  e0ccffc3c07d12e741f86d39b428285d935ff294ae01de2b04bdaab3b7073aca447235d82d8c533a4db124bea3db14baaa30ddb8637a8d0f18f3f405d801baaf
║  cfdc4fe1a8602f998fbf473b4f182354b584d813933c66d598aff003e2655fdf21ff9ff5950f4b12306cbddb84076130f0ef620b2b073ca335407ba374fb2495
║  c0f1443c5a20b98fc3fea2ee3e7ea41af4c2847ada6108bf70c2b3eff0f3198b52b89aa7f3bcac54b7eef6494864b76a88ca8e80cdabceb00a337d431f26a22d
║  10d4a8e1d331b3ab5b43b637c584092b02fc7f625abaf6330645e1c6fb1d970d24cf9a7e0806e3a4999476e204a4c1aaf554379c09b0d7896f490fabd0b04f7f
║  b7dd275f57b37657fe3936187391454f5fb064fa0118aa827404835b3ddd56437902ada7a98b4face735120855bcebef0befe50397af31f200f021d98cb0eb9d
║  8fc6bfa9875452cbd9db7b65a828cd94d32ed1da6c687df2f393b6c01411901f2d323d67f1b0c9e39f75d620d41a01f9e28119a900cb0c9583b4ac35485597e7
║  daf1e6f86ef18d108ffd0d88b857a5b23f40b5516c74841593d3b8d159c1925350ebf453eb115d97a0cfacf15b2d318cfb721d60e7a37d9f87b8d0fd955e2e9b
║  960947cd11eb47575a7ba4ca48a6c54a35e0965d6dae685619d97396315575e751b86be84d028980e56dff0c373ddcf468dd61508d429e2a25e53938504068c4
║  2ebc4071e21618da5398da0efba7e4c2f06b0b0618c6353cbdc8329d6e4e6006088daa7b9e827ea00820794dc1086c9f44a7f1811eb0bc20ac31b00b66638991
║  cf5acfe8cfcdbb22a0e958d7369adbd9016dde04122a9979b080a3fdf5fe5bef8ba7633f27c0cf16f9f929510ea0d529fa180930778c8495fbb999b9aa9ee496
║  20ca6b8f88bd628207d50e70592188e70959b3bb0acddf72f49e21a8b32663a576e8663cb37c1e3ae5df56ff5fa6beaf55d47e8aa1540f2e945426e8ccbaeb35
║  c9b84d6663e46b6d70b2c78ec50c4a626471e34c3991bddeddb987a913d111016656d7f7f20dd9f3d89199a1096bdeeff5d96b8627336b4e4f7333e38338a71f
║  fb8ae0a58dac1e7d68dbe43f08d9c757a89bd181902c80377527d366eda0fa866a65ecee26dba37ac8ac63cfffa08dd262b5a03047e24875eb6a814712f53ce2
║  79ab3a13111950af70061941e04d2f2fee7b661d67de3cbe2be988ed9fdac36d25471df28f39790e00cc9bbff72c0ee6844db0efa3204699dac9cf59b56f1c3f
║  eaa5526c52936f804b92bd67c5969a2b77252af1c5ea8611b3eb6cd13bfad83d2b301234ed6575333e25818ff1549cf7d0700a2565fdf75c3dee6dba741c3a3a
║  793c124047f2ca309b5ee39a40b2e7b3ee334366c236e447fcaf4077cc703e99f3fd834d9cbf5be9ca377c328580ea330d0f871092bc02848fab3514fd1fd364
║  10b5f76cca9d396512a67f3c8ae11084305da21463045a7902ea45c5afdb136276843ffe41e61577032e2962b366ecf4b73354f3aa1907835a927e250c4449a6
║  0e7c22472eea62f2e06b07e72c6dd474eed0d83c3f5bbd62962dad0d5a66a3fa40f43141e4928a4628ce38df51b386da1420cfeda931c5b4fa444f34cbf88727
║  541dfb7c9ece3928dfd879bc37bc583cbd6ab3f982d85fe1f908bc7bf7c63056e2ca178786119e4783522229f139f1282a083f7ce673d61001296855bd4a81b2
║  b38c0f1e4399c7c266f73e2579a5e5fe8373c06e60e7e44af6c02bd5124fb4bbc8630a9833ee7f88f7a561d90f2516593236c4185de8f4d74a0b9b90fb916ceb
║  555c0c7263fbb2afbf194c1d69440d5393c6085803fd1489b27dfe685757c125a70232481e4efe42813467f3a3abadf449ba08a5e61eb410a313548aa3818b6e
║  640e49a0ca23944e3f771a03e35e170547926ede1653f5fe7bace88672d92d862bedc698cd521a4264fdaad831921b485b19ee4b4b30cc0c676507802f15cb5d
║  e12e9f5dce7289fda081f7ff37462caccb80b29f1e40aed9128350300bbe75fcbfbdd52e3cca80b9417f68eb895e18cad4ed6f976e0c099dcb60c8ef592315c0
║  ea960c3a898da3539f975ca111ee9c09f84ace0b428fdcef876b17cefcc645bec4512d787966aa48ed895a1d08ce519dee3192c7d714a55020a1c0b2587de0e0
║  ee10c0ebb8450ca64cf2c8f9ac7b8b911c932262bfaaa114d79648dd1c0220bd3736c16e80b66da8da9fda192fe8c77f7e055202b6c3626d6e4ef6a7babaa6fb
║  2ff8f9123cca8724b960bcb646e09f11d3b6927b48fa489fc57431e26d45137bbbd0800c22cd4f67d91710fc792f2e97c3f68577f59813e1a0f9dd595c7eb718
║  e800c477f5a267da9ef6f07c88bda3cae9ae611040526cc676501d3e2833209883da013e52977c8f740821814732d9b98909f0d1b288c65676017cdddda67808
║  cac09521647b0d5af13490f958529d25fdb9a26f80d57a809b91d3d0d4f094178f34bb2b09a17a18e2f13601d36c3d85857230801de533d0ac701acf70ca6d31
║  0c1f88501152c5f3ccba4c35e6f22f4e9ead1de5770d6e7fc7b63dbc4b0dc340cfad9e64c4aa14799ade0965980fd31f2cafa9875cd116e91f6c68636cbe8a3d
║  47307b2fa2d92fcf92e02e0a572cf1c3e866304a87b4d64d4a24003c124be0c54656f1b13dac7dddb860c50f41ca467f14540764c893c24cb2edaeedb52b5105
║  43878672c7c7c375925b8865d69591f4b24ce5bb5ae9ef894d3b62682f7ba64ab4594cda92a8ac59445e3cfdb6f9f9911aa783783cd34ef66885a70e2a56f41c
║  3cb0d78f43191cce4529895b852cb7c5bb600c167d992ff6ddf27e3077956589e7ce09a64fceff850e23cc90965eb1c1b713891b22f9c7a8dab275a77e2a612a
║  9f0743e9e1dcba7a40916294703f5b6c9ec778276337fcb81aeb91dbff46119d9706f79d302775123fced9b63f206f9c4341927e895174ac714d02881f45daf1
║  e24c7813be7391f07f732cd6a5109e9f4a01093eede0d4963205e2cfc63ff4abe738d3724dd3338d8875478135e48bad8da7ec468f78387aa4b51aee98314448
║  090d2fef38e35ba85e66f0083433af6609d6b6ae8ef70fb7750237044d00195c2d40a3c85b9f72695612a159db0698bf4d9d87964852abcd6f270fbf94e47171
║  7a6706deeec4b6db4861ed32b5a3d868e1579996403b8659f73d25fc90678f0c00a061699758613eb18c95f16faeea2aeeb628de90c9333bb05bd9845c80f58e
║  0e7c313f7cbf4cbe1a670fc44f77d7729a8a57b6b95c276ca959ffd641c10007b2ec799262dc2df4ccb554ed0ef7b0f24639ce5aa8c8834b3f41f53185f19aaa
║  16062676c389fe83238be8997d53da289bbbf8dd9bc54b399393f5ea32878b8daa6f14feadcb9760fbd8ce97c812770654f459c0d5b693a340415f98f7c8032c
║  4e516693979b9ecf2d4a80d3e3071f3948568aa2b6b7c60506181a2021637478ca1f6c89bcd8dbe653de084fa8c5db0000000000000000000000000000000000
║  0000000000000000000000080d172124282a2f
╚═══ 1 ═══╝
*)
