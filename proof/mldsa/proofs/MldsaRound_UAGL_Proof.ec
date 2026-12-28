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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  77974a78fe12af8c941f0c26521e51b867b3a7172c6ba83dd329ed4ccb078cb7604ac2308eb1ba77c21a1be4e1d2ecabedafe001d690beed88d61d3f8923b205
║
║  d0a1e24f7b87c4a2a37af150f7b2ac1dfbf729f6e1d9fefcd84f0a805684e4c916d0622cebecda7be5db8fc76d92c2769cd08d7ac84fc5e98e2f5d1eae7869e7
║  82766a706a57fcdde016dc84d3d293e764c48735f5047834086ec4525664e39708c1557434cf9c424e4e5e34437d739517a7f3b4ac0e4058b4f39c7b126c9c46
║  65a5705c0c6a6ea2469af7c3fcafb5cea6c7cab3b62b2cbc4f59588fb42a85a00aeb6ab91016d1b7a91d8124834fad838cf0716f2cf790dcd22f1d26eace4b52
║  ccc9a5aae7f11aeda0b945abe9f270a59ecb3e0cc40cba799496c8d96b78ac073d3bb6debc2ef5b897c276dd018d61ca4ed42084d39f9c9167025e4ebd1bcaf5
║  c4bac37892bb359a3f7a9aad4cd811aa2a614d404d2562194238fa674f454c4149b3b1994ce4e6f96439e4e8ab42a6f09aa4ccbb781e32dc4b1e1ad3a007f5a4
║  b393eff7a04044fee267e52755bfaf2e0a6c09135f512e5a70ed7cbb56656641ffd6d453041127b599064e4c85fbe32d66ff8e887d624fef863c84224d234014
║  7b2cd9b39e7bcaf17252872f06919d91d790511af5ac49568448726829fba6ea7dd78fe962458113fcd401a66a8145beb7e6e72a8e566719ad3b5b9b9dddcc4e
║  4463af01f1c0d3b90fa9f1adbea22fc341a2d28ec3287bbd45e1c59e49bddf91b8457905aa7c42b863b918520d4e137cd74def7854ae9e66524daf1b5c1f4801
║  2709c5b45c58a30feb78f2ff9917739d60937595106e4c05d924111b27676ca7e3c7ab9f2fd7fbcf058a7fe82aa0612b32169625939be79e45f7395e8a7677a2
║  383a54a9fbb80d7f50ad2a7a71ee6a94a99966e506ac4580e51cd33c6651d09a2fb0629252abbdb19bfb491b19bd785495967b4eadb804822be9edb87637df52
║  8c48ef5bb0aa9bb6a688e246ffd25a7327c0050848a2bf5d85368b25c09ef5b9c79d55861660df992fd3e59b04934889efab601baca2591c35a7a15313e8cd99
║  2b2bc16697fab7dd69e051dde0e08796c543faba38a50450873ab8b955c004f0c2eac7231bb0655688f23cb9596df3fa8669150a76097e9a4aa8933024324ced
║  0b7be1c947aaabb6cc99b0ccd9b2dc317fc82dfcb60fe8746cb247be315416165b2797db7203afe7b626b188b9e490d3dee94e2942503b6cc091ac40090c8a58
║  5ae6943f69908c77cb2b0cdebab5dd621e8f9be9ab19a035c968c2c6d06ef94d7374ea9b8d5bd619d5969760fb7a5a175bafe76b07d1903b76f08a4b1f649737
║  dd5af2cfcf2d52baee53539c97d2453fb6df33cd1505ec341df922d3c716f80a69fad04499ef626676a0d48e92889c55b71fa7f5f3757353b5134e73043ec5f2
║  c5f2f7afe3f9cb0143fb95619829140007cc54889dc656ed03d21dab396131339cb786067ea301b79d14078565c065e18eac7df8adb36740617cf25cabacd213
║  0f8bf6401655f33800db01e9fd6e4ff0b20ac1b92b035c47f964b4e318ffa0d7be005293b0ba668853e50d81d1a937291a8bbe2b0ae2888a3f7bddd434706a28
║  2bf13d7d447365e34c52452df4556626bd47b2b3d34095910b0fb670f72cfcf5d47e3990dcf050d2e638688bdc4c65c2c018973d648ed182562a407acce21f63
║  ccef445b8f9c4dd2f5138b2f0797786371da48ee7772c9b79e7c3fa4e343efca05bf13853627722bf888032d9e1703dc70b015d082ccde833b1d396b6ec04349
║  85dee979bd0f4c246e4b1a57fd22f41dad46511c71da6f16aca1ad9eb019f39cae18363abd32b26ad4f2beb115fb62248be95aed58505db7376ee83b93415d67
║  13d9e58d9de07048ff4c3dddf3d303c2aa9286964d4b5733d4cfaa6f7a5edf8ac17c84c32013742be3826e1e457a52b33ebecd35782d09289aeb01217956ef34
║  49f5c16a41db54d0ba27b4ab928e9fac9457c4f85d612b15e5089bbbb20d59e8c7ece274c0ddd6b284682e9c8160e632edd108adcd24263f365bd46054a2f76f
║  c05065b67c50eeedc373d422fdca5f626142d33bc58f60c3d513b0ae090a4f5cb334cc7af8e4c953da5a7625042793d97bc8da09e29b9ab0aa85a5a142b85501
║  8632bf4c67120fe1b28c57ed3cf5bc4f316a6afc23af78482a131a7f442add1b9299945faa30d63eed7bb036a3dc0026a53256b25024c080df869a291d6f7820
║  de879006223951508b15e6228cc00a15d0d6754c4720e168da2be39484f2bad808858e2bb5bb8af60f11c5e5023c4a8c86842128b8dac5f85369a6eead44e158
║  8bedea1483df648b70ebe9eda46bdb83258c74400e70ddf7e3e42bba97aab26251ea1642c39f15f4654db7a375c2db9a86f30fce2693c31941faa9aafa82587a
║  3a4efaa29a4a9293481718fa888b6ee184fee62f0c02898ad4d046e5e7d6e4a4287854d45437af0fff16b8e58c911cb0da52da47764eb4a2950c67c07af6f7a0
║  ac9ec6e74b7208f0be0fde6a5720f4f0b9a1813711525d1d782bc5ebaa4a87928ca138156a695096b4eb7727f910b076286e460ca6b7adb4309c880fa1bbbf16
║  67cefe81989ad0420b6ae8d095834cd52196ee7e77d01837eabe40b593500f8497255bcf13a2363dff70a0720e1839b63e2726ba3301db7706820ee7cf08bd49
║  51e99fa873be5369065d185c60250bec9a91508b7791117fd2cc97f0bbf3c7bf4ed8d38f8a8f37dd34b9529562429d7edda2da1200355b3ae1ef815a446916e2
║  dae571d6e6f3ed16847e2850fb6c6131455a3c74a2c62aeb173a31675b728f4eee14e4255ede7f45d5baa36d2fefc0bd8e7905f3ad619c2e5b99071d611a24ef
║  9eb905e1b7b8fabf15c32d855ddcbdc5f499921f744e08fabf74a31709201ad912b226759f84efef0b3ccd26bd7fe13ea19d8eccfdd488553bb52df9aaf2b848
║  d63c32d41a618887c2d9e4a05952e38b641ce86d815f7291289dc5ac8af0256c2b2674b8529d41be6cfc39510b0c8dbc72abe4bfa8242fdedcdc8e2e070a3019
║  bcbb5c6e9f9e8ea4fb7ce453e833e1d0c28c3d5303693e6adc471f627d27ce84955c1d0d4f22529a4d57a88926278f49fdb42deeabe9aec10a2d54a0ac63a72d
║  6df83e202100cd1a3166af8cfe89a4559c039f1cba68fa5e2f742a0782598cde8489e0cd697c6c40a0ec88e1d69d6a6a5d8f7484dc8b7d09aeefe88ed4c1aee1
║  ca077b074d7419f05e3fb1d2e0522eab109ccd1ace2bd5149cf1d49f9224a82c79986de144ba30ae87882c8da35585b64bfcf36ceb1dda1404974e88b01d631a
║  f5f01ff3d1944239f7e7c062d3ddfe18b288a51d34dc955f9e5a4a5baf380087af97cb7b258a55fe9ff03e5edc9ac5902f9bc44a7357c28c7d2165f2bcbbfd87
║  8215d0bac1b9d5dcc94477412366db016934d752445d6ed3294253a80735d6b6c482e82d036331cdbdd859ee4a66814acf8c0d12e491b11651059bdff034a11b
║  b82c09dbd617f716974ea82429af9daf2b48fb6f30bef74be635679ea3a68da83b01a2e999ce667e71e86eae65445201266cac28a09a792521685ef44e64819f
║  c1db7d9355aca6b239d1d2f20814b526195ae62e3a57900716deb6ae197254fad0490c169c14060289ca31311aedbc004aaffc0d0164a89497a60383a370fd48
║  e8b7510e3a2fb90ee9563ad0918839b85cc893ab96f7fd82abbe47c23abd473de6e87a17f598e8e9e0ad5e4e69f6bf140dc4f4d2a92cc5376c16a6abcad95482
║  70663e1ff1a0ccf40ab7f5d9fd8e2226d71e4f14aa00304f9f70af17e282d250a57d0edb423ded8a7020dc7f6369fe4a4e13a5a49abe1a3de8f9c4867410fade
║  7b50ba04a3cd7225d00904b1a4bbb39abf4f4cfd3d106060056c84055281a1514373f292be1a915a4fcaec363b02ec7b48c5a8d31afe4a5a8dd51be35e2d2f6c
║  a287b65712694572996126efca4b1f9a97ca88b3957436d12a821f9e0f4114e9164dcb7645251a49830ef85402100ca2af8df40c4642e99bf4a388266506335a
║  b3df08a3dab8dd8395fb047855017b398852537a1bee11cacdbfede15a74645d4bf15c86710557f9a60f73f1b0bc0104d515bbb99629ddfbc1f83466f55b7db8
║  9c356f958848db0109f78c698bfcf038cab841ffe71877450009840d2859083e398ccf29397ef50b366ad7883f7cd690fe43af55f8e90962990de321aaa3d713
║  d44ab8cd3e9a6dfda86f1a06ce720001461da18a51c8426f7c42c543369c06361f3eeb8830ed10f469468930d1dcd1d99f054e4a4d65aac92446486f7b32fb35
║  69378b3efe74dce7068a32e5148e9559f7c7e7a462afc5baf9771b82a55ec38a82adab298794d0469a29ac0a6cb89dbc31baedb73521d9bc3051f2c4e9a8d96c
║  1d3d3937012b36a081e306fa2a15921b6e883d2ae4fd90d3b85517a91c0f79b21a09c6b316c8187872eebfbe25ca242d68c808bafa58d7b5f3a7bc08457c412e
║  d043090a5e8e7c94bcb1b1ec6ca7ecf84788b45b79efb0608604a8965d3b205036341f1e93b5312bcc42fe83edeae4e0dfb62ae9cba4c2f2d5a32cdd38739da2
║  097b9ddc6dc209755dcda00b6a3a73c722771c42a5a28849abebefb17acdb2ee982588957cfa311320af329e9f2df0bd7667a339ee831d2c19510a4a28d3b3ac
║  f36e6a38244a76d2c0849634df9f7f1323988524289724b7f9e97bac069079db3d8d4470b98ae7957d2e45aa8d439fe0e22c12bb272294b2c93102efd824e05c
║  0dbd3962c2d9ebe37f0c0d19a9b7b8324e45b93e0ae434a261abe73c681f583ffb615bab7067122299bbe5d2f3c6e45679da124eb8daec35816302587af4e369
║  42d3291bb567bfa9aa002d39788be1c3b9e659884c6d11815d9a275fd402b2153cee86fb12c3235776e2d8a0add2b8c67a8c4838dcff09f89ad37c56d56b1b1e
║  74c96ec62a5004299389debe2a8bee78a10c61fd5ae8d3b17a08f6faeb7d28550e4470f4efac3ff41ae972b5356c509fdf040b885cb6fdbdaca4cc7f2345ad04
║  be6bf3cbd0a1b1bcf152037d8e5ebf4c8fa1171e2edb493a2112274b65c127a43103ff9fa8dd431922a79581954ea2831924148c06eaf8fa60d20b141f107295
║  fbc17e7c662840c7e9191746d3e3e41f579f806f43b65425253220ea402ac2c3acf19e60e5bb002c95ec7dc60db4c1933cf33c2fff01fcce9aac11fcbeeb3bee
║  941d533f2f8c73a8b0d0a154b2338a66967328c9921dccc47b370f2bac4d941cfe6bf76dc39d5a56e9696dad68d2ea4636f9b61128b94edd026a007da83d9c82
║  a2fe5ecb22422eab7512f4d9f3d8d716c55e5960a8ae74dd307a3795566e7fade63e583b76ff1d257496e5899e4810d306bd108d6af9b4aeb0746dbe20a8742a
║  74a20672f78c92ecccf6923147b632b6ae21df48a9905bb0a978478060d0d1e9ad1afe3c2653d4e1b7b1eb8c6da03e9c837fd01ce164cc47da4c40c20fd17682
║  06d9622e6fdc1173b6d3bec1a927704093dc133c0b002a6e98de2f69728ba400b175cefdb3dd2fa6511f0a424506bb4d1554632be7dbaed055a4985066791284
║  e4a2dea4e87a3e183c0616603b558187050ece34b1d60c22ced738bc747447ced048e6b050c0596cfc792b4b99cfca96a9a48fdc36ba924c4572d15fdd4c6545
║  a54645b35c7e7f26609f8d152634fc8c972acad7c6a6e9105fda27edaccac83d623e505f66f94d905c927e231d726b677e05fc606cf557ffb18b46998f6430e6
║  0619aa5a862ee5ea861afdf4ffb257d382d119b71d2f4f18692a06f7a6adb29630fc354b8bd38071f45c066a63d53028f31b9b5bc4166b52c936627e91177e29
║  f721d2d0b8c0c5ce6e1625a9d65f980f2838a2af0cd70f9c0b2a15e0c4b9e85af71ec37a25415a4d0ba3cf0f07a76309b2291fbfa30970976dd5e7002df54783
║  97d8d30eb7127e93a58f8b984cfc31c4e9db30cf71656d5e174447b521aa65e04d6e8f5d41ae39b69b41d92bb6679b87103b971d6dd7b6a19904ec5ba67c1308
║  485b9a539d9d691d1690197dc2742da4bd2ed578092f542a9547a8a74042c68d3d126b956cb42137522702b63f88ffb0a2f15b016010284822e2681a3fce7411
║  7f83f0279e34690ba74537a6ab80031c679b66443dc276b502c09a9e19473e380add120958cba2495360ae49675405a2f521a697c34f6199c1c8a10bb8db520f
║  12cbf4a1d3d1b1cbfec3089732a533c0e8658e2ef33e2b1a7e8d93f371126f916619268fdc5b9c797efca18ef61c64ef645e2f55a0d5635563c0217e7c76cd83
║  337acc4900bad161542b850bde88d75bb6b0b10ee71566b2264085d303637de2c84a208aca75a664d661be4192a139dc15ac880f50b76dcc7df023441d7571ad
║  23c10fce5d9e5f833abcf2e9dbaf1a48cb21e1992604e8234acc101463851c17e3e26cf5bcf1656bd0bcca13155007e5322cc453dce52cb20d9ab5aa0bc8bf39
║  145a6b7fb7d7166aacf2f5262c395d8492b114242f757c8191b8d9f7fa24323d751b2e38b2d5064960b3ced0e7f90337576c79b0ce0000000000000000000000
║  0000000000000000000000060b121d21262e35
╚═══ 1 ═══╝
*)
