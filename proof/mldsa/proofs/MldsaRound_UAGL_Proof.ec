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
rewrite !addr32_0 e2 /st2 (trunc_of (dhi _a)) /dlo /= /u_gt !sint_small 1,2:/#.
case: (4190208 < _a - dhi _a * 523776) => h /=; last by rewrite trunc_of.
by rewrite /u_sub /= ldrsw_small 1:/# trunc_of.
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
rewrite !sext_low 1,2:/# ueq_of 1,2:/# /mhi.
have ->: u_add (u_sub _sp (W64.of_int 64)) (W64.of_int 64) = _sp by rewrite /u_add /u_sub; ring.
have hfr: frameN _m (st2 (st2 M f16 f32 (dhi _r) (dlo _r)) f24 f32 (dhi (_r + _z)) (dlo (_r + _z)))
                 (to_uint _sp - 64) 64 by do 2!(apply st2_fr; 2..5: smt()).
by case: (dhi _r = dhi (_r + _z)) => h /=; do! split.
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
║  kapsam ─ 26413 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  cf073f42453e1dc59d735b3e6e40a8156da9d09fe276a86d983ce1c89c2ed6736dbac8b67880a0ef915f412c19a7342b5d9ec65ff9ef1d2780a5df4706ddc002
║
║  9bd98ecd67cf67913f115c52bde66de3c2e1096675eca46b024425829aedf9074394e3f6d6baae9302d3004305a8b717a8da4ff261ef954dbc31cd92765fcf5f
║  2d4b2fbd859ad8300511802b4a64c6f1f159da47cfd37662c536189944f44514ac824be27b90d66a2af8c6919b3c06ca3bf207127b36d6dae7b75005d7d3b357
║  f28f3bca5c47ff754aa4eb7f5272b18e432375d5a5a4f1c42fc831ec8999d9eb6a8346f970f2db96d8571acf8a6faa5b6eebc6a0be1c0470261993580b65ece4
║  b6f929ea8ac1906806b262bdcdf8577bd93ea22d243e64c5c879140703aef53c053c5c577367e18c77ff6b309feb037c9d17b5d92b59f07eeb1690f021fc897d
║  934c3c1e645867c6a3d36286c46e8d8bf247f6dc5b0df7f2c9a77ce7c9a6b24630a29f1c1c75995e2ffd58b2665323c3b54ba0747e690af44e25668938a7f60e
║  31775789706a0d3ae39b4e6834aca94510854e27e111568b016a5080ad946e9631f7230326277695bce8ec4f68b42f5300664863b61c5c5d9a123b87aa60db72
║  777bf866c7c1d7fbc6fb15aec4e64b2d985f4ac647560306a51b37f8491b81639216f46be1bc096307f0e7a16cf0ee9f7c7175604d5a357cd2428dfceddb2c1b
║  eabda753ea2a7ba02f1e78a3f53cb46b1329652e100cceb097af7b5be0ce4c6f06e59e0892b99838a4fd03c3d3ecff4eedb8dee640c05b50204180f2d3489cb7
║  09ae9be00f0f414902f09a08276f2c002f3dd3d397c83936ee3078899b80ee8119784ae9cc59b88b021f241c924355ba6120036a61ce43d2ac7c9f7dca1ec435
║  c1ae0ad75e880fadb6b9ffd1901727e4906f4238e4b02c4a993c4400274f54b84bb31225e280bcd122ec511a553050cb2c328b8cca4e562cc58de5b4b2e37793
║  b3f9ddf8dfd3dc7a682429288d3fcb52bdfba350215a03853d6cf35d7df7b05b841b26d0c58f147869d751ec8892398920d076fd7935591ff1c621832e0cdd8b
║  df89e85bf9edf9fde8a30417dcc5ec5f8f30cb562c1ce45a0e13bb5f7a849d7408c26f87ace74b04eaffa2ec5c23a424e4395ea241e96ba8674afcb5a90b5b24
║  efb841f8fc700fcf1fbbdb93921e0908aac37f2f1df75a7c3e00ce5d03a8542cc0609e029ee6bf38cc3c572f93ef580ce7da5643a55779696bb403d3acc4b426
║  26f196a2e637e19804f64b70264dc2eca03263fdf2b9f84b81d0d55fa9de8346d00ab189284349353f213dc87ea2e169d450abdd24669d827c3b6b6ae14ec63a
║  28f7868b40a617ba13ffbac8eaadf0589886c4214374304037fc7d0a45fa6710252c990e10af2bf8b2e193d23085859012042812c4898d2b74898b524ea0f734
║  2b804cf7d7cbde84f1089537340a37e84fec95b8284bf7eb5c6769f14a45759c9cd1b4f8547f98e834f40119d82584d151d851c9493e800746767d2d3984db07
║  1d9f92b7640e0e24e874cfacaf8b91d97793df0d7de591a620372b6740db58994630c7e4fa9b7e5acc8f61aa080f2f688176135551f08b46a801109bf37c9d55
║  1123708c9e6d45d5efce965ff34428448a1b846e38311b467d2c2cda1b515c9bac58813b43f68b22820495e3fd5c25cbf4b867661a78025627f409caa5bc9c57
║  b9355f5bed293b5761f08e19a1bad48651b0b5a09152159ff28db6435ff2ec22a268beb8bbe62b3aa02d7a876a7538018102d77c6a1677e48741f7bf6f814671
║  651ca6882534edcd8a81024d10e188ff6ef0e040a78779d23a6d851706ad2d25bd06d10fc4f33dcc23c0325d5880a4c628abd6ce2fb0e541e18dd7a6c4ea924c
║  5990b7e0751f924c851b805bb2c5e0df1700b93e43e9d651fddedc7f374b5daec23beec81170bbbf10e634b1d9aecc57f772652b93c1e3bb456a7a04385db1dd
║  736728dd80eac49e1279d05901471b5d60aabb983b9e7d4f0c70c8c30eef99300c14f92c3f9ac38d9e55b44c6fd51260ae3f3de3d4f6d0fe2090b4f4e73cadad
║  05e3bc5df429e0e02f12b9611af590cff70a5295756bb19578ebf2f54c9c057fc9007488bd7dab06798c59b2ad4ac3d60ec2f184c282bec70bf56646e0ad654e
║  df8ecd84ad358d3e2cc9d10380349616d20138bbb81835a78415521dc3c7a807eae78b7cf37c55e508a82d1c6dcfe764b1f1aba4a90eeb082f3b688a782e0e64
║  fe1702064d1a3d5970bd1205464caa1322e90a728ca5fbc528b05e240c483437e74c23cec8a4d4f4f934c82751713ea946b6c6c32cb703729e73c0357b1a6ce8
║  59ef9d12afc5253baf5e511229d4aa622623fb4a17855e177c2818910f474f09639e4761a4690bf63da38ac1ae87ca7c9c6dbce416ad3c7da1c998032ee6f047
║  16b316cb2ca2ef87ca84836a6aaf13c8f62f887ed0dc8a43171a04f8695eb5c7471e4e0f8f24b05faf24f9dbbf29832ee0fca4208c9f30c23548f4094d29964a
║  1db0daf17f3300a8332ce3eea624f8fbab7401904ec1d980215d8c4c04a4329472740388a6e817a287abb3475ea0e377632a3a40c60f89a90bc017ac5452b2fb
║  e8232bea20bb144a28317f09c4925e546cb81cdea184a1272b8e2e913fa49eacf73a1d45da8f0e3a3431b8179b5e242bb6148b9a970b043d4ae424dc996e0c90
║  519ac2e4df94208ce31b464544d371e374d90b54174586595a9ed419eebe423bb2cfdabf8fda9ad40c3351475b46610f29292911a84bdef0f80f3136eca280ab
║  f16dbc4fd59c288b6d7ac5840eda06b621993d5b7183c6f8df9aace54062a1579a6e8e37e9031166ed012c1f10f61c817d729e9008ca5735d06fc7ededc2da03
║  68a275901657579c8aaca988c50b649e661215740faca297f4b5b0931ad99a9fd0cb36d50701d50b3afc3fa11f6046b7fb39bcd629271e62bedfab1c281bf838
║  48e1424b02d3203006cc5395fc95e4b8a29fbb20dedac91a6e133c4595e90afb1a8e0c1eb2a163f7347bfde480c9692ad460a99ba8176995e00361cd55c473d5
║  594c9e33e4ba699006a2998b862841dd7957e6c5970c75e591a44993927d3da0cb6023316b5ff5a2847d5a836c497007a0757426225fab3298bcad6e73b3d383
║  6210a97770d8001a69c4aed48960b9d6070671f5c06594ff187ef8fa25120a41b6265be01b2a0fca96294ebad3b69d67dd62c9abd119027b3f96334d3bcdd5b2
║  ad8fd1b7d73aaac50d9b68e9f9534fbb86523bb267141bc2a0ff30b58f9f5c2d6257250f774245ed3adda61b580bcf0a7ec3cca9bf311c1e60f41e7d3c4377b5
║  6546b1158ea2a795a29e0f5ff0a4205bea17058789d56d94e8ecddd5f5b7a2a94d3aa1522d7f638fc0ea47f994e5400e11b9b0b4f127251c0fb91a8f66ed9657
║  6139093ad7df238d905110f32b19cde91cc93938f81bfc8f20c1177d4ecafaef0d859fc4bc68bb986a02b38ffe8d53ed1a472861ed5425877edff94d17982f44
║  6ee88bedeeed2eb975e9448e3d3b041b054651559a13a9787d229300c87179c2a1be14465ca3f6206c37fa1b348e834c2770adb6351ebe137d270f94e39bf76e
║  a1e87fc50fd5a191a264cff29e27ae8d42055c68a3705aa60cec6ba72deff432910fe166e08459c72ae2eabc0cc5d884827b5ded56c1791f3b49bfccc330c0a5
║  1088a27af7374b457610688c30e5060dad6720fbb10602b8579be71b77f34126143ac09cba7b8688a7e6bd6ca3b065d05d7c8f6226c169bcd5ff551b46f91057
║  7f5dec6dc5ba9525d5a795f2d176bb0c5ac857d58c76f51a52d0b54ad90daa90e4ad826509f67929e01ae300633c6995cf9b79276c538106bbabf69a7cb91192
║  bbd525d8fb4f6f7c699708011ed228cc5afdc260d9eb3526e8432fd75e4b76fbca8a631d2d18b946eb85e6ed38b1f7f79556869a16ddb3385da0e36b7c2291f2
║  d3d03391d0f6fda31e36f73a16abbdeb25288b9ea752f900f59057fdae53864936fcabd03e8b7cb31c9b20afa963f47db590f07cfd632492f441cdb53cb548b5
║  1d23c27e4cb7cdf4cc58b24a95b25d992d1905093a54178b0f5954da3a0a9803b52f3970be5b80cc8cb7327b3ca25aee9276a128b29ccd6caec12ec46af2f5e8
║  4054ddaed67ed14dae0b8c50894adaa6053cc1e738872d7927ce9e9cdb93ad97fd6d132db37af2bc6a66fcbc87a90db5f507e591078f7196a28d2e9552e46105
║  dc94d12d5354a4a0ee6cbe8650ae78367b5e787b3a6164ba3d67df74aed87dcac83961ae16c019a65c47eb53dc46fbae2a1685e5049d1cacae1cf0b3d6369df2
║  6139572e25560478440fd672f5e758b526dfc163bf8e729e87dcb4849a26075bf8e46d4a7e31fd1021c3efdea729b872beff84ec8e56d66fef591c6e029b5b28
║  86cdb5ac6df596aba334bc80a5b87d266f0ed3f03cf7244293cb7e11e0625588d6ee37fbc008ad3a0798fd9f7663429ffa6cd5df53d4309c920b47a30bdadef9
║  c8829a8c4cf2f7b6b96970b7a631dd95bd7ef1005040d8ab30b6ad7d821d9b0d46df04949268a9c441e582433995788ba089d202153c066d975d58c6638d56e6
║  7d51e54b5539fd8576fd9f9d107c3a915c3e163fae12c45243eb24263730b09ba2a9762a546cd07c37fc08a88ed9e0295328d1f73f268d8a0cdc5dfb18461765
║  37b3c8e4fba0696ed2933b26a38ec0f408b7980e0af465b9e626576c13b0128e6c0c0e419f3a3b8ffc7eae9f86f113503848b3065d9b26818e0d11bfab46d21a
║  e6f43fb31f885e59ba4f074821b4085f7728a1a705d85a32ddbdde8af397b22f226a9463d8d823b7bd672f4a8a4a2d2e52d9937813b0038922bfaf5bd4baa416
║  d22c670e8d0f03fc7645e7db103aefa707a5d4e766e7c6a54b0245198814d0b6566e7f23a13325d4d61528893f2852be2aa282adaa5326ea990cbfeff83ab8f0
║  33e9fd9af873af016840616745f96344a4a4f72c77ad22e42dc4b7826b76d810b5b75f1dbd7742ebbe6a1e05ff8c368e9e6db87ead0958017531f9e725a529b1
║  02f6b8979dbf417b39047acb60e15eeba29fc77d654f68bb4c630ad4955f761a3d98a50fdf4ffb77b0d1617b1449f112e5ef92f507dc955d9dc08faa75689972
║  3ba27562b7fa1464d72249d1c5a116443855360a86a0c18f7d002b9c8c0b8fae418939858226063ffc594f64a26b512b91cd6985c3e186f97ed3cece34200436
║  b09940dfed97ff1eadea56f3218b84850343cf6490b92cc55534bd3c9dcecc8ed7879cc7fc4454a2a43c142eb7b34584ff4536fa88b18ee5783b271889399bdb
║  4e8d4dfc1991f995bf45fc51db9d41a46bb5b294705646b6cf2c04afa5ddc22861c62b8cd74c248b1839493cd6b958d111f5a7f265f6c89df6459e708d6ec8de
║  c7cb8ccb45ed1eb8764610ca53fa6352003ce58ab95b1650ab058e08bb2cc7700fdb1c8b7597daa6a72ffef0284afa5d3d07e2595df7e6321e48b7a1734cfde2
║  2bb265af891891e2f2f5c5ee3944b6aab967f8b1bacd7e47f26818ab91e1965ec566db85c64515500d4f7da854759418363bdd3dbbf448bc9ec2450fbc4f082d
║  d34f2dba76f072791f345a67afe6984a5b3a2e95c77210ba341101f9944757f32ea9bbf4e8ba46b2068d7a31fdd5b966abd1d6958ad4d03183c1e6a12d71afe3
║  8752a247729c91185cb200a6739c1729c51e79713ff678aee69ca66e7e8c60949084fc7f86887da3d4f52609c4373bf61bfd8df945ba9ca9cfa8eb2b2bc15924
║  3899f38c5bae95bdc2ee8e47313ff33658b4eeb7c1111296ac8d57676a100a3d35942ac138a225af2d374ad6efafc7c2cb6bdc5c00ff3d52529fb0a390f9efc0
║  53cb641e64622b1d9619a7af819b11ae86d8fd7ffd0ff579c9db2c496cbdba351b7d8d91dbdbe5defb9a7e173c470e7f2a2b2630348e1ed3822e16849380b654
║  031d0ec5c0d7a2a7a3cde5af241430990a505e737c58b6d4509cc00067328a87225f587142693460e00e80e4a4a0843c2cd487ef06ed5bec3479387ada8ac0fc
║  4bd3222aa4ad6723922d05f0b48e82ef6a0be63f0e6453cae008384f5b845b4fe26a6c2f9f4391a0f64853eac2eff73f53e68812f27d355f659de8a8722390be
║  764028770cbdca7c38dd6ea43324212961487b62ae8a34356057c3523a33f7605fa6638606d5d4474bb9eedb02edf63de98d8b3046ced97628487fdc7ca84b1f
║  770b1b0e277c33f807e2c648d5a1d7f01c89bc2628874c74aa76719d2e78638c474d8806e7c927cc7124af1771adfdc449ff63c524b4616d1e33096b29e65f32
║  5dab917127720a7a75b57652dd4db30dc3fba314ddc34b7dcefbc27e44e57452b03812e1997405a325db638e9bc1491fbe668b5ca79f023878b3d5f83d7428bc
║  14b3cf1a7807722dae06c9882661a75c8cc9097ddd04814b9f3195816eed07cd6f11d4f8300adb0b0ff060225755a098db5be85bf5f4cf2b844f88ab08603ba2
║  1e2268b0e5344695b7c8e67fa0afc4edf4051a4667797bb0cc042338799caaccd3dbe7fc395a6d98e2e5e7e8ea5a6a7d81a3bcd0d122313d5556cdd0d9000000
║  0000000000000000000000050b1119242d353d
╚═══ 1 ═══╝
*)
