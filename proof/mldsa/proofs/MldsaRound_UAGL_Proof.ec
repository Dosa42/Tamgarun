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
