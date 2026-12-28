(*
UAGL ─ Keccakf1600_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* keccak_f1600 (model UKeccak.f_keccak_f1600) against libjade's FIPS 202
   specification.

   uagl_keccak_f1600_h     lanes at s: A becomes keccak_f1600_op A
   uagl_keccak_f1600_spec  equiv with Keccakf1600.keccak_f1600
   rc_eq, rot_eq           KECCAK_RC = rc_spec, KECCAK_ROT = rhotates *)
require import AllCore IntDiv List StdOrder.
import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array5 Array24 Array25.
from CryptoSpecs require import FIPS202_Keccakf1600 Keccakf1600_Spec.
require import UAGL_Sem Keccakf1600_UAGL.

(* ------------------------------------------------------------------------- *)
(* Word arithmetic on small values                                            *)

lemma modulusE : W64.modulus = 18446744073709551616 by done.

lemma to_uint_small n : 0 <= n < 18446744073709551616 => to_uint (W64.of_int n) = n.
proof. by move=> h; rewrite W64.of_uintK pmod_small. qed.

lemma uadd_small a b :
  to_uint a + to_uint b < W64.modulus => to_uint (u_add a b) = to_uint a + to_uint b.
proof. by move=> h; rewrite /u_add W64.to_uintD_small. qed.

lemma umul_small a b :
  to_uint a * to_uint b < W64.modulus => to_uint (u_mul a b) = to_uint a * to_uint b.
proof. by move=> h; rewrite /u_mul W64.to_uintM_small. qed.

lemma umod_small a b :
  0 < to_uint b => to_uint (u_mod a b) = to_uint a %% to_uint b.
proof.
move=> h; rewrite /u_mod.
have -> /=: b <> W64.zero by apply/negP => hb; move: h; rewrite hb.
rewrite W64.of_uintK pmod_small //.
have := W64.to_uint_cmp b; have := modz_cmp (to_uint a) (to_uint b) h; smt().
qed.

lemma ult_small a b :
  to_uint a < 9223372036854775808 => to_uint b < 9223372036854775808 =>
  (u_lt a b <=> to_uint a < to_uint b).
proof. by move=> ha hb; rewrite /u_lt !W64.to_sintE /W64.smod /=; smt(). qed.

lemma uaddc (x : W64.t) (c : int) :
  0 <= c => to_uint x + c < 18446744073709551616 =>
  to_uint (u_add x (W64.of_int c)) = to_uint x + c.
proof.
move=> hc hs; rewrite uadd_small to_uint_small //; smt(W64.to_uint_cmp modulusE).
qed.

lemma umulc (c : int) (x : W64.t) :
  0 <= c < 18446744073709551616 => c * to_uint x < 18446744073709551616 =>
  to_uint (u_mul (W64.of_int c) x) = c * to_uint x.
proof.
move=> hc hs; rewrite umul_small to_uint_small //; smt(W64.to_uint_cmp modulusE).
qed.

lemma umodc (x : W64.t) (c : int) :
  0 < c < 18446744073709551616 => to_uint (u_mod x (W64.of_int c)) = to_uint x %% c.
proof. by move=> hc; rewrite umod_small to_uint_small //; smt(). qed.

lemma ltc (x : W64.t) (c : int) :
  0 <= c < 9223372036854775808 => to_uint x < 9223372036854775808 =>
  (u_lt x (W64.of_int c) <=> to_uint x < c).
proof. by move=> hc hx; rewrite ult_small // to_uint_small //; smt(). qed.

(* ------------------------------------------------------------------------- *)
(* rol64: (a << n) | (a >> (64 - n)), with shift amounts modulo 64            *)

lemma rol64_sem (a n : W64.t) :
  0 <= to_uint n < 64 =>
  u_or (u_shl a n) (u_shr a (u_sub (W64.of_int 64) n)) = a `|<<<|` to_uint n.
proof.
move=> hn; rewrite /u_or /u_shl /u_shr /u_sub.
have hs: to_uint (W64.of_int 64 - n) = 64 - to_uint n.
+ by rewrite to_uintB 1:uleE to_uint_small //=; smt().
rewrite hs (modz_small (to_uint n)) 1:/#.
apply W64.wordP => k hk.
rewrite W64.orwE W64.shlwE W64.shrwE W64.rolwE hk /=.
case: (to_uint n = 0) => h0.
+ by rewrite h0 /= (pmod_small k 64) 1:/#; case: (a.[k]).
rewrite (modz_small (64 - to_uint n)) 1:/#.
case: (to_uint n <= k) => hkn.
+ rewrite (modz_small (k - to_uint n)) 1:/#.
  by rewrite (W64.get_out a (k + (64 - to_uint n))) 1:/#.
rewrite (W64.get_out a (k - to_uint n)) 1:/# /=.
by congr; smt().
qed.

hoare rol64_h _a _n :
  UKeccak.f_rol64 :
    v_a = _a /\ v_n = _n /\ 0 <= to_uint _n < 64
    ==> res = _a `|<<<|` to_uint _n.
proof. by proc; auto => /> h1 h2; rewrite rol64_sem. qed.

lemma rol64_ll : islossless UKeccak.f_rol64.
proof. by proc; auto. qed.

(* ------------------------------------------------------------------------- *)
(* The 25 lanes in memory                                                     *)

op lanes_at (m : global_mem_t) (p : int) : W64.t Array25.t =
  Array25.init (fun i => loadW64 m (p + 8 * i)).

op frame (m0 m : global_mem_t) (p : int) =
  forall a, !(p <= a < p + 200) => m.[a] = m0.[a].

lemma addr64 (s i : W64.t) :
  to_uint s + 200 <= W64.modulus => 0 <= to_uint i < 25 =>
  u_addr64 s i = to_uint s + 8 * to_uint i.
proof.
move=> hs hi.
have e: to_uint (i `<<<` 3) = 8 * to_uint i by rewrite W64.to_uint_shl //= pmod_small; smt().
by rewrite /u_addr64 W64.to_uintD_small e //; smt(modulusE).
qed.

lemma lanes_load m p i :
  0 <= i < 25 => loadW64 m (p + 8 * i) = (lanes_at m p).[i].
proof. by move=> hi; rewrite /lanes_at Array25.initiE. qed.

lemma lanes_store m p i w :
  0 <= i < 25 =>
  lanes_at (storeW64 m (p + 8 * i) w) p = (lanes_at m p).[i <- w].
proof.
move=> hi; apply Array25.tP => j hj.
rewrite /lanes_at Array25.initiE // Array25.get_setE //.
case: (j = i) => [->> | hne]; first by rewrite store_load64_eq.
by rewrite store_load64_neq 1:/# Array25.initiE.
qed.

lemma frame_store m0 m p i w :
  frame m0 m p => 0 <= i < 25 => frame m0 (storeW64 m (p + 8 * i) w) p.
proof.
move=> hf hi a ha; rewrite /storeW64 get_storesE size_map /=.
by rewrite hf //; smt().
qed.

lemma load_lane m (s i : W64.t) (L : W64.t Array25.t) :
  to_uint s + 200 <= 18446744073709551616 => 0 <= to_uint i < 25 =>
  lanes_at m (to_uint s) = L => loadW64 m (u_addr64 s i) = L.[to_uint i].
proof. by move=> hs hi hL; rewrite addr64 1:modulusE // lanes_load // hL. qed.

lemma store_lane m (s i : W64.t) w (L : W64.t Array25.t) :
  to_uint s + 200 <= 18446744073709551616 => 0 <= to_uint i < 25 =>
  lanes_at m (to_uint s) = L =>
  lanes_at (storeW64 m (u_addr64 s i) w) (to_uint s) = L.[to_uint i <- w].
proof. by move=> hs hi hL; rewrite addr64 1:modulusE // lanes_store // hL. qed.

lemma frame_lane m0 m (s i : W64.t) w :
  to_uint s + 200 <= 18446744073709551616 => 0 <= to_uint i < 25 =>
  frame m0 m (to_uint s) => frame m0 (storeW64 m (u_addr64 s i) w) (to_uint s).
proof. by move=> hs hi hf; rewrite addr64 1:modulusE // frame_store. qed.

(* ------------------------------------------------------------------------- *)
(* Tables                                                                     *)

lemma rc_eq : g_KECCAK_RC = rc_spec.
proof. by rewrite /g_KECCAK_RC /rc_spec. qed.

lemma rot_eq i :
  0 <= i < 25 => u_zext32 g_KECCAK_ROT.[i] = rhotates.[i] /\ 0 <= to_uint rhotates.[i] < 64.
proof.
rewrite -(add0z 25) andaE -mem_iota.
move: i; rewrite -allP -iotaredE /=.
by rewrite /u_zext32 /g_KECCAK_ROT /rhotates !Array25.get_of_list //= !W32.of_uintK !W64.of_uintK.
qed.

(* ------------------------------------------------------------------------- *)
(* rho + pi as the code computes them: B[5((2x+3y) mod 5) + y] = rol(T[5y+x]) *)

op pr_idx (x y : int) = 5 * ((2 * x + 3 * y) %% 5) + y.
op pr_x (j : int) = (3 * (j %/ 5 - 3 * (j %% 5))) %% 5.

lemma pr_idx_props x y :
  0 <= x < 5 => 0 <= y < 5 =>
  0 <= pr_idx x y < 25 /\ pr_idx x y %% 5 = y /\ pr_x (pr_idx x y) = x.
proof.
move=> hx hy.
have: x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 by smt().
have: y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4 by smt().
by move=> [|[|[|[|]]]] ->> [|[|[|[|]]]] ->>; rewrite /pr_idx /pr_x.
qed.

lemma pr_val (T : state) x y :
  0 <= x < 5 => 0 <= y < 5 =>
  (keccak_pi_op (keccak_rho_op T)).[pr_idx x y]
  = T.[5 * y + x] `|<<<|` to_uint rhotates.[5 * y + x].
proof.
move=> hx hy.
have: x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 by smt().
have: y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4 by smt().
by move=> [|[|[|[|]]]] ->> [|[|[|[|]]]] ->>;
  rewrite /pr_idx /keccak_pi_op /keccak_rho_op /init_25_64 /=.
qed.

lemma pr_cover j :
  0 <= j < 25 => pr_idx (pr_x j) (j %% 5) = j.
proof.
rewrite -(add0z 25) andaE -mem_iota.
move: j; rewrite -allP -iotaredE /=.
by rewrite /pr_idx /pr_x.
qed.

lemma pr_x_rng j : 0 <= pr_x j < 5.
proof. by rewrite /pr_x; smt(modz_cmp). qed.

(* ------------------------------------------------------------------------- *)
(* The rounds                                                                 *)

lemma keccak_DE (C : W64.t Array5.t) x :
  0 <= x < 5 =>
  (keccak_D C).[x] = C.[(x + 4) %% 5] `^` (C.[(x + 1) %% 5] `|<<<|` 1).
proof.
move=> hx; rewrite /keccak_D /init_5_64 Array5.initiE //= /rol_64 /=.
by have ->: (x - 1) %% 5 = (x + 4) %% 5 by smt().
qed.

lemma keccak_thetaE (A : state) i :
  0 <= i < 25 => (keccak_theta_op A).[i] = A.[i] `^` (keccak_D (keccak_C A)).[i %% 5].
proof. by move=> hi; rewrite /keccak_theta_op /init_25_64 Array25.initiE. qed.

lemma keccak_chiE (A : state) x y :
  0 <= x < 5 => 0 <= y < 5 =>
  (keccak_chi_op A).[5 * y + x]
  = A.[5 * y + x] `^` (invw A.[5 * y + (x + 1) %% 5] `&` A.[5 * y + (x + 2) %% 5]).
proof.
move=> hx hy.
have: x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 by smt().
have: y = 0 \/ y = 1 \/ y = 2 \/ y = 3 \/ y = 4 by smt().
by move=> [|[|[|[|]]]] ->> [|[|[|[|]]]] ->>; rewrite /keccak_chi_op /init_25_64 /=.
qed.

lemma init_cut0 (f : int -> W64.t) (A : W64.t Array25.t) :
  Array25.init (fun k => if k < 0 then f k else A.[k]) = A.
proof. by apply Array25.tP => k hk; rewrite Array25.initiE //= /#. qed.

lemma init_cut25 (A : W64.t Array25.t) (g : int -> W64.t) :
  Array25.init (fun k => if k < 25 then A.[k] else g k) = A.
proof. by apply Array25.tP => k hk; rewrite Array25.initiE //= /#. qed.

op ST (A : state) (r : int) =
  foldl (fun s ir => keccak_round_op rc_spec.[ir] s) A (iota_ 0 r).

lemma ST_succ A r : 0 <= r => ST A (r + 1) = keccak_round_op rc_spec.[r] (ST A r).
proof. by move=> hr; rewrite /ST iotaSr // foldl_rcons. qed.

lemma ST_24 A : ST A 24 = keccak_f1600_op A.
proof. by rewrite /ST /keccak_f1600_op. qed.

lemma exit_ok (x : W64.t) (n : int) :
  0 <= n < 9223372036854775807 => 0 <= to_uint x => to_uint x <= n => n - to_uint x <= 0 =>
  ! u_lt x (W64.of_int n).
proof. by move=> hn hx0 hx1 hv; rewrite ltc //; smt(). qed.

lemma step_ok (x : W64.t) (n : int) :
  0 <= n < 9223372036854775807 => 0 <= to_uint x <= n => u_lt x (W64.of_int n) =>
  0 <= to_uint (u_add x W64.one) <= n /\ n - to_uint (u_add x W64.one) < n - to_uint x.
proof.
move=> hn hx hlt.
have hxn: to_uint x < n by move: hlt; rewrite ltc //; smt().
by rewrite uaddc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Main theorem                                                               *)

hoare uagl_keccak_f1600_h (_A : state) (_s : W64.t) (_m : global_mem_t) :
  UKeccak.f_keccak_f1600 :
    v_s = _s /\ to_uint _s + 200 <= W64.modulus /\
    Glob.mem = _m /\ lanes_at _m (to_uint _s) = _A /\ UGhost.safe
    ==>
    lanes_at Glob.mem (to_uint _s) = keccak_f1600_op _A /\
    frame _m Glob.mem (to_uint _s) /\ UGhost.safe.
proof.
proc.
while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
       0 <= to_uint v_round <= 24 /\
       lanes_at Glob.mem (to_uint _s) = ST _A (to_uint v_round) /\
       frame _m Glob.mem (to_uint _s) /\ UGhost.safe).
- (* theta, C *)
  seq 2 : (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) = ST _A (to_uint v_round) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           v_C = keccak_C (ST _A (to_uint v_round))).
  + while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) = ST _A (to_uint v_round) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           0 <= to_uint v_x <= 5 /\
           forall k, 0 <= k < to_uint v_x =>
             v_C.[k] = (keccak_C (ST _A (to_uint v_round))).[k]).
    * auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe hx0 hx1 hC hlt.
      have hx: to_uint v_x{hr} < 5 by move: hlt; rewrite ltc //; smt().
      have e5 := uaddc v_x{hr} 5 _ _; 1,2: smt().
      have e10 := uaddc v_x{hr} 10 _ _; 1,2: smt().
      have e15 := uaddc v_x{hr} 15 _ _; 1,2: smt().
      have e20 := uaddc v_x{hr} 20 _ _; 1,2: smt().
      have e1 := uaddc v_x{hr} 1 _ _; 1,2: smt().
      have l0 := load_lane Glob.mem{hr} _s v_x{hr} _ hs0 _ hmem; 1: smt().
      have l5 := load_lane Glob.mem{hr} _s (u_add v_x{hr} (W64.of_int 5)) _ hs0 _ hmem; 1: smt().
      have l10 := load_lane Glob.mem{hr} _s (u_add v_x{hr} (W64.of_int 10)) _ hs0 _ hmem; 1: smt().
      have l15 := load_lane Glob.mem{hr} _s (u_add v_x{hr} (W64.of_int 15)) _ hs0 _ hmem; 1: smt().
      have l20 := load_lane Glob.mem{hr} _s (u_add v_x{hr} (W64.of_int 20)) _ hs0 _ hmem; 1: smt().
      rewrite l0 l5 l10 l15 l20 e5 e10 e15 e20 e1 /=.
      split; first smt().
      split; first smt().
      move=> k hk0 hk1.
      rewrite Array5.get_setE 1:/#.
      case: (k = to_uint v_x{hr}) => [->> | hne] /=; last by apply hC => /#.
      by rewrite /keccak_C /init_5_64 Array5.initiE //= /u_xor.
    auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe hlt.
    have hr24: to_uint v_round{hr} < 24 by move: hlt; rewrite ltc //; smt().
    split; first smt().
    move=> safe C x hnlt _ _ hx0 hx1 hC.
    have hx5: to_uint x = 5 by move: hnlt; rewrite ltc //; smt().
    by apply Array5.tP => k hk; rewrite hC /#.
  (* theta, D *)
  seq 2 : (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) = ST _A (to_uint v_round) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           v_D = keccak_D (keccak_C (ST _A (to_uint v_round)))).
  + while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) = ST _A (to_uint v_round) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           v_C = keccak_C (ST _A (to_uint v_round)) /\
           0 <= to_uint v_x <= 5 /\
           forall k, 0 <= k < to_uint v_x =>
             v_D.[k] = (keccak_D (keccak_C (ST _A (to_uint v_round)))).[k]).
    * wp; ecall (rol64_h v_C.[to_uint (u_mod (u_add v_x (W64.of_int 1)) (W64.of_int 5))]
                        (W64.of_int 1)).
      auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe hx0 hx1 hD hlt.
      have hx: to_uint v_x{hr} < 5 by move: hlt; rewrite ltc //; smt().
      have e1 := uaddc v_x{hr} 1 _ _; 1,2: smt().
      have e4 := uaddc v_x{hr} 4 _ _; 1,2: smt().
      have m1 := umodc (u_add v_x{hr} W64.one) 5 _; 1: smt().
      have m4 := umodc (u_add v_x{hr} (W64.of_int 4)) 5 _; 1: smt().
      rewrite m1 m4 e1 e4 /=.
      split; first smt(modz_cmp).
      split; first smt().
      move=> k hk0 hk1.
      rewrite Array5.get_setE 1:/#.
      case: (k = to_uint v_x{hr}) => [->> | hne] /=; last by apply hD => /#.
      by rewrite keccak_DE.
    auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe.
    split; first smt().
    move=> safe D x hnlt _ hx0 hx1 hD.
    have hx5: to_uint x = 5 by move: hnlt; rewrite ltc //; smt().
    by apply Array5.tP => k hk; rewrite hD /#.
  (* theta, apply D *)
  seq 2 : (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) = keccak_theta_op (ST _A (to_uint v_round)) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe).
  + while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           v_D = keccak_D (keccak_C (ST _A (to_uint v_round))) /\
           0 <= to_uint v_i <= 25 /\
           lanes_at Glob.mem (to_uint _s) =
             Array25.init (fun k => if k < to_uint v_i
                                    then (keccak_theta_op (ST _A (to_uint v_round))).[k]
                                    else (ST _A (to_uint v_round)).[k])).
    * auto => /> &hr hs0 hr0 hr1 hfr hsafe hi0 hi1 hmem hlt.
      have hi: to_uint v_i{hr} < 25 by move: hlt; rewrite ltc //; smt().
      have e1 := uaddc v_i{hr} 1 _ _; 1,2: smt().
      have m5 := umodc v_i{hr} 5 _; 1: smt().
      have l := load_lane Glob.mem{hr} _s v_i{hr} _ hs0 _ hmem; 1: smt().
      rewrite l m5 e1 /=.
      split; first by apply frame_lane => //; smt().
      split; first smt(modz_cmp).
      split; first smt().
      rewrite (store_lane _ _ _ _ _ hs0 _ hmem) 1:/#.
      apply Array25.tP => k hk.
      rewrite Array25.get_setE 1:/# !Array25.initiE //=.
      case: (k = to_uint v_i{hr}) => [->> | hne] /=.
      + have ->/=: to_uint v_i{hr} < to_uint v_i{hr} + 1 by smt().
        by rewrite keccak_thetaE // /u_xor.
      have ->: (k < to_uint v_i{hr} + 1) = (k < to_uint v_i{hr}) by smt().
      done.
    auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe.
    split.
    + by rewrite hmem; apply Array25.tP => k hk; rewrite Array25.initiE //= /#.
    move=> mem safe i hnlt hfr' _ hi0 hi1 hmem'.
    have hi25: to_uint i = 25 by move: hnlt; rewrite ltc //; smt().
    by rewrite hmem'; apply Array25.tP => k hk; rewrite Array25.initiE //= /#.
  (* rho + pi into B *)
  seq 2 : (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) = keccak_theta_op (ST _A (to_uint v_round)) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           v_B = keccak_pi_op (keccak_rho_op (keccak_theta_op (ST _A (to_uint v_round))))).
  + while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) = keccak_theta_op (ST _A (to_uint v_round)) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           0 <= to_uint v_y <= 5 /\
           forall j, 0 <= j < 25 => j %% 5 < to_uint v_y =>
             v_B.[j] = (keccak_pi_op (keccak_rho_op
                          (keccak_theta_op (ST _A (to_uint v_round))))).[j]).
    * wp; while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
                 0 <= to_uint v_round < 24 /\
                 lanes_at Glob.mem (to_uint _s) = keccak_theta_op (ST _A (to_uint v_round)) /\
                 frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
                 0 <= to_uint v_y < 5 /\ 0 <= to_uint v_x <= 5 /\
                 forall j, 0 <= j < 25 =>
                   (j %% 5 < to_uint v_y \/ (j %% 5 = to_uint v_y /\ pr_x j < to_uint v_x)) =>
                   v_B.[j] = (keccak_pi_op (keccak_rho_op
                                (keccak_theta_op (ST _A (to_uint v_round))))).[j]).
      + wp; ecall (rol64_h (loadW64 Glob.mem (u_addr64 v_s (u_add (u_mul (W64.of_int 5) v_y) v_x)))
                           (u_zext32 g_KECCAK_ROT.[to_uint (u_add (u_mul (W64.of_int 5) v_y) v_x)])).
        auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe hy0 hy1 hx0 hx1 hB hlt.
        have hx: to_uint v_x{hr} < 5 by move: hlt; rewrite ltc //; smt().
        have e5y: to_uint (u_mul (W64.of_int 5) v_y{hr}) = 5 * to_uint v_y{hr} by rewrite umulc //; smt().
        have exy: to_uint (u_add (u_mul (W64.of_int 5) v_y{hr}) v_x{hr}) =
          5 * to_uint v_y{hr} + to_uint v_x{hr}
          by rewrite uadd_small e5y //; smt(modulusE).
        have e2x: to_uint (u_mul (W64.of_int 2) v_x{hr}) = 2 * to_uint v_x{hr} by rewrite umulc //; smt().
        have e3y: to_uint (u_mul (W64.of_int 3) v_y{hr}) = 3 * to_uint v_y{hr} by rewrite umulc //; smt().
        have eadd: to_uint (u_add (u_mul (W64.of_int 2) v_x{hr}) (u_mul (W64.of_int 3) v_y{hr}))
                   = 2 * to_uint v_x{hr} + 3 * to_uint v_y{hr}
          by rewrite uadd_small e2x e3y //; smt(modulusE).
        have emod: to_uint (u_mod (u_add (u_mul (W64.of_int 2) v_x{hr}) (u_mul (W64.of_int 3) v_y{hr}))
          (W64.of_int 5))
                   = (2 * to_uint v_x{hr} + 3 * to_uint v_y{hr}) %% 5
          by rewrite umodc // eadd.
        have emul: to_uint (u_mul (W64.of_int 5) (u_mod (u_add (u_mul (W64.of_int 2) v_x{hr}) (u_mul
          (W64.of_int 3) v_y{hr})) (W64.of_int 5)))
                   = 5 * ((2 * to_uint v_x{hr} + 3 * to_uint v_y{hr}) %% 5)
          by rewrite umulc // emod; smt(modz_cmp).
        have eidx: to_uint (u_add (u_mul (W64.of_int 5) (u_mod (u_add (u_mul (W64.of_int 2) v_x{hr}) (u_mul
          (W64.of_int 3) v_y{hr})) (W64.of_int 5))) v_y{hr})
                   = pr_idx (to_uint v_x{hr}) (to_uint v_y{hr})
          by rewrite uadd_small emul /pr_idx //; smt(modulusE modz_cmp).
        have e1: to_uint (u_add v_x{hr} W64.one) = to_uint v_x{hr} + 1 by rewrite uaddc //; smt().
        have [hpi [hpy hpx]] := pr_idx_props (to_uint v_x{hr}) (to_uint v_y{hr}) _ _; 1,2: smt().
        have [hrot hrb] := rot_eq (5 * to_uint v_y{hr} + to_uint v_x{hr}) _; 1: smt().
        have l := load_lane Glob.mem{hr} _s (u_add (u_mul (W64.of_int 5) v_y{hr}) v_x{hr}) _ hs0 _ hmem;
          1: smt().
        rewrite exy in l.
        rewrite exy eidx hrot e1 l /=.
        split; first smt().
        move=> _ _.
        split; first smt().
        split; first smt().
        move=> j hj0 hj1 hj.
        rewrite Array25.get_setE 1:/#.
        case: (j = pr_idx (to_uint v_x{hr}) (to_uint v_y{hr})) => [->> | hne].
        + by rewrite pr_val 1,2:/#.
        apply hB => //.
        case: hj => [-> // | [hjy hjx]]; right; split => //.
        case: (pr_x j < to_uint v_x{hr}) => // hge.
        have hjx': pr_x j = to_uint v_x{hr} by smt().
        by move: hne; rewrite -hjx' -hjy pr_cover.
      auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe hy0 hy1 hB hlt.
      have hy: to_uint v_y{hr} < 5 by move: hlt; rewrite ltc //; smt().
      have e1: to_uint (u_add v_y{hr} W64.one) = to_uint v_y{hr} + 1 by rewrite uaddc //; smt().
      rewrite e1.
      split.
      + split; first smt().
        move=> j hj0 hj1 [hj | [_ hj]]; [by apply hB | smt(pr_x_rng)].
      move=> safe B x hnlt _ _ hx0 hx1 hB'.
      have hx5: to_uint x = 5 by move: hnlt; rewrite ltc //; smt().
      split; first smt().
      move=> j hj0 hj1 hjy.
      apply hB' => //.
      case: (j %% 5 < to_uint v_y{hr}) => [// | hge]; right.
      by split; [smt() | smt(pr_x_rng)].
    auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe.
    split; first smt(modz_cmp).
    move=> safe B y hnlt _ hy0 hy1 hB.
    have hy5: to_uint y = 5 by move: hnlt; rewrite ltc //; smt().
    by apply Array25.tP => j hj; rewrite hB //; smt(modz_cmp).
  (* chi: lanes from B *)
  seq 2 : (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           lanes_at Glob.mem (to_uint _s) =
             keccak_chi_op (keccak_pi_op (keccak_rho_op
                (keccak_theta_op (ST _A (to_uint v_round))))) /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe).
  + while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
           0 <= to_uint v_round < 24 /\
           frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
           v_B = keccak_pi_op (keccak_rho_op (keccak_theta_op (ST _A (to_uint v_round)))) /\
           0 <= to_uint v_y <= 5 /\
           lanes_at Glob.mem (to_uint _s) =
             Array25.init (fun k => if k < 5 * to_uint v_y
                                    then (keccak_chi_op v_B).[k]
                                    else (keccak_theta_op (ST _A (to_uint v_round))).[k])).
    * wp; while (v_s = _s /\ to_uint _s + 200 <= 18446744073709551616 /\
                 0 <= to_uint v_round < 24 /\
                 frame _m Glob.mem (to_uint _s) /\ UGhost.safe /\
                 v_B = keccak_pi_op (keccak_rho_op (keccak_theta_op (ST _A (to_uint v_round)))) /\
                 0 <= to_uint v_y < 5 /\ 0 <= to_uint v_x <= 5 /\
                 lanes_at Glob.mem (to_uint _s) =
                   Array25.init (fun k => if k < 5 * to_uint v_y + to_uint v_x
                                          then (keccak_chi_op v_B).[k]
                                          else (keccak_theta_op (ST _A (to_uint v_round))).[k])).
      + auto => /> &hr hs0 hr0 hr1 hfr hsafe hy0 hy1 hx0 hx1 hmem hlt.
        have hx: to_uint v_x{hr} < 5 by move: hlt; rewrite ltc //; smt().
        have e5y: to_uint (u_mul (W64.of_int 5) v_y{hr}) = 5 * to_uint v_y{hr} by rewrite umulc //; smt().
        have exy: to_uint (u_add (u_mul (W64.of_int 5) v_y{hr}) v_x{hr}) =
          5 * to_uint v_y{hr} + to_uint v_x{hr}
          by rewrite uadd_small e5y //; smt(modulusE).
        have e1: to_uint (u_add v_x{hr} W64.one) = to_uint v_x{hr} + 1 by rewrite uaddc //; smt().
        have e2: to_uint (u_add v_x{hr} (W64.of_int 2)) = to_uint v_x{hr} + 2 by rewrite uaddc //; smt().
        have m1: to_uint (u_mod (u_add v_x{hr} W64.one) (W64.of_int 5)) = (to_uint v_x{hr} + 1) %% 5
          by rewrite umodc // e1.
        have m2: to_uint (u_mod (u_add v_x{hr} (W64.of_int 2)) (W64.of_int 5)) = (to_uint v_x{hr} + 2) %% 5
          by rewrite umodc // e2.
        have ex1: to_uint (u_add (u_mul (W64.of_int 5) v_y{hr}) (u_mod (u_add v_x{hr} W64.one) (W64.of_int
          5)))
                  = 5 * to_uint v_y{hr} + (to_uint v_x{hr} + 1) %% 5
          by rewrite uadd_small e5y m1 //; smt(modulusE modz_cmp).
        have ex2: to_uint (u_add (u_mul (W64.of_int 5) v_y{hr}) (u_mod (u_add v_x{hr} (W64.of_int 2))
          (W64.of_int 5)))
                  = 5 * to_uint v_y{hr} + (to_uint v_x{hr} + 2) %% 5
          by rewrite uadd_small e5y m2 //; smt(modulusE modz_cmp).
        rewrite exy ex1 ex2 e1 /=.
        split.
        + by apply frame_lane => //; smt().
        split.
        + smt(modz_cmp).
        split.
        + smt().
        rewrite (store_lane _ _ _ _ _ hs0 _ hmem).
        + smt().
        rewrite exy.
        apply Array25.tP => k hk.
        rewrite Array25.get_setE 1:/# !(Array25.initiE _ _ hk) /=.
        case: (k = 5 * to_uint v_y{hr} + to_uint v_x{hr}) => [->> | hne] /=.
        + have ->/=: 5 * to_uint v_y{hr} + to_uint v_x{hr} < 5 * to_uint v_y{hr} + (to_uint v_x{hr} + 1) by
            smt().
          by rewrite keccak_chiE 1,2:/# /u_xor /u_and /u_not.
        have ->: (k < 5 * to_uint v_y{hr} + (to_uint v_x{hr} + 1)) =
          (k < 5 * to_uint v_y{hr} + to_uint v_x{hr}) by smt().
        done.
      auto => /> &hr hs0 hr0 hr1 hfr hsafe hy0 hy1 hmem hlt.
      have hy: to_uint v_y{hr} < 5 by move: hlt; rewrite ltc //; smt().
      have e1: to_uint (u_add v_y{hr} W64.one) = to_uint v_y{hr} + 1 by rewrite uaddc //; smt().
      split; first done.
      move=> mem safe x hnlt hfr' _ _ hx0 hx1 hmem'.
      have hx5: to_uint x = 5 by move: hnlt; rewrite ltc //; smt().
      rewrite e1 hmem' hx5.
      split; first smt().
      by have ->: 5 * (to_uint v_y{hr} + 1) = 5 * to_uint v_y{hr} + 5 by ring.
    auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe.
    split; first by rewrite hmem init_cut0.
    move=> mem safe y hnlt hfr' _ hy0 hy1 hmem'.
    have hy5: to_uint y = 5 by move: hnlt; rewrite ltc //; smt().
    by rewrite hmem' hy5 /= init_cut25.
  (* iota, round counter *)
  auto => /> &hr hs0 hr0 hr1 hmem hfr hsafe.
  have e1: to_uint (u_add v_round{hr} W64.one) = to_uint v_round{hr} + 1 by rewrite uaddc //; smt().
  have l0 := load_lane Glob.mem{hr} _s W64.zero _ hs0 _ hmem; 1: smt().
  rewrite e1 l0 /=.
  split; first smt().
  split.
  + rewrite (store_lane _ _ _ _ _ hs0 _ hmem).
    - smt().
    by rewrite ST_succ 1:/# /keccak_round_op /keccak_iota_op /keccak_pround_op rc_eq /u_xor.
  by apply frame_lane => //; smt().
(* initialisation and exit *)
auto => /> &hr hs0 hsafe.
split; first by rewrite /ST iota0.
move=> mem safe round hnlt hr0 hr1 hmem hfr hsafe'.
have hr24: to_uint round = 24 by move: hnlt; rewrite ltc //; smt().
by rewrite hmem hr24 ST_24.
qed.

lemma uagl_keccak_f1600_ll : islossless UKeccak.f_keccak_f1600.
proof.
proc.
while (0 <= to_uint v_round <= 24) (24 - to_uint v_round).
- move=> z; wp.
  while (0 <= to_uint v_y <= 5) (5 - to_uint v_y).
  + move=> z'; wp; while (0 <= to_uint v_x <= 5) (5 - to_uint v_x).
    * move=> z''; auto => /> &hr hx0 hx1 hlt.
      by have := step_ok v_x{hr} 5 _ _ hlt; smt().
    auto => /> &hr hy0 hy1 hlt.
    move=> x; split.
    + by move=> hx0 hx1 hv; rewrite ltc //; smt().
    move=> hnlt _ _.
    by have := step_ok v_y{hr} 5 _ _ hlt; smt().
  wp; while (0 <= to_uint v_y <= 5) (5 - to_uint v_y).
  + move=> z'; wp; while (0 <= to_uint v_x <= 5) (5 - to_uint v_x).
    * move=> z''; wp; call rol64_ll; auto => /> &hr hx0 hx1 hlt.
      by have := step_ok v_x{hr} 5 _ _ hlt; smt().
    auto => /> &hr hy0 hy1 hlt.
    move=> x; split.
    + by move=> hx0 hx1 hv; rewrite ltc //; smt().
    move=> hnlt _ _.
    by have := step_ok v_y{hr} 5 _ _ hlt; smt().
  wp; while (0 <= to_uint v_i <= 25) (25 - to_uint v_i).
  + move=> z'; auto => /> &hr hi0 hi1 hlt.
    by have := step_ok v_i{hr} 25 _ _ hlt; smt().
  wp; while (0 <= to_uint v_x <= 5) (5 - to_uint v_x).
  + move=> z'; wp; call rol64_ll; auto => /> &hr hx0 hx1 hlt.
    by have := step_ok v_x{hr} 5 _ _ hlt; smt().
  wp; while (0 <= to_uint v_x <= 5) (5 - to_uint v_x).
  + move=> z'; auto => /> &hr hx0 hx1 hlt.
    by have := step_ok v_x{hr} 5 _ _ hlt; smt().
  auto => /> &hr hr0 hr1 hlt.
  have hst := step_ok v_round{hr} 24 _ _ hlt; 1,2: smt().
  move=> x0; split; first by move=> *; smt(exit_ok).
  move=> _ _ _ x1; split; first by move=> *; smt(exit_ok).
  move=> _ _ _ i0; split; first by move=> *; smt(exit_ok).
  move=> _ _ _ y0; split; first by move=> *; smt(exit_ok).
  move=> _ _ _ y1; split; first by move=> *; smt(exit_ok).
  by move=> _ _ _; smt().
auto => />.
by move=> r *; smt(exit_ok).
qed.

phoare uagl_keccak_f1600_ph (_A : state) (_s : W64.t) (_m : global_mem_t) :
  [ UKeccak.f_keccak_f1600 :
      v_s = _s /\ to_uint _s + 200 <= W64.modulus /\
      Glob.mem = _m /\ lanes_at _m (to_uint _s) = _A /\ UGhost.safe
      ==>
      lanes_at Glob.mem (to_uint _s) = keccak_f1600_op _A /\
      frame _m Glob.mem (to_uint _s) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_keccak_f1600_ll (uagl_keccak_f1600_h _A _s _m). qed.

(* ------------------------------------------------------------------------- *)
(* Equivalence with the imperative specification                              *)

equiv uagl_keccak_f1600_spec (_s : W64.t) (_m : global_mem_t) :
  UKeccak.f_keccak_f1600 ~ Keccakf1600.keccak_f1600 :
    v_s{1} = _s /\ Glob.mem{1} = _m /\ to_uint _s + 200 <= W64.modulus /\
    lanes_at _m (to_uint _s) = st{2} /\ UGhost.safe{1}
    ==>
    lanes_at Glob.mem{1} (to_uint _s) = res{2} /\
    frame _m Glob.mem{1} (to_uint _s) /\ UGhost.safe{1}.
proof.
proc*.
exists* st{2}; elim* => A.
call{1} (uagl_keccak_f1600_ph A _s _m).
call{2} (keccak_f1600_ph A).
by auto => />.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ Keccakf1600_UAGL_Proof.ec ◇
║  kapsam ─ 30630 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5c3925da8b24a1c20eeca30216f9a5fed1aeb6bd1c0dab7cdc32ee37137393d7cf44347d4bae863b847a0a327f517f7993f51f96a18e07cf63fdc260d28b9704
║
║  f04967a34a24d3c36dbacf6526207558e3574817c76f002099b1faa204e1150db503d1c5ce374a180dd9102714893f83fbacb304d894a4918c7aecc26d011b9a
║  bb8570493eaaf4d067f8786ae57875b98644e190b91b2f220a2dab01a2dde20f85b58572f601b5b261aa0bcdf5e7a88055e1a66a16a5c7f8a51db4ad1606117b
║  7e804880e314dce73ddd90f79e1745cfff77d2277fd7f5a8478fafa360b433fdfb5c89901193301b816c1d3448f7f39bd01243993878d0d9be48c5dfc9e40c35
║  ffb7c491d6ed414f4d59e0e919963ccf2ed43fa7fdf65968c4ff4b8cf5c89b244ba1b12dab91a1716cbd3d90b38b02cab7508c03b60ed859920feefefbe6935a
║  ce3a6c1fcb9d038fa19d8d053af642fb0d92881da3d46cf1757925993d0c75b08f73e95f02aa8928dfa2fdbc34f9bfb1f1e8ebdf6d9160036fbfe37afe0bbd52
║  b6ca6ad139c01a2a7e723c9b26b434d704f3cb275ac600dde93b6bbf071dc61f94d3885d5c120089902e94dce65259282a18c5f3ca70594bbf647cd92d651314
║  f8338c9498bdbc77d7647f6430e643fb7b39068242f5d0ac15d0ddf1699d220304149db59f6aaffde006872b8b086cd39db009e6059ab421765d69c558e8586e
║  5272eb61a512896f42947b2669e73b57f7d25379bdee1dcea36fc7f5ed53cbaa599d366fc34816bd65324bc3efcfce2134b1a7cdb5f6bb2caa1f16bc79ea4c40
║  60bf50593675cd2662891b5e6237b7a51e5f81eed7c180a46f97bb568fc42d64924da38b6611c88dda74ff0bc9baabecf0ef80602030a0d58e679a14b4170f57
║  df6dd8bdbb6d47a80011fdde3b16201bea4f00a6706ef60a51fc58bc94d103c0a3703e5584250792359c0e0db83c327965022cbacc87f2f9fa8b310187737050
║  17147504aeff403cda2a5f5ec0c790127a27dbdb1aa995ecd229ff43213dd0a58db7a0cf950cb579f23687b243c376b0c494c7c11b5554f8f78cb1197b3061f1
║  88a542909b80e7da86cc5d9dc1c6c6fc21995ad245707f506326088ad3d09eb89ea6fea396506a0b59f9ad816ccc7c35c7e80bc9724eb361be327af3d3315c2b
║  d8ef5b48984b71454ac5d05e8c62468c1397d66a90ba9f504149eae9697f9a06e443611681bcf38a8cc6edb9e12ec2fe5cd8e81f9b335437bc113dae7a739a0c
║  318df07187d03c32d9d49e5c45dc04ff2fec9b4f75aff9237e0561a16bb78aa92e624a7420d46b64cbd2aadb1cf47fcf30623d76a1fd109f5ec099b5ccc9da1a
║  8c53b7ea875250375d53ad8b0520faee0e7a01aaf3820c662927199f034db3abd5cfb28680adaa668e129a7451a0aff2991eb27225ae0141e38d10c727034ee0
║  9626d56a4a8334be68e1e27487718fc3dd1421472e32956cf4f7e1d207fa5df3ebf4a65650c79f49aee20dbb5929a8e7b22c166754db8694762f553c207841b0
║  d5e9cd7f1fa698b4c2bbba23e696ccbedecf4410db735084d19c9a9b7231aab057b3d0f237f84b5c3d511784d8e18d0ca91a2a48aab0fdccceb60cc5fc341c26
║  83b0b4921ee89acb833eee4b297fa2e9b1d28c4c03e6a53eab213bd7801615d40e419253b8b7fb61970c521d6b36edcb1f3f6fc8c6189eec08268b6477518157
║  35276eaebe93634721a72e3491b32cc90d49b7cdb2f08f5e4ba66d9dd6a531af3a936cac30009903892123ea423c4c8439fc286c075eec5f688f5c44e5bfc5bc
║  dacbc2a7658468037963673768e4e8ea25c3c1697e65db21b0f7b5c3b4ab745e3684af9e522d3c05ff286d9f50567a441cc2c9e24830e62f62e7ee58ac139b4a
║  04b3978e89e8b0024e0833642c4ddc07300572d76d5fe17c2a656f66d59fbceb6a340b402cf5140839ddd3259316f5bfaff51a9a85d59bbc3311584ef749e59d
║  52b7b1e5b7fcf1d3912b1819e9ae332affad2f103305256a9167593e9a3e7cd996ac1cfdf8041c2e8fe0a01ca354e572f8aac423bda658b2a4396f5dca194aac
║  02db22abd71524143e47d687473d5196937dc5632171ee18566e3df5dce1c8499bd92fc60415534e686d280ff3a339a8ed384a4022a8a41113242878d7e049c2
║  45bd7382cc975b3e0b73b696db6e257c794e8c980de8c15035b3dc8a33e72e15c3f4d71458e0f8136d41b7a1b9dd5a197e3965e6a640dd3d876fbc3c57a0139a
║  0b29c27abd819f0411c0363dd1bba2853ccc5023154b0a6d632154c8c12768e066b72db14c9a709998dc382d134463fc8108b16b36d7c4e1631cad320309aaa0
║  6930bf56c5dfee46b5c3a88b2c9b448e7ab86a88bf23afbf49ad3c7801ca871ca953a6d82b9bd86d25aa5c433d6825205e17764cda1bbbc6577ec0093971463a
║  e96f234d2818cdf37cea29add59df933df780e779e63612289579c9b773cfe8a8be9eabba40664be3fdf97c99ee3b1c206e79ef82ba6b4f0a051c89d07618aea
║  7c424150e5f6e90fb36f8fe5ab6bc2196203fa8cf990b5b79baa5657046dec14d8951b963ede54cc5c59596deebf941b1e1b19f04ae216c43634f79b75a762cc
║  e53b8c7d01fc54450d83cdc2d16b310508d61b7fa1bb616e7dd920ef4a69acf6e5e08d975eb3e72f7caef8075a49551b7b0b92f5035c3f54f69d2715f35855e2
║  9cc8c891f3e13c042ff9ae142015be2a5f17667a3b7cf020b3b1d8cd2c0f3c18fb40fbca76eefa42ea0cd0223b85fe8d03a3620961ab49cc4995fac1077bbdc7
║  b794003fa6192a55ef2f34f76669fdbec0d1d5cc069d4204244caaf8cda3894afd1af06ac26e52d44bc3e5481cd269f1f1bc8cea274fa7723ea544dd045f68b3
║  c413c9e597702b0b4e279846e0dd1d77be6f948536cd5cf2ae27149e113c5ecc359876d91ccd05e89ca863c85830dd4beb73db0c3bed873671011c1b1cf8e7bb
║  16b71121e10872d4d7cd73893874bda9f4d5ab97df0bd580b42da5b73a59896ac9d35310e401fee55e54e61e3128ac5848ae62cde5a6de2276241ab38f59bc5a
║  a10798b66480c5858d2c951040f2c058babf299838b831e9e7caca4e121128a378135afef4e6b43efe2b04ebb302d48d10f957a4d998931b76fe72437da9497e
║  48eef650b9dc680d693779290a14d3b8300b7ef39c8bb57b03f3c15c45e5adfcd9197e1b49c304bce539e049d5d0de99a7affb050f0303c29023ea80332f0f89
║  4a2f2ee1b1684ca0571e2a6f3d48a139cb84f7d010995924eae6af32a5cb18aa3bbd7214d920751517c67d21b3cf8c3ef58d13a7101dff7abc97e441b7dee53d
║  d04f4d97332b269eb3d624028a7e1039c05364418a9e819503c0d4bf9cd792725878ef92c2bd7a80080d3c35986db66af86145a2e88934fbd5f1a69945cd24c7
║  957de13196a03a68d8d2f1fa0fab641b99fa82057ca44d6ae0bb139693ef70f8f9d138e30164e78827cbfa2a2e498d0e6576100fa97e5869af5df510e91d629d
║  806f1817e285732ef2a09413c80b3f042a8f1a7056d56e6b0746b096b7c44b416dbce0bf2c9d95d84feff666353c84d3a267e758fc857a462156e5909f6703f0
║  21b011a46a98d0ac8db8f7784c74679aba1f4511d9df07996de7778d205fe2e35d08f19e90166156bd8a739e9be51f91f60c1a682d949f00d1bc10aa5d5d8f21
║  d739cdc0ef550f1e36dd8111567280b4b7ee5c19ebcca169084028a24de75f8f1de413d31ae126d863daf85805a765fce2142cfaae104002f055c7246bf3fc6e
║  21ee62f7daa8810f759c460cf09aaf3ef1c36d68df0d66be84ce693c597a4e7f2f0fc9645b40134825fd0e724d89ba2893ec3ca573f46d659580b5f480f041e3
║  753580528a53ef821a4e91f3277594b74ce01ec37552b2b5e3fcaf88ed9fa8514fef25c5fac6806784c740f847a78f3d06da9264290733c9f609b8b23c635b60
║  d4d666d2ddf6a0848d62bedd2d43322c15a34642b548a537c741965419074ec4013b8ceba0c243b7f0ae4ff5be80de47b46f3f041e367b20d8870f09ad90c083
║  7b91239f265bbb4f192dbc3b9a1df5b80ee10261a2693ebb35231d54269cf46be9ca55184483a28655e62bb30dcf190fa7b6bd0876a98b3b779e214d8e68cec0
║  06dac1f54787c4a9b1f3875d0ee69c29b31f9612d6c5564abb4f2999fd3112550e85796d8e865eea6e7e666d6f9090ebbca03145de932222d84f433f977e7b24
║  520ef6662f3624712a76b31a3574382b93ac5d980614e4e2665e843394aa51c24ff52cef302e454147a40ca036afbf5a5ab58c0b2c049ec169c221bb338e8ffa
║  1aafecaafe08b133e4fa9611a5d77ef7bb6768cfa1740e06f8a53fc7198bebfba6bfe094fcb32222b110b0cff93b828910fe4f9c3385556c305ccfc34435e865
║  958ebc6d23036815a671095f10da153e2657db7a6c3f85d742f218a09c689004524f21d47d3f51c97a41660b7f93d3e4c5aa0c4b0cc81d1fabf5539bf35ff958
║  05aebe2de7c8ed92bee3a32d349a3ec46739ebfcb657613925e703a3872295ba8af3d7fff9568cfb18b50504bfc80845e43fb1e6f680e45dad949d3ad7eeaf0c
║  09175d98c80439e95af01749764c1f4065a338466d096b0aecb40e1bfd31bfd59f1df555bf9b8b681a0ee94c18148e1dcc031456911de48ebe3e211ee85f0587
║  8cc39d1e2870c06e631548d1189557c1dd7bc8a60abdbc07f9a3667407f37ca3daed9d2ab0830b3519b573732af012d6bfaae0b0295e84513da8e25c05b46014
║  587a8a5de700d9e70d2d80490c6f1ae8d1ba99ebcdd3adfd018d86fedfe6b2f870d1c7feba6e20ecf2d4907477407be75ff8948b1873a372f7968424ca64219b
║  d45e3c130e33f66a28c45db5d6ac6d4a3b087fd4679b2bacc21f3c1933be82b3d4bf8749a713f2df8514a4ec3c6bf1ba0152e5db899ebe0ed6ccbb56d4f7421b
║  e8b2a43069d918f12095cc08994efab9f0aeed1e9069dfcdc1b5c53e8a0031bf2123a637d3d0fc5b4be0ef79139e11a1355d7119edd04747c01f8bcf05c0b6df
║  da0680e315e509f2c03d3d8b54800f19ab14ebab96d74f1ec7c2670db84b86f9c87ca6926af90fb6cd7a0dae3c986116879aaf791a7789b970520b96d3d15a21
║  a97ff0b163d37f48cfaac832586cdef5e2eec2e8fa4d81da9b0c1420ee719c492d9a45a28e5565500fb4d84c7f3dd249b035d61d225a4919113b736ef361cfe5
║  cbe48817c285938e11b23fc8959e2c971cb4357926b080d45966a25657b2dab4a766a741eeb0a0b367ef940408a30f24f4bdca2b9bc51ef0a4661b7600a09bc7
║  fb47ad9c76f99de2494b9b3986a98867eeb835770949d62a252f9fad7fdcd00f3f2d7becde77cb3c24f75d49ab913dbee032053b4215463ab5e23049d1304044
║  a519391fe69c707abf71b60bbb3f8266026a02b74a923a14705dd155e0bc13a510565649119e55a39e76d3cdcc627190c0dcd95b6437743d441334cf9b8b74c4
║  b9fd7b260e4ce77501a98e3ec445afda806bce74c9e0a33e85a42d8e80222c0afb7abbaaf9f279aa900249d112f0012e775c5901f526b2e31516ae0ea8d812a0
║  a9695fa9552afab9292ca1513d4c85e3c86ebe86eea5ecac43d1ebeaaaa0ba0b7e711558e2f121c5e0ab8c7b2cedab0d187f4ac7a49e9a10812080cb71ef0fdf
║  4d31e1c97535f900ba6e3d516631e31c62af473ec3dde47d780c5806f6890a5b8825f0a3e393e01b93167bac243ca704aa60d9cb53271d6e01825e289d849302
║  c279ba0dcc5a6ae4296f032d2f46aac079884ee71cff3c219064b016a5a4c4854bd26b34f1fa474454aaa0149cb7514297a7e13b4480bc60c7f1fa18c1b54161
║  8d76c99c214c98b8639ef5cc1a278c3ce22a1ac1d6f4365a0b862d09fe56fecc8fac430fccd4d48159289d26c394a77b5677bde10f8c4df220edc16671368ef3
║  b27f2f47d8556a5f62e31c97065fb2fd41ee2daaab15dd32dc71c71177e03f9944416d48505e7e0acb57cec53073ea7fbf423757139a0da10e65f54382c22438
║  d9ea9a16f541affb476e0561c11b4f29a7cbcbfa846edcaa8cd95c6148635211d08cc9fae6d13d17aa608d18c03326bfced1dd9a6407d407c1e86efd1a2ea760
║  3522f040acb3d98255b88f85c4658771a944b9c480bd503bb4dc1207e81352975327c00d15389e4cc496a682a238a78de1525da53b23136a4622b650203e44ed
║  ab999c5e9c8138aba881506b17d4d5e0dfb2b1057c21d2038ea7aa0d9c17daf9727a812e724e56db5ec3caa4246f6378842c1de53251c08d655386ad26cad8f0
║  e177e83fb9c7a10b0aff6797b18cf93966477d2b43356ea2bfb839f6660d0992afcaf66f135ebaec1935c7d8c594d16de34897b60fd3a1265113ed184cab4d62
║  f4ce2b905c9050694992ffad1bd5088a0c03fffd0f5f88ec5b69b2666a593a09f90df8cd86b5b59dd9debc28c459896051dd10fab79576e6c02dec453b1ac880
║  3040686bb2da38545b92b1c3ea2742afd00a45509ba4273c9ca4b3b4c330394f799fd5d9eb7589e25364b3000000000000000000000000000000000000000000
║  0000000000000000000000060d11161d25282b
╚═══ 1 ═══╝
*)
