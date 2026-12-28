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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  20999655ba02a69d2074e4ed382c585b1c1154f21607d418eef7b486f6230e2a225cb56412de23a36b9ff158d8ad696297d58369f28b72310ce3e7c7bbb2ec02
║
║  bc041741cceea0ae5514e44e76d19b87265db84d959aead451edf814f94ef6d93a49be5496d12cb4d9e20bce676b214c8d0ebc93670a9380797916c15fb0070f
║  1cad44d370ecf7952b8cc7f6c2ecf3dcc25e2acb759256a20595ac84dd11d40f175177b7e1dc224ba87e93719b64cea9ae38c597f5a54cf88e06373d26ef6ecc
║  dc3684b07696f3815c90f9bd4de2c96da0dcc427db9c6b1799abab1e9d1c604a0a9868f3d726e2a8342bb28fe15a6a651a519ba19f5453a1b18d7d4dd6dbd092
║  cfc141435eb06b2a2246e7c6d978f3d485cb73a1b5d2dffa2ee5e9ec6284d97aeaed0609982710aded9054138ce107c0502b559fc2ae5ec20bb35f69b99a5470
║  c34f463f317eb5ef32b5c7c1cb75d72d18df62ba142d965bc8836306b9912dd886fcc8d512bac0c726c66d6e2f628d9eacc0eab96e9ff960b11c8ce55895f491
║  7a11a61f041c03e60daaa4c0715badb394f3c4ba6bbda01c3f120f2debaf1e8e5d6908aeecd25ce3acd74b858c2a4a8bdd3df853337df9d3abea923066fd7af1
║  1f75c38ebdffb5920a86b81afe1348703a54f29e533ddcd9d6e43b06846c12e9dcd2767394cb5e767ae94bb551c08475a72ae9547e68c5c676828f0ac26afd73
║  4acf50c08bd973987ce6edc91f9f0579a2ace16cfb844967bf3997900f4ced4ff4907c652dfce1008d2acc8b432dafbf5fac4fa91ea434a051b48a645a523b36
║  53a0fede1bef4d8b11720606b3722e96043487447af7315c958a02886a0df2ecbb77fd70d6e84dcb1942eafc76282424ce1ee5223bb0c50e45c7dfc262124a85
║  762575cedd44567c470bf3d461b38a0e49908d9f222dc71745c1d1d1a8b75311959e48fa94a1e6437a15c457a79949e3f47343d1a2a18d480036c4d2feed8ad2
║  c3a66d685e5d840388df5d87146c2541e9a6a9aa0aa824686978a5e9254fb995871db2ed6fda14928181ab2ae7e6e37ba689cdf44d42d97f956d718e0f01d8c7
║  7839c87dcb6013e2c18e69c8cc0da6468afb0f047c4c479afcc35abfe0b3417fce24ef4bc69fbfbdde1d159f1654a1bd3afddd5ea250de08791383a224efe0ee
║  17116535e8c7c3515b16c5098334e1f9e4be044bbd943b5a86b25e5f17a5a7aee53fc75d63eb4fc085eb2ea2daebafef95c08f5ec0559eedd613b71ce1148187
║  e99e89f559575d08267b06f7241ffb824f54452a3a4ea6e64a692bc228af21027d9a07f0f24d4821c2fc2c168ce86a3ef88a5669e2e577ff27283288cef8efab
║  a4a483037a12f3018b6809cdd17c3474dff14721dd21d0884f471d1ee4c6b50b5f757b630966f5001198453d15e996da275d577afd23fe002d04c3be27cb6dff
║  44eab0b488b807fec124e824815461aaf8e326cf9bbbc1f36d05154a4d01b1b4022a6580980acf03939cd22ca1b29a17c2bcdc2186e8cea171fdd782f5568bae
║  48d7b6ab95f688920798dc1ba0372f4d53588f583a7723a485c75d0e0ea7e8fd8d6f70393d32cb968c4d58ebf22ba018543f5c38f3cdc469767f7869a672cddd
║  6ede75e6074b1d0a1e7898e9b4bbe74227bf70cf1d89cf1a624f4499e3b035f9b2b491509d4c52b13544d80754718ddd09231044c74bfb1a46e3e1f463092f32
║  79a44155842c15edf0eaac180b123bc7520bc851b9ebd2ef9a0f903e433cc5d9b1b281f4fa2fa4af5b015111f024325b457e5106674c091f8e739fb947b14295
║  da8d637ae97b562e7d7bb3e47244d9f209ebf07ce3d26e55d86619e23abf9059f4fd46868ebde0dacb1d01e7316cd8a3e00e34698ad27abbb2759f977fb8f273
║  384c2423f3f786a566e767f9e7ef3c9e70729fae7c29126bb27789d55345fee99d2fa7f8f356429039bbea9c8f14ef02c64f6ae38b066627937503e31064815f
║  ad84604cbf205295c8e9b4cbf61a799d730ed163616f053dba82c8ac808e932d5b911c84c7482da2e01bb5c09c884c914db224412abab35dd10cd482e2110324
║  77f0f7fef2791372840208ac0b5c129b5188bfbb7945dceba2601c9b64243a5924249e4834d23b5f8b8eb93a0e32f27f788007d2be9c190cc0a66158905de6a2
║  d3d627de2728379af549aa70df2bea2eb15ed6df1ba7e3f25560017c556b46d06068c69a58e886ab632c48834223d2706346c184d906e78a2ed0f2ac518710fc
║  5fec87511b990c4e0b6b3980822a35eac6ce2f52376c86de3d4e89269b9bfb15d848d3986002be18ad3852db61b10eae3dd0a85ed3c8686b92082e73989b2244
║  30ae226b22658913c0d4599430f0c13b19f85a0cd21fa7b39dd58dc212efdc1ab26b392d4f39f3b2cb283c4110de7768066f18f88dd661cec0005d11f457b46f
║  9313aa798fc7195e5d358f89e05c6f759c5dce43571532086369cb0a3282d3f06e8319225cf64124fcde65286f2445e70538ba4972cd9e197b8b4e1dce3bd902
║  06369be25a3e7619b605b7b15c0090600bcf6170fee5e4a6f5596b3406ff9ef2066d8ace484b71283e7ae52b3f73ac13d14bdd3e8fed102358f3c50db06a1911
║  06a747b132afb1af5d887ccf04d10470ad925a21842b12b0bf94a16eea1531177e318f6709f2e3cb0675e9271b1e1d112edeacaf9d582857f59b3212b7bb4076
║  d011925be2c1957c67f89c2a9e8745264f298ebb94a34ef4796ef3fa0105ceb1c33cb2dd1b27bc5f06875ee89edbcff4a7d0dc0917b690134dc356cac09744c1
║  e1d1a455507bbefc186c77d8ac9a825b2aad0f0c84b64bc852705e5e9590ca0caa43d2d8507366de12fa046d209917d91b56f6bdd4c5b2bdcbd6675695d45cd1
║  5e5bf16cc03783767125edfe95717280694f96daa88f4ca294c35fb0995589246a85ce0bcfb1bbd508b9a43c4ab2a8a75473dec0671590a58583344942e76811
║  41bf2f3057f838d7377e3b68b6e9cd25d59d6f430eab4c5ef4b32b5475b4266035ce6dac79c60da4f579625cf7879e600bc467ba6bfaf5a1f28ae559764ca2db
║  d1b8691827eedbdd6f01a776b347bc68fd4bd6c7e8daef989c072134a1f735fc585fdf5c47db17f861e9242f675f18f4838d7262165d7caafd98476c8bf8a4af
║  48c38777489c226d795f8a7aebe06c8a5e1d6c635c50c70aabd1dc2638f9d89aaa3250991a073dc69653fbe22d47d57e66a9d3110001d79509ef6b1641da2467
║  d76f08c07e904af165f0fa88399862e3f31dd259811f6f4d9fc0dcdcb25b329a35cfe6d300d9efd17cd01cdd1765787f19f667b842c6db3ff5fd8f3a86d8eec5
║  902d8ad23664ea40bf0c39acea632c6cffa28e528f832c84c4c87074bc8324d809fb845f4e342c314a5a864b54fdd11a3cca8974dd115237e7174cd7e6b70fc9
║  fb731c699d0bd3aa0f914468bab81bf34b04b52863e7ab3bfb3563f38ce58c4a2ed11b5579ab02a8a732cbcc72fd373b35a9d51feb5cef847816e389d2ffa01a
║  91fac3fdf08a1194c3e9ed696aeaf4abe64de6680c009892241357b8203dd51794703948916b181e55c12f3e9a8554589212af97995b6fbe935d486ddab5d23a
║  129ec5abf26391ddb8e945d190e1f48f581d1ab36f04312196a1bf8d8b18dbf7d2099da532dd4c0b2be8b72fbf4e3dffc934d0354b886eabcd432de900239a5e
║  da83d0b329d1199f385a2cb547bfe7020130f4ba213bc1829271dadfa3a5a56ff45c27a95ca8b70c427f5f0d3fda1d7308fd7095d8daa43e8b6ca636d15c73d7
║  0aff54b938e2ea012a0efee1390722d359328cc48a7202af3d016ac0724acdcd6fab31aaa0e555adba6eae73fe1bd45db9ac01d8dd7a2f764ef8de3aa9a39e25
║  5bb17c1b29910050a15865dd2d3f695ea2a6576e8086d3cfff856545b18df569be800014fd7315d37b5fa9be57f1477219d20ce37c621ccefd57ea3a31da6cee
║  849052f9367b00f7dc1a20be8af7ddf1c55a5fcda26d32ca9f1213dad2fad22dfc36ea2e01b51ffa1f8b6d7c3a83ccfa5e8766906980e9b09620a4c923fdd7b9
║  1b2b9729edb7f4385a95f14f251cd080d7f00cc6a312b34037b55802e7f886f321894bc6c40df03920dfe097085f031d58fe1dded0a6d349136a8b9b900dd249
║  90c00882ffaea9c158fa8e2bdde6e202c5773aea6318cabdc9dca9aa1e3826e302b69bdae82639f508f121e49f1ee2e27deed63ff364700c922d9a11a90632b1
║  84eebb75c2a91632cb0df0017a6ade2df27568e5d34b63026b76c82cc6274c431e6e225830c5040f68bf0de4f042cb193d4a64d354a279a11bd93abdb31db7e9
║  68f9d01539c8c8030b5d1fa11aca24c2abaed6c4b79a449e9052e7db9eacb1311cc98386c3164338b41e7501a18b89cd513abc15315d1b7692b20443d7666b65
║  06c9ce935a27644a71c7b9d080fc2fd4035764076fd6b0622d2475abbc6ddee878647dd41fbdd15936239a206e7ef5f83e0ff5465fc79ebe078530a20e5c5057
║  08d3023427ef9ef98c399810536b7e6b1d77025ab6596ac8af2c0360f969aa9540445337ae92a94910ac2bd15499d07626d254cfa77c33297c1b89ed77c29cca
║  189c3d81178518bb7ab2a1d5bda12ac5051b322a5473505ac0e4ffcdd3c3e28755a9a068263c85f5a854bc84f36cc58070750610e1ddaec0674e61e99342fc72
║  6a5d21299f75b8ce4e27eab94bab1ac6076a933eca81aba17bd7ece7b7ce2570b71c4729f48816c438ac013abb2b36735f679aacf5f95811b5fa045ac4354c31
║  15f7adedcd1de5e3ac3dbc0550a9204d05fd0244b29e0da3b2b922721990f035ce81f39f9f2d67bf72c58e5303ee7f7841d51df4535acdfb22802674ab7842b0
║  e59e098217a05e1e7f90e5c85c454b73d4226a793d4ebd521a09df79be94128c0654da14d4dedc53e80985e4882f7049020890788b4fe3081f42138ce08cbfe7
║  d734017bac99cb3775078f3c8ecc97dde477d01d283de472b955347dc3bf77369c7f07c194ce88a6904bc0b2e0904aee75db03f4aa9bcd14d0cf03384598ca9b
║  fa3df20fc0487c223aada768543dce7a89bec8e940592871406bd2165e5914c470aecc1c559fad585e6da7143dc15a138f2f5d5609329f38797ef195aefaef1d
║  226ba37c04b870222338bc07f73909aadba9fe04af38181f295bbbbca579dd0dfa7f846a1a9939a0fdb10eceb99deb0a47c543d05fdd090cc23fa0581c11fdf5
║  22a112138a2013a9306d1fcd5c025d66eb2e29e80e6fef22922a68559b421728f8b55897f3bb215946e5b0e852a4b4ab1821ac04a5335eb3b48feca24e3d4bc8
║  2c02aced447ef512ecd506b22414168f29d246c52c7f5c8e0940b07acfbda3237f6006ebae608c0e3ff62c2c32b02a839ecbe0efb1325d4ff3bceef39d33e5c4
║  619d1064e70d669a3af6925532d55094fc185e6bb7c452bd31617604d40bfeb4b95d1f1b722ee6fcaf47545d970381ad0de71f9524822180a2b8c92499f844be
║  1345d3a324adcc06f7164de8a3df0afcb1f9c9f91ef4f51783bd6025ee4ca4272d39205f3d288a8b9546762f7c0a448483a28ee1ddcd3897a35da91d1629714f
║  d09d2b5564c6b56cd308b3ba507eb764cb70f20f53060162c878b98541c7d3f53b7d3c6e077851e8a679fcf15c64d3946178d478ee4e6fdaa1c02ec97d1290c4
║  ae732d7059192d376fab898ad60dda9332f1a31bec66da4330272bf285912f38502091e929d63aef3373dd9672a62ff56d4756912e4c9221d499ed7d9b7dc6ff
║  d947586bbc11973b76c1befa2d68b37dac566e43cc5c007828c4418495c0db03684550f85dbce2ea3903ea791f6ad17e31745155128c839536c631dee3db6e3d
║  b11abe29b69376bd8c9bea4d77908498352e8b4542386fa4d9f2bf474db4f18e225380547f519d5049efe11f3d6b14a832ca4eb7119c8baaac3df46ade6f5503
║  0785347b4af92bff990882f54613260d68cb37833ceff8c0c1b8c55460c8d461eeadb6a0c1d4705466f1fc06d9a69e72bc862076ce0ff8091c2913d8df2547b8
║  737c70c0b5f6eb787832a0c29d030717d5f37d7e62d8b364deb32560b2599267181d897667553f98bf6d46a5d4b6b391a9dbf1e5ce26572a6f339a184cb7aac6
║  2cf81513fb80f5860bf79523bd63f6d77c64b78df8ec8f02b5c25e3480d9e2675f6a1d28350c136bb9c4ca8ff24e3237464bc0f6daa7a47e4d346478d32efa37
║  a08429286c1fe7c16be46b3f02a8c21e05ff69afc8df40bd1252f61d63ca2109d8d16429b111977c32ea36247450522a0bcd47b13188071de3a984518cb2ef80
║  805eb996a9104b845780b0043a818ee7cae6db3cb88c8fa6b1239c1d5f20503f056a7e81561700709744dce8c3d107cddcdea031379d27ff67ecf0b3337b4059
║  e8f8714ebd58c0aecb37f3336a660f31fdec7aa3b21f7570fd6b35694101b8a39b4c56685b42eead31643863363a5d38ccbc832b303b46f469a8acde7c7d938c
║  0b24506a8cd7e1057d8cc41e909798b0d7e4fa071a1b4f5f758297a1b8f6fafbfc222b3a5762668fa5b5d7253c5c606890d5da028f97c0cdd1d3e9f200000000
║  0000000000000000000000070b13212b2d333c
╚═══ 1 ═══╝
*)
