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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ce7c4e506ebb5b900fc1bbc242c36092a462167b55579a3006581f48e77b564eb73ea48f76d0efa8f5a3016cd0817e6d07f96c66f5408327be12854c928bbb03
║
║  bc20c7a09500450ffbd30f9b05753af0a43f971907e7dd21a69a5eec201bda0c10a3c7eb20d80a0be5e671bede3637ce38851813a844f364bc3e8561e767bd7f
║  b027dfafd9b6d661e9ac9a5a0b4fa805a2a98dc61c0ac37ec929142f0eae0ed8e15593f0022368b8fe0ae5ff0b5f65fc6c224f068ea98071162a09331103faa2
║  3cebfe79f8ede23c6abcfcebfe5ed6166464792f341433b9715642a82d00bed5f2ca6751f844e8b37faec3c3f622257e492c85bf544248a32df0885c94675144
║  3107ebcb07fde3e0a6c60b6eaa80ae70235854a5253a6af2a2e12413ffac563c14799510263e4ac0a3de6ba0d44466222ea8ccbf568ed47c1985482b9ef4150e
║  5b37eda3518b9f2d690567ff392262aa1678b28485ed78e2eb37607d0c6e848ab87d964d33ae147aa049859f0539df5864296176eec4f6a90c7e128ef31956fe
║  05ec768a41abb6b9c38cf0d7de7c5c51d59b42f95da43757e8edfa3442a760ce72bdf73ff18b77b364910be0ee4a4d8672b059b2179e3b8537a1cfe746d19eec
║  cb1d97819ffed7b64c16ac52d439eca31d68d098bf6efa0dc550ab298f5daad4e79f06c81bcfe12bda929ba7c9fbc7321f29b0a874072252a18d036cc5fa3e14
║  ab7dd448281483f054ed15fb100480b4e9cfe09daaa2f3418087ba40c488e23a0fcca649fa42d7edabfd00f4252bef78d68c86cfc7b37bff1d7f200995ddd212
║  37377f1b1159c1274ed3f4377b6397c81169a08c52d0e94ffcbe6ba66c26d9dff39025d06e69cec151d290fc56431557776d7eb9f9a4cd7510ad4322774a30bd
║  b1973451c0f21cd5457ac3721b8841d66ba6bc6b439c2fa4065243587010bbf3effc4ef21f146cadb7f22315ddf0c8961f8e1510ec77d3532f5199ac23e49959
║  9dd2b1d0f0082193cb2c8279f0fb26e6e6a434dd2c186dd1e50e6f9b93465e97f3ebc0994f5df77defcd8b7e4fcc0b230196264b0148060b24f65b95f9c33672
║  457b458f7029d162277fe34b8a45498a666dfd2f9da17b1b5b19aba84f5d2ca957db4c67e7e4d9a6699662f39e3dc61e9cd98ba28b7019e48aa8a27be09969b7
║  080b869a3db1a287e23bed76948df0e0a3e27931e848be91fa971bbc24e37b1cb600bd3507ab1ecc89845673e3b863f632351d7a3088b5de0b85b38347e371bb
║  9339db57b4178d1172f334f3db03151ee367fbf8356ee13bc68d9fb4e38df6ec2fa7f2da608e5c2bfad6814ee7f7317d214f1fbddb2d2ce3c07592a02006082f
║  2d9125e8ba0a49efd4d811189afb63b76e92d13333b3667fd9075fbd9cff4854c718a22fc4d79c0529491189be049b2ceae3361dfb254f5ac1fe31096aa89861
║  c3e28106ed53fb457ec2e75672c5fef495655b563e4ddc1fe8c530931c27abda91bdcf7171ba16ac9bec020bb1247189fb92fe6323052bc037754561e573273e
║  0c26c49460fb2669d213351eb5455fed0b3e036de160d82101077f89b10ea94b58595e3adc98f8707599cdcad025eec717680beca122c7cceffd66ae54169632
║  e63958ceb4d86eaaf6f69e642e20142320260cf30761912d0d85af506adee265cc60aefe92003d647bc2cf5a011c48f4b2c8f5e49999eec0854102ddda8ca829
║  154c8df5e84824cb87f95400fb1afcb9bfca042f0e510ef2a0a6564475ea99a9ce0be7d80f3bd727b709976e014ba72ca8bf1fb92023b740584237f57423b4c0
║  43b6ca3c62888b72a264a3110303594e03d3e63cdb270ec09392962f6665f13687f9676647606484b5010555735d3612a95e3f8dad47710e0937bd193e5e0995
║  c642f7cdfca3432a5d9c646e72e222584958e0e943655bf58efa4cb9605f873264453122010775fbb0935094b84fb44ffaf72a90cb3f109e7c5a9b88c3ff133f
║  23232e095bca5b93d432c334c17c177a6736cc849f9d411b2b2799a894283481519a48438149bf42a451615dbe556876f7045310fae96d1fea2fac20f1d900da
║  7c690571330bf82a72f58c44f9765d604aca1dbea679c364c5d6ac11b0cbf00dabc03d1350a38ea752c9ab880f79468e7b4cf5841419dcd81452dce18022a57d
║  18ae40ac4530c7430ecc4147aac400432e6f2e078ec6afbefc39329d0f0b667646726b6232d73fa9ba2de8226c7163d32fd110d7581807818351b4a25d56bd88
║  a76e3e668dddcf9a13f25baff3e28b927c4baeac2a18f470142563cf65073427b9124910646b72e37a4ebf480084a7afa1c419c904fe55371ea547bd39731b8a
║  8deb780a5f3d31c57fa92f5023133e6172debe9d8495c85446ba1529f165cde370351bbefe4616aee1c1fcf41ca7f360e7fe9a3a4c610be892b5763e3d79a562
║  2ec0cd09e0c7e7b4affc10c3b63c415b5fbd8dfaa644d5558515205481d08fa94205e136bd348fd361c04df0df5f6793669a14516a684deb4b9cee2b3a4ea661
║  01edc17e0db29fccde0d05b7841f6f555bec8ae97bd60f05adae55a0f94b7dc318686b1bacfba466b0709ad493e45433783522240f01a2990b4b771608d9fd0b
║  279baa30fe8313a2939eddb072994bbf50915539789699d2d7be4f73537b1cdc751306ab356c4fb6e1fc459a4415cf175c6f3e2a8bcbdc517ad9effdff063eb6
║  a0d424e209dba401dba0e1588ab6d0345881f7485d5e357225faa3f4cfb965b96280064a2d05bb8f0fc9d3579a8b1ee7026204f398545e8e87928d402f1c48d6
║  916998dd27d3565068d49bf8f05bcb89ee63276ff221bc14a2caaf8b7da7bbdde33e50198c1675cefeaa33be808ba22f21676cd6eaf92c6e06a4fe161c60f33c
║  91996a9d9f2c677d57bfbd374f1bc356e937b9ff3f1b498342b4a9a96937b937e37dc49a4db4ee83486c74ab0f1d4a5f5f70ad1e1e2c8748bd3d166a04746b87
║  7c504ed812022a8ce0fe63655cbc0ceba1d3491f5377e03547c33666414ea253851b1e56b77b9e7bfaa07028c3ee759ffee76e271f25160b274b614d59966dcc
║  b06968f3b8cb5c13441ffe2f413734028b484ad115771004f1e7de951ba96459968159fcb0b92c6d2a3d1d7a055b11f8e21318bcc2ce8620f761e4809a647b87
║  73d0b6caf8a4292fab9149fa95ffdcf4cd12783887c8e8112007debc9b653e642e5acb07ebe85e950ac4d1372821c0640f471353db764172d1a6672f61fb2700
║  9c04def28e9c6a23b34297badb4bba34c89189ea4887eb33692e2fd983ab7bc19d782ab15362b4ce0adab4c63674f106ebc57ae4161c21b03408ee38bae53007
║  44e193ee223598375fe9508d265c8316dbf1d5c713035ba8e2a31ffe5a7a0001c1d4335dccc97ce3217b3c171683014e69e17a31a5b9e0987d775ca018cc0ada
║  cf89411e6fa2a8cdf676efd43eb59471748bba4b36e247daa4fb032744885fe9ca48a953b43d675bc2ab62f153c447aa321bbdc69e4978bfe7b99c4d742296a7
║  96038e9305ce39c23a9a905044d55935dcad5daf04ccf00eaa68cbca4bb1d010635bcbcdda72f87a85861a4920bb4c9f4d7fba0cb97daacbc3b97aab106da9ed
║  6c9e68b96c3236ae132bd0bb131f799f2fc39aec860b8adb36b02f827f760eeb604118a828f2d65b10222420d4632c61f3eed4c128f0eb7754214460c62e1433
║  25dc2794ab0eb37ff2ebbbd61aac7a9dbc3d1c07571b00419503103cc91c9cd286b45608ae7c5ed837a631ad7344ab6d9fde510465fad70e2be0e7dc49e0c72a
║  c44874f586872b68a2970b6e98017b2bd7c5a59b3574ec36d86736c555ac88975c5a8d80d0ba65797fe51e92df3555c0c320a7f7a30518d96853a04deaac192e
║  cebcd5a9642431b9620ba495b2256c5cb3794e33ccef898b41536544bd8ff1a665d4bc94a04454fb8f5b3ceedc6ba76357226f71e771de1dc8206f70f688f935
║  771f0f3e04eff9acf76a5243371da606090bc7de6aca9d7fa0edfe28ede305f6bee133193315899241bbe601368711596903117d6e6560731e5abb5bbeef8a28
║  767eddf0dcf259d0e5b77bd8a622c6ee8c2483d8cf031a8900e48236c8e105422b3b650421cce8f1139c6341424ccfdf7e63cefea97a81cb32d9a628c926a604
║  2e0a444c86aa11186d0342afd6f2d0d50e0cd28287f0c928fa4a86153fa4c53b92d192370f20da80539467480098d8fd408ffb263793cd907ea65e4f9ee58d5f
║  5b41a6808e755f226f63016a9a2a2ee5c5cc9f04436a68d9754580bde566bc29a79bc763274023292d892ce523dcf269f1f3eb76fa47d1cb9b014614d86692aa
║  889679d9a3ab44b9695b436def2633320f4e0518648c9b60699b6c5b92b3acbcf6f4af9d8a5cd998e297bb62247c50539db6ac715073d55aa1c20f6e89d0c587
║  b0237f3018b2df1e7b01c475549e7c01e0a6c15c9530709703204bbbd27eb404f564c0350612d708930b684008e330b7bfb8d4ff34be6df2bf2dca1227b9e84c
║  f8f1c8efef0d0341e098f9df6d0edf135234db7859273e7b19736aeabd93f6c4f2e48c366c827fa04da4c99ff8c16e59e16566b6cba97bad1709749cf72fc75b
║  4633dae962fbd83bcecccb795ab9a381f522797b19a54c3e5a235848134e3e472d651b941771623fe3a0f1fbfc9c53b7c9a2d89ee7169b06f96257b3dd1e0813
║  69e154b708314be710a56ae94cdc72153423e26f2f4e72d4ced8c6482ab8ac82ae2109a99e991996067a5a55ef533e1973771f0c8fd5416bce23aa1aac3b53d2
║  16e0657005858610813730501017258a1401d8919140927c65218ad9981addf9178fdf38219f943427a68c38012ccfb8b288664b0b3504eb0618329f6b08a4da
║  43004808bca5ae9a55da760626f41549d98a245b0ba8b495971a1ab6c82743d2eaab824005a54733ae60a4f54321c72ebedb5dbc6097abf4711e2d1660042df6
║  1aa6fea20cc3407f72bcba39a0d56cdaf48bfc1d0c7ea22a4f930f2291c96970641df7c988d1365add83371448f9c055769af2e52d8a17f2219d61aa3cff7f02
║  746940a20f3416e9dc09b467a7c0685be554ec6d786b2f489485faf191bbb40615c4b26f7777654db5f6b8ebdea38e5ef7359c9d5b7b966742a9d9059dc39214
║  b5552865ade066b56b2dcf741fda530de0ebcd3c59eec7e6fc064bc8430e5cd63b6113f31cfe17c78511cc689107f2f54659f79ed3479083f50b578c3e0aa16b
║  fb62927476608471511c4840db272b290563d6a5ada3d6098006ac90fe4c021144d759df17b6e8cc28c662c53aa81fced8e6bfc2db514bf25f5270e3ea8a1c24
║  e8f2beb4e45adab75c3805fcc875453bec0105eb87261a625718af708914c6da94681e82cba28770ca4035a9f728a0c4b5491ea2780912d32a0f6adc1bd0c7ac
║  47e94ea45a534906bb0fcabe800664da81bfc0752b1684622b14de73bb2c900bda903fdb6c4288c675757f3bdad6061a1bbf57083678e130aaade84a5cd07279
║  c39c0be654aaaa9de10374a68b8814f4c1de2e09c9294954623300ecae8d6f4d94212b754253ffb6140b9a8a581e19b5537bc92d3516f98b7182e7bd922739c7
║  ced6411d307a0d40357bad74e1f9044150baea3df25e2f2812df53c54b13d99e447bf04f7d047ecddb1c8d2005bef32362e6bfb5760fc0f281b57f4677d3c10b
║  240233ac2334fae4316ce9146bb0f3f981810c06e7a90c62c4b176ea562c350ca3c1fbbe873325e3062c66edaf7a401ea5ebc8f1eb74f2b9674f25ddc68624f2
║  51268caf2ce60a2ff0fe76b382ea0c3cd148b810d788478fa3ba9932b9d7ced2543fea619ef813af014bbd0fe7a57a1b476aaf6b3955c5c133b8b1a98fc2e379
║  dbe93cc21347c93cd6320899ce1dadb95c7cb3109b096adefa23e6719e873ad0ef26ba4059410cf31fee2f320d13d85159532225b0cf49ea08e130a7877dd338
║  b101e574223ea6b91fdce9a84d4536c28c7dc9bff492b97af41bbbaddfefb921c9b57667fe546b2eb009ae8ba48c595b7d2fb4c61c359c9e2d9307741dfe7da2
║  081a42b9c08f592ed899dba0843935ea8b9db22c3e19582b2bf180f7e69f36a329f2c43fe0fbe3d6108631386f5ebc2f94ca999473e20163bc919ff627902e5f
║  6e4ceceb2e2304dddedac2d269abecf21910ee0cf2244a7a973d40325a0757452fc02aa4f2146f50a810f880b177728cd072c888eeb0d9a3fae343de6f92a8c4
║  604e910e6c8fa41bfcfc9dd1e1d62eaab3c39e2f4460091b091cb369bfe83a2c0742612e24c1cde6d495551e20e657bb7dffa861df1bebb8d06377aece723439
║  95ad4ee63ce8fc0fe31d9b967925f02538ca5f8e3a34b7d767f2e4878f3e892fd089085d47ec3aa021798f79b39829fad210f66a6c9cc10a02f7d750c05fcac1
║  6663b397c65df2f637df3642737870ea66dd1aacfc37ea3b8f615ab70745871f912614d1b6a7df5f188e58c3be4a2851359276ebc2d3a0bb5bdb6cb1e3d2a691
║  041720557d7e7f85adb1c0c2c4e9195960686f87b4f6027da8bfcf24638a9fa9b5fc69717ca1b1dae0f3fb0327367093abb6bf071e5e8895a2a9baf540495c6f
║  749a0000000000000000000e161b222b333c42
╚═══ 1 ═══╝
*)
