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
