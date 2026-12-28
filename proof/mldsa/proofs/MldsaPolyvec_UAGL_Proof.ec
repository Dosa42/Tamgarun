(*
UAGL ─ MldsaPolyvec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* polyveck_ and polyvecl_ add, sub, reduce, caddq, shiftl, ntt, invntt_tomont and
   polyvecl_pointwise_acc_montgomery of ML-DSA-87 (k = 8, l = 7) and ML-DSA-65
   (k = 6, l = 5).

   VG            the loops with the vector length as an argument; every extracted
                 procedure is equivalent to its loop at its own length (_87, _65)
   v*_h, v*_ll   the effect on each of the k polynomials, termination
   acc_ph        r = sum_i basemul a_i b_i * 2^-32, |r[j]| <= k (q - 1), k <= 256 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof.
require import MldsaPoly_UAGL_Proof.

module VG = {
  proc add (v_c v_a v_b v_k : W64.t) : unit = {
    var v_i : W64.t;
    v_i <- W64.of_int 0;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_add(u_leas v_c v_i 10, u_leas v_a v_i 10, u_leas v_b v_i 10);
      v_i <- u_add v_i (W64.of_int 1);
    }
  }
  proc sub (v_c v_a v_b v_k : W64.t) : unit = {
    var v_i : W64.t;
    v_i <- W64.of_int 0;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_sub(u_leas v_c v_i 10, u_leas v_a v_i 10, u_leas v_b v_i 10);
      v_i <- u_add v_i (W64.of_int 1);
    }
  }
  proc reduce (v_a v_k : W64.t) : unit = {
    var v_i : W64.t;
    v_i <- W64.of_int 0;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_reduce(u_leas v_a v_i 10);
      v_i <- u_add v_i (W64.of_int 1);
    }
  }
  proc caddq (v_a v_k : W64.t) : unit = {
    var v_i : W64.t;
    v_i <- W64.of_int 0;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_caddq(u_leas v_a v_i 10);
      v_i <- u_add v_i (W64.of_int 1);
    }
  }
  proc shiftl (v_a v_k : W64.t) : unit = {
    var v_i : W64.t;
    v_i <- W64.of_int 0;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_shiftl(u_leas v_a v_i 10);
      v_i <- u_add v_i (W64.of_int 1);
    }
  }
  proc ntt (v_a v_k : W64.t) : unit = {
    var v_i : W64.t;
    v_i <- W64.of_int 0;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_ntt(u_leas v_a v_i 10);
      v_i <- u_add v_i (W64.of_int 1);
    }
  }
  proc invntt (v_a v_k : W64.t) : unit = {
    var v_i : W64.t;
    v_i <- W64.of_int 0;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_invntt_tomont(u_leas v_a v_i 10);
      v_i <- u_add v_i (W64.of_int 1);
    }
  }
  proc acc (v_c v_u v_v v_k : W64.t) : unit = {
    var v_i, v_fp : W64.t;
    v_fp <- u_sub UStack.v_sp (W64.of_int 1072);
    UStack.v_sp <- v_fp;
    Glob.mem <- u_zero Glob.mem (to_uint (u_frame v_fp 24)) 1024;
    v_i <- W64.of_int 0;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) < to_uint v_k);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) < to_uint v_k);
    UMldsa87.f_poly_pointwise_montgomery(v_c, u_leas v_u (W64.of_int 0) 10, u_leas v_v (W64.of_int 0) 10);
    v_i <- W64.of_int 1;
    while (u_lt v_i v_k) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < to_uint v_k);
      UMldsa87.f_poly_pointwise_montgomery(u_frame v_fp 24, u_leas v_u v_i 10, u_leas v_v v_i 10);
      UMldsa87.f_poly_add(v_c, v_c, u_frame v_fp 24);
      v_i <- u_add v_i (W64.of_int 1);
    }
    UStack.v_sp <- u_add v_fp (W64.of_int 1072);
  }
}.

(* ------------------------------------------------------------------------- *)
(* The extracted procedures are these loops                                   *)

equiv vaddk_87 : UMldsa87.f_polyveck_add ~ VG.add :
  ={v_c, v_a, v_b, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_c, v_a, v_b, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vsubk_87 : UMldsa87.f_polyveck_sub ~ VG.sub :
  ={v_c, v_a, v_b, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_c, v_a, v_b, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vaddl_87 : UMldsa87.f_polyvecl_add ~ VG.add :
  ={v_c, v_a, v_b, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_c, v_a, v_b, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vreducek_87 : UMldsa87.f_polyveck_reduce ~ VG.reduce :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vreducel_87 : UMldsa87.f_polyvecl_reduce ~ VG.reduce :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vcaddqk_87 : UMldsa87.f_polyveck_caddq ~ VG.caddq :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vshiftlk_87 : UMldsa87.f_polyveck_shiftl ~ VG.shiftl :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vnttk_87 : UMldsa87.f_polyveck_ntt ~ VG.ntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vnttl_87 : UMldsa87.f_polyvecl_ntt ~ VG.ntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vinvnttk_87 : UMldsa87.f_polyveck_invntt_tomont ~ VG.invntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 8); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vinvnttl_87 : UMldsa87.f_polyvecl_invntt_tomont ~ VG.invntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7); last by auto.
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vaddk_65 : UMldsa65.f_mldsa65_polyveck_add ~ VG.add :
  ={v_c, v_a, v_b, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_c, v_a, v_b, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6); last by auto.
by wp; call poly_add_65; auto.
qed.

equiv vsubk_65 : UMldsa65.f_mldsa65_polyveck_sub ~ VG.sub :
  ={v_c, v_a, v_b, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_c, v_a, v_b, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6); last by auto.
by wp; call poly_sub_65; auto.
qed.

equiv vaddl_65 : UMldsa65.f_mldsa65_polyvecl_add ~ VG.add :
  ={v_c, v_a, v_b, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_c, v_a, v_b, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5); last by auto.
by wp; call poly_add_65; auto.
qed.

equiv vreducek_65 : UMldsa65.f_mldsa65_polyveck_reduce ~ VG.reduce :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6); last by auto.
by wp; call poly_reduce_65; auto.
qed.

equiv vreducel_65 : UMldsa65.f_mldsa65_polyvecl_reduce ~ VG.reduce :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5); last by auto.
by wp; call poly_reduce_65; auto.
qed.

equiv vcaddqk_65 : UMldsa65.f_mldsa65_polyveck_caddq ~ VG.caddq :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6); last by auto.
by wp; call poly_caddq_65; auto.
qed.

equiv vshiftlk_65 : UMldsa65.f_mldsa65_polyveck_shiftl ~ VG.shiftl :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6); last by auto.
by wp; call poly_shiftl_65; auto.
qed.

equiv vnttk_65 : UMldsa65.f_mldsa65_polyveck_ntt ~ VG.ntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6); last by auto.
by wp; call poly_ntt_65; auto.
qed.

equiv vnttl_65 : UMldsa65.f_mldsa65_polyvecl_ntt ~ VG.ntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5); last by auto.
by wp; call poly_ntt_65; auto.
qed.

equiv vinvnttk_65 : UMldsa65.f_mldsa65_polyveck_invntt_tomont ~ VG.invntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 6); last by auto.
by wp; call poly_invntt_65; auto.
qed.

equiv vinvnttl_65 : UMldsa65.f_mldsa65_polyvecl_invntt_tomont ~ VG.invntt :
  ={v_a, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5 ==> ={UGhost.safe, Glob.mem}.
proof.
proc; while (={v_a, v_i, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5); last by auto.
by wp; call poly_invntt_65; auto.
qed.

equiv vacc_87 : UMldsa87.f_polyvecl_pointwise_acc_montgomery ~ VG.acc :
  ={v_c, v_u, v_v, UGhost.safe, UStack.v_sp, Glob.mem} /\ v_k{2} = W64.of_int 7
  ==> ={UGhost.safe, UStack.v_sp, Glob.mem}.
proof.
proc; wp.
while (={v_c, v_u, v_v, v_i, v_fp, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 7).
+ wp; call (_: ={UGhost.safe, Glob.mem}); first by sim.
  by call (_: ={UGhost.safe, Glob.mem}); [sim | auto].
wp; call (_: ={UGhost.safe, Glob.mem}); [by sim | by auto].
qed.

equiv vacc_65 : UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery ~ VG.acc :
  ={v_c, v_u, v_v, UGhost.safe, UStack.v_sp, Glob.mem} /\ v_k{2} = W64.of_int 5
  ==> ={UGhost.safe, UStack.v_sp, Glob.mem}.
proof.
proc; wp.
while (={v_c, v_u, v_v, v_i, v_fp, UGhost.safe, Glob.mem} /\ v_k{2} = W64.of_int 5).
+ by wp; call poly_add_65; call poly_pointwise_65; auto.
by wp; call poly_pointwise_65; auto.
qed.

(* ------------------------------------------------------------------------- *)
(* Element i of the vector at v: ADD Xd, Xv, Xi, LSL #10                      *)

op okv (v : W64.t) (k : int) = to_uint v + 1024 * k <= 18446744073709551616.

lemma leas_poly (v i : W64.t) (k : int) :
  okv v k => 0 <= to_uint i < k => k <= 256 =>
  to_uint (u_leas v i 10) = to_uint v + 1024 * to_uint i /\ okp (u_leas v i 10).
proof.
move=> hv hi hk; have h0 := W64.to_uint_cmp v.
have es: to_uint (i `<<<` 10) = 1024 * to_uint i.
+ by rewrite W64.to_uint_shl //= pmod_small; smt().
have e: to_uint (u_leas v i 10) = to_uint v + 1024 * to_uint i.
+ by rewrite /u_leas W64.to_uintD_small es //=; smt().
by rewrite /okp e; smt().
qed.

(* loop counter: U32, k <= 256                                              *)
lemma cntk (i k : W64.t) :
  0 <= to_uint i <= to_uint k => to_uint k <= 256 =>
     (u_lt i k <=> to_uint i < to_uint k)
  /\ to_uint (u_add i W64.one) = to_uint i + 1.
proof. by move=> hi hk; rewrite ltv 1:/# 1:/# uaddc //; smt(). qed.

(* ------------------------------------------------------------------------- *)
(* A loop that writes polynomial F j to element j of the vector at c          *)

op [opaque] pinv (c k : int) (F : int -> wpoly) (m0 m : global_mem_t) (n : int) =
     frameN m0 m c (1024 * k)
  /\ (forall j, 0 <= j < n => vec_at m c j = F j)
  /\ (forall j, n <= j < k => vec_at m c j = vec_at m0 c j).

lemma pinv0 c k F m0 : pinv c k F m0 m0 0.
proof. by rewrite /pinv /frameN; smt(). qed.

lemma pinv_rd c a k F m0 m n :
  pinv c k F m0 m n => sepN c a (1024 * k) => 0 <= n < k =>
  coefs_at m (a + 1024 * n) = vec_at m0 a n.
proof.
rewrite /pinv => [#] hf _ h2 [->> | hd] hn; first by rewrite -h2 1:/#.
by rewrite -/(vec_at m a n); apply (vec_frameN _ _ _ _ _ k _ hf hd hn).
qed.

lemma pinvS c k F m0 m m' n :
  pinv c k F m0 m n => 0 <= n < k =>
  coefs_at m' (c + 1024 * n) = F n => frame32 m m' (c + 1024 * n) =>
  pinv c k F m0 m' (n + 1).
proof.
rewrite /pinv => [#] hf h1 h2 hn hF hf'; do! split.
+ by move=> x hx; rewrite hf' 1:/#; apply hf.
+ move=> j hj; case: (j = n) => [->> // | hne].
  by rewrite (vec_frame32 m m' c n k j) // 1:/#; apply h1; smt().
by move=> j hj; rewrite (vec_frame32 m m' c n k j) // 1,2:/#; apply h2; smt().
qed.

lemma pinv_end c k F m0 m n :
  pinv c k F m0 m n => k <= n =>
  (forall j, 0 <= j < k => vec_at m c j = F j) /\ frameN m0 m c (1024 * k).
proof. by rewrite /pinv => [#] hf h1 _ hn; split => // j hj; apply h1; smt(). qed.

lemma sep_elem c a k n :
  sepN c a (1024 * k) => 0 <= n < k => sepN (c + 1024 * n) (a + 1024 * n) 1024.
proof. by smt(). qed.

(* ------------------------------------------------------------------------- *)
(* The loops                                                                  *)

op wadd (A B : wpoly) : wpoly = Array256.map2 W32.(+) A B.
op wsub (A B : wpoly) : wpoly = Array256.map2 (fun (x y : W32.t) => x - y) A B.

hoare vadd_h (_c _a _b _k : W64.t) (_m : global_mem_t) :
  VG.add :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k <= 256 /\
    okv _c (to_uint _k) /\ okv _a (to_uint _k) /\ okv _b (to_uint _k) /\
    sepN (to_uint _c) (to_uint _a) (1024 * to_uint _k) /\
    sepN (to_uint _c) (to_uint _b) (1024 * to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _c) j = wadd (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
    frameN _m Glob.mem (to_uint _c) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_c = _c /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k <= 256 /\
       okv _c (to_uint _k) /\ okv _a (to_uint _k) /\ okv _b (to_uint _k) /\
       sepN (to_uint _c) (to_uint _a) (1024 * to_uint _k) /\
       sepN (to_uint _c) (to_uint _b) (1024 * to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\ UGhost.safe /\
       pinv (to_uint _c) (to_uint _k)
            (fun j => wadd (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j))
            _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_add_h (u_leas v_c v_i 10) (u_leas v_a v_i 10) (u_leas v_b v_i 10) Glob.mem).
  auto => /> &hr hk hc ha hb hsa hsb hi0 hi1 hs hinv hlt.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [ec oc] := leas_poly _c v_i{hr} _ hc _ hk; 1: smt().
  have [ea oa] := leas_poly _a v_i{hr} _ ha _ hk; 1: smt().
  have [eb ob] := leas_poly _b v_i{hr} _ hb _ hk; 1: smt().
  rewrite ec ea eb rs oc oa ob !(sep_elem _ _ (to_uint _k)) //=.
  split; [by smt() | move=> _ mem safe hC hf hs'; split; 1: by smt()].
  apply (pinvS _ _ _ _ _ _ _ hinv) => //=.
  by rewrite hC (pinv_rd _ _ _ _ _ _ _ hinv hsa) // (pinv_rd _ _ _ _ _ _ _ hinv hsb).
auto => /> &hr hk hc ha hb hsa hsb hs; split; first by split; [smt(W64.to_uint_cmp) | apply pinv0].
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rlt _] := cntk i _k _ hk; 1: smt().
by have [h1 h2] := pinv_end _ _ _ _ _ _ hinv _; smt().
qed.

hoare vsub_h (_c _a _b _k : W64.t) (_m : global_mem_t) :
  VG.sub :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k <= 256 /\
    okv _c (to_uint _k) /\ okv _a (to_uint _k) /\ okv _b (to_uint _k) /\
    sepN (to_uint _c) (to_uint _a) (1024 * to_uint _k) /\
    sepN (to_uint _c) (to_uint _b) (1024 * to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _c) j = wsub (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
    frameN _m Glob.mem (to_uint _c) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_c = _c /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k <= 256 /\
       okv _c (to_uint _k) /\ okv _a (to_uint _k) /\ okv _b (to_uint _k) /\
       sepN (to_uint _c) (to_uint _a) (1024 * to_uint _k) /\
       sepN (to_uint _c) (to_uint _b) (1024 * to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\ UGhost.safe /\
       pinv (to_uint _c) (to_uint _k)
            (fun j => wsub (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j))
            _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_sub_h (u_leas v_c v_i 10) (u_leas v_a v_i 10) (u_leas v_b v_i 10) Glob.mem).
  auto => /> &hr hk hc ha hb hsa hsb hi0 hi1 hs hinv hlt.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [ec oc] := leas_poly _c v_i{hr} _ hc _ hk; 1: smt().
  have [ea oa] := leas_poly _a v_i{hr} _ ha _ hk; 1: smt().
  have [eb ob] := leas_poly _b v_i{hr} _ hb _ hk; 1: smt().
  rewrite ec ea eb rs oc oa ob !(sep_elem _ _ (to_uint _k)) //=.
  split; [by smt() | move=> _ mem safe hC hf hs'; split; 1: by smt()].
  apply (pinvS _ _ _ _ _ _ _ hinv) => //=.
  by rewrite hC (pinv_rd _ _ _ _ _ _ _ hinv hsa) // (pinv_rd _ _ _ _ _ _ _ hinv hsb).
auto => /> &hr hk hc ha hb hsa hsb hs; split; first by split; [smt(W64.to_uint_cmp) | apply pinv0].
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rlt _] := cntk i _k _ hk; 1: smt().
by have [h1 h2] := pinv_end _ _ _ _ _ _ hinv _; smt().
qed.

hoare vreduce_h (_a _k : W64.t) (_m : global_mem_t) :
  VG.reduce :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _a) j = Array256.map red_coef (vec_at _m (to_uint _a) j)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\ UGhost.safe /\
       pinv (to_uint _a) (to_uint _k) (fun j => Array256.map red_coef (vec_at _m (to_uint _a) j))
            _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_reduce_h (u_leas v_a v_i 10) Glob.mem).
  auto => /> &hr hk ha hi0 hi1 hs hinv hlt.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [ea oa] := leas_poly _a v_i{hr} _ ha _ hk; 1: smt().
  rewrite ea rs oa /=.
  split; [by smt() | move=> _ mem safe hC hf hs'; split; 1: by smt()].
  apply (pinvS _ _ _ _ _ _ _ hinv) => //=.
  by rewrite hC (pinv_rd _ (to_uint _a) _ _ _ _ _ hinv) //; left.
auto => /> &hr hk ha hs; split; first by split; [smt(W64.to_uint_cmp) | apply pinv0].
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rlt _] := cntk i _k _ hk; 1: smt().
by have [h1 h2] := pinv_end _ _ _ _ _ _ hinv _; smt().
qed.

hoare vcaddq_h (_a _k : W64.t) (_m : global_mem_t) :
  VG.caddq :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _a) j = Array256.map cadd_coef (vec_at _m (to_uint _a) j)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\ UGhost.safe /\
       pinv (to_uint _a) (to_uint _k) (fun j => Array256.map cadd_coef (vec_at _m (to_uint _a) j))
            _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_caddq_h (u_leas v_a v_i 10) Glob.mem).
  auto => /> &hr hk ha hi0 hi1 hs hinv hlt.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [ea oa] := leas_poly _a v_i{hr} _ ha _ hk; 1: smt().
  rewrite ea rs oa /=.
  split; [by smt() | move=> _ mem safe hC hf hs'; split; 1: by smt()].
  apply (pinvS _ _ _ _ _ _ _ hinv) => //=.
  by rewrite hC (pinv_rd _ (to_uint _a) _ _ _ _ _ hinv) //; left.
auto => /> &hr hk ha hs; split; first by split; [smt(W64.to_uint_cmp) | apply pinv0].
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rlt _] := cntk i _k _ hk; 1: smt().
by have [h1 h2] := pinv_end _ _ _ _ _ _ hinv _; smt().
qed.

hoare vshiftl_h (_a _k : W64.t) (_m : global_mem_t) :
  VG.shiftl :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _a) j = Array256.map shl13 (vec_at _m (to_uint _a) j)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\ UGhost.safe /\
       pinv (to_uint _a) (to_uint _k) (fun j => Array256.map shl13 (vec_at _m (to_uint _a) j))
            _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_shiftl_h (u_leas v_a v_i 10) Glob.mem).
  auto => /> &hr hk ha hi0 hi1 hs hinv hlt.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [ea oa] := leas_poly _a v_i{hr} _ ha _ hk; 1: smt().
  rewrite ea rs oa /=.
  split; [by smt() | move=> _ mem safe hC hf hs'; split; 1: by smt()].
  apply (pinvS _ _ _ _ _ _ _ hinv) => //=.
  by rewrite hC (pinv_rd _ (to_uint _a) _ _ _ _ _ hinv) //; left.
auto => /> &hr hk ha hs; split; first by split; [smt(W64.to_uint_cmp) | apply pinv0].
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rlt _] := cntk i _k _ hk; 1: smt().
by have [h1 h2] := pinv_end _ _ _ _ _ _ hinv _; smt().
qed.

op [opaque] Pntt (B : int) (old new : wpoly) : bool =
  lifts_wpoly new = ntt (lifts_wpoly old) /\ cbnd new (B + qB).

op [opaque] Pinv (old new : wpoly) : bool =
  lifts_wpoly new = invntt (liftm_wpoly old) /\ cbnd new invB.

hoare vntt_h (_a _k : W64.t) (_m : global_mem_t) (B : int) :
  VG.ntt :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe /\
    0 <= B /\ B + qB < 2147483648 /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _a) j) B)
    ==>
    (forall j, 0 <= j < to_uint _k =>
          lifts_wpoly (vec_at Glob.mem (to_uint _a) j) = ntt (lifts_wpoly (vec_at _m (to_uint _a) j))
       /\ cbnd (vec_at Glob.mem (to_uint _a) j) (B + qB)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\
       0 <= B /\ B + qB < 2147483648 /\
       (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _a) j) B) /\
       0 <= to_uint v_i <= to_uint _k /\ UGhost.safe /\
       vinv (Pntt B) (to_uint _a) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_ntt_h (coefs_at Glob.mem (to_uint (u_leas v_a v_i 10))) (u_leas v_a v_i 10) Glob.mem B).
  auto => /> &hr hk ha hB0 hB hP hi0 hi1 hs hinv hlt.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [ea oa] := leas_poly _a v_i{hr} _ ha _ hk; 1: smt().
  have ec := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  have hPi := hP (to_uint v_i{hr}) _; 1: smt().
  rewrite ea rs oa ec hPi /=; split; [by smt() | move=> _ mem safe h1 h2 hf hs'; split; 1: by smt()].
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; rewrite /Pntt.
auto => /> &hr hk ha hB0 hB hP hs; split; first by split; [smt(W64.to_uint_cmp) | apply vinv0].
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rlt _] := cntk i _k _ hk; 1: smt().
have e: to_uint i = to_uint _k by smt().
move: hinv; rewrite e => hinv; have [h1 h2] := vinv_end _ _ _ _ _ hinv.
by split => // j hj0 hj1; have := h1 j _; rewrite /Pntt.
qed.

hoare vinvntt_h (_a _k : W64.t) (_m : global_mem_t) :
  VG.invntt :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _a) j) vB)
    ==>
    (forall j, 0 <= j < to_uint _k =>
          lifts_wpoly (vec_at Glob.mem (to_uint _a) j)
          = invntt (liftm_wpoly (vec_at _m (to_uint _a) j))
       /\ cbnd (vec_at Glob.mem (to_uint _a) j) invB) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\
       (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _a) j) vB) /\
       0 <= to_uint v_i <= to_uint _k /\ UGhost.safe /\
       vinv Pinv (to_uint _a) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_invntt_h (coefs_at Glob.mem (to_uint (u_leas v_a v_i 10))) (u_leas v_a v_i 10) Glob.mem).
  auto => /> &hr hk ha hP hi0 hi1 hs hinv hlt.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [ea oa] := leas_poly _a v_i{hr} _ ha _ hk; 1: smt().
  have ec := vinv_cur _ _ _ _ _ _ hinv _; 1: smt().
  have hPi := hP (to_uint v_i{hr}) _; 1: smt().
  rewrite ea rs oa ec hPi /=; split; [by smt() | move=> _ mem safe h1 h2 hf hs'; split; 1: by smt()].
  by apply (vinvS _ _ _ _ _ _ _ hinv) => //; rewrite /Pinv.
auto => /> &hr hk ha hP hs; split; first by split; [smt(W64.to_uint_cmp) | apply vinv0].
move=> mem safe i hn hi0 hi1 hs' hinv.
have [rlt _] := cntk i _k _ hk; 1: smt().
have e: to_uint i = to_uint _k by smt().
move: hinv; rewrite e => hinv; have [h1 h2] := vinv_end _ _ _ _ _ hinv.
by split => // j hj0 hj1; have := h1 j _; rewrite /Pinv.
qed.

(* ------------------------------------------------------------------------- *)
(* Termination, for every input                                               *)

lemma vadd_ll : islossless VG.add.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_add_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma vsub_ll : islossless VG.sub.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_sub_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma vreduce_ll : islossless VG.reduce.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_reduce_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma vcaddq_ll : islossless VG.caddq.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_caddq_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma vshiftl_ll : islossless VG.shiftl.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_shiftl_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma vntt_ll : islossless VG.ntt.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_ntt_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma vinvntt_ll : islossless VG.invntt.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_invntt_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma vacc_ll : islossless VG.acc.
proof.
proc; wp; while true (to_sint v_k - to_sint v_i).
+ move=> z; wp; call poly_add_ll; call poly_pointwise_ll.
  by auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
by wp; call poly_pointwise_ll; auto; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* polyvecl_pointwise_acc_montgomery                                          *)

(* sum_{i < k} f i, as ntt_dotp in Spec/VecMat.ec                            *)
op dotk (k : int) (f : int -> poly) : poly =
  foldr (fun (i : int) (a : poly) => f i &+ a) poly_zero (iota_ 0 k).

lemma addCA (a b c : poly) : a &+ (b &+ c) = b &+ (a &+ c).
proof.
apply/Array256.ext_eq => j hj.
by rewrite !poly_addE // ZModpRing.addrCA.
qed.

lemma foldr_addl (f : int -> poly) (x z : poly) (s : int list) :
  foldr (fun i a => f i &+ a) (x &+ z) s = x &+ foldr (fun i a => f i &+ a) z s.
proof.
elim: s => [|i s ih]; first by done.
by rewrite /= ih; apply addCA.
qed.

lemma dotkS (f : int -> poly) (k : int) : 0 <= k => dotk (k + 1) f = dotk k f &+ f k.
proof.
move=> ge0k; rewrite /dotk iotaSr // -cats1 foldr_cat /=.
by rewrite foldr_addl; apply Rq_addC.
qed.

lemma dotk1 (f : int -> poly) : dotk 1 f = f 0.
proof. by rewrite (dotkS f 0) // /dotk iota0 //=; apply Rq_add0r. qed.

op pwk (m : global_mem_t) (u v i : int) : poly =
  basemul (lifts_wpoly (vec_at m u i)) (lifts_wpoly (vec_at m v i)).

lemma liftm_add (A B : wpoly) (a b : int) :
  cbnd A a => cbnd B b => a + b < 2147483648 =>
  liftm_wpoly (Array256.map2 W32.(+) A B) = liftm_wpoly A &+ liftm_wpoly B.
proof. by move=> hA hB hab; have [h _] := add_lift A B a b hA hB hab; rewrite /liftm_wpoly h scaleD. qed.

op [opaque] accinv (c u v k F : int) (m0 m : global_mem_t) (n : int) =
     fr2 m0 m c 1024 F 1072
  /\ liftm_wpoly (coefs_at m c) = dotk n (pwk m0 u v)
  /\ cbnd (coefs_at m c) (n * (q - 1)).

lemma acc_coefs c F m0 m x :
  fr2 m0 m c 1024 F 1072 => disjN c 1024 x 1024 => disjN F 1072 x 1024 =>
  coefs_at m x = coefs_at m0 x.
proof.
move=> hf h1 h2; apply Array256.tP => i hi; rewrite /coefs_at !Array256.initiE //=.
apply W4u8.wordP => j hj.
by rewrite !loadW32_bits8 // /loadW8 hf //; smt().
qed.

op bndk (m : global_mem_t) (u k b : int) = forall j, 0 <= j < k => cbnd (vec_at m u j) b.

lemma leas0 (v : W64.t) : u_leas v W64.zero 10 = v.
proof.
by rewrite /u_leas; have ->: W64.zero `<<<` 10 = W64.zero by apply W64.to_uint_eq; rewrite W64.to_uint_shl.
qed.

hoare vacc_h (_c _u _v _k _sp : W64.t) (_m : global_mem_t) (a b : int) :
  VG.acc :
    v_c = _c /\ v_u = _u /\ v_v = _v /\ v_k = _k /\ 1 <= to_uint _k <= 256 /\ UStack.v_sp = _sp /\
    okp _c /\ okv _u (to_uint _k) /\ okv _v (to_uint _k) /\ 1072 <= to_uint _sp /\
    disjN (to_uint _c) 1024 (to_uint _u) (1024 * to_uint _k) /\
    disjN (to_uint _c) 1024 (to_uint _v) (1024 * to_uint _k) /\
    disjN (to_uint _sp - 1072) 1072 (to_uint _c) 1024 /\
    disjN (to_uint _sp - 1072) 1072 (to_uint _u) (1024 * to_uint _k) /\
    disjN (to_uint _sp - 1072) 1072 (to_uint _v) (1024 * to_uint _k) /\
    Glob.mem = _m /\ UGhost.safe /\
    0 <= a /\ 0 <= b /\ a * b < 2147483648 * q /\
    bndk _m (to_uint _u) (to_uint _k) a /\ bndk _m (to_uint _v) (to_uint _k) b
    ==>
    liftm_wpoly (coefs_at Glob.mem (to_uint _c))
      = dotk (to_uint _k) (pwk _m (to_uint _u) (to_uint _v)) /\
    cbnd (coefs_at Glob.mem (to_uint _c)) (to_uint _k * (q - 1)) /\
    fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 1072) 1072 /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc; wp.
while (v_c = _c /\ v_u = _u /\ v_v = _v /\ v_k = _k /\ 1 <= to_uint _k <= 256 /\
       v_fp = u_sub _sp (W64.of_int 1072) /\
       okp _c /\ okv _u (to_uint _k) /\ okv _v (to_uint _k) /\ 1072 <= to_uint _sp /\
       disjN (to_uint _c) 1024 (to_uint _u) (1024 * to_uint _k) /\
       disjN (to_uint _c) 1024 (to_uint _v) (1024 * to_uint _k) /\
       disjN (to_uint _sp - 1072) 1072 (to_uint _c) 1024 /\
       disjN (to_uint _sp - 1072) 1072 (to_uint _u) (1024 * to_uint _k) /\
       disjN (to_uint _sp - 1072) 1072 (to_uint _v) (1024 * to_uint _k) /\ UGhost.safe /\
       0 <= a /\ 0 <= b /\ a * b < 2147483648 * q /\
       bndk _m (to_uint _u) (to_uint _k) a /\ bndk _m (to_uint _v) (to_uint _k) b /\
       1 <= to_uint v_i <= to_uint _k /\
       accinv (to_uint _c) (to_uint _u) (to_uint _v) (to_uint _k) (to_uint _sp - 1072)
              _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_add_h v_c v_c (u_frame v_fp 24) Glob.mem).
  ecall (poly_pointwise_h (u_frame v_fp 24) (u_leas v_u v_i 10) (u_leas v_v v_i 10) Glob.mem).
  auto => /> &hr hk1 hk hc hu hv hsp d1 d2 d3 d4 d5 hs ha hb hab hA hB hi1 hi2 hinv hlt.
  have /= h0 := W64.to_uint_cmp _sp.
  have [rlt rs] := cntk v_i{hr} _k _ hk; 1: smt().
  move: hlt; rewrite rlt => hi.
  have [eu ou] := leas_poly _u v_i{hr} _ hu _ hk; 1: smt().
  have [ev ov] := leas_poly _v v_i{hr} _ hv _ hk; 1: smt().
  have et := frame_o _sp 1072 24 hsp _ => //.
  have ot: okp (u_frame (u_sub _sp (W64.of_int 1072)) 24) by rewrite /okp et; smt().
  move: hinv; rewrite /accinv => [#] hfr hsum hbn.
  have eU: coefs_at Glob.mem{hr} (to_uint _u + 1024 * to_uint v_i{hr}) = vec_at _m (to_uint _u) (to_uint v_i{hr}).
  + by apply (acc_coefs _ _ _ _ _ hfr); smt().
  have eV: coefs_at Glob.mem{hr} (to_uint _v + 1024 * to_uint v_i{hr}) = vec_at _m (to_uint _v) (to_uint v_i{hr}).
  + by apply (acc_coefs _ _ _ _ _ hfr); smt().
  rewrite eu ev et rs eU eV ou ov ot /=.
  split; first by smt().
  move=> _ _ _ _ mem1 safe1 hT hf1 _.
  split; first by smt().
  move=> _ _ mem2 safe2 hC hf2 hs2.
  split; first by smt().
  have eC: coefs_at mem1 (to_uint _c) = coefs_at Glob.mem{hr} (to_uint _c).
  + by apply (coefs_frame32 _ _ _ _ hf1); smt().
  have [hp1 hp2] := pw_lift (vec_at _m (to_uint _u) (to_uint v_i{hr})) (vec_at _m (to_uint _v) (to_uint v_i{hr}))
                            a b _ _ ha hb hab; [by apply hA; smt() | by apply hB; smt() | ].
  have hlim: to_uint v_i{hr} * (q - 1) + (q - 1) < 2147483648 by smt().
  have hsum2 := liftm_add _ _ _ _ hbn hp2 hlim.
  have [_ hbn2] := add_lift _ _ _ _ hbn hp2 hlim.
  split.
  + by move=> x hx1 hx2; rewrite hf2 1:/# hf1 1:/#; apply hfr.
  rewrite hC eC hT; split.
  + by rewrite hsum2 hsum hp1 dotkS 1:/#.
  by move=> j hj; have := hbn2 j hj; smt().
wp; ecall (poly_pointwise_h v_c (u_leas v_u W64.zero 10) (u_leas v_v W64.zero 10) Glob.mem).
auto => /> &hr hk1 hk hc hu hv hsp d1 d2 d3 d4 d5 hs ha hb hab hA hB.
have /= h0 := W64.to_uint_cmp _sp.
have et := frame_o _sp 1072 24 hsp _ => //.
rewrite !leas0 et.
have hz: fr2 _m (u_zero _m (to_uint _sp - 1072 + 24) 1024) (to_uint _c) 1024 (to_uint _sp - 1072) 1072.
+ by move=> x hx1 hx2; rewrite zero_get // ifF 1:/#.
have eU: coefs_at (u_zero _m (to_uint _sp - 1072 + 24) 1024) (to_uint _u) = vec_at _m (to_uint _u) 0.
+ by rewrite /vec_at /=; apply (acc_coefs _ _ _ _ _ hz); smt().
have eV: coefs_at (u_zero _m (to_uint _sp - 1072 + 24) 1024) (to_uint _v) = vec_at _m (to_uint _v) 0.
+ by rewrite /vec_at /=; apply (acc_coefs _ _ _ _ _ hz); smt().
rewrite eU eV; split; first by smt().
move=> _ _ _ _ _ mem safe hC hf hs'; split.
+ have [hp1 hp2] := pw_lift (vec_at _m (to_uint _u) 0) (vec_at _m (to_uint _v) 0)
                            a b _ _ ha hb hab; [by apply hA; smt() | by apply hB; smt() | ].
  rewrite /accinv hC dotk1 hp1 /=; split; last by rewrite /pwk.
  by move=> x hx1 hx2; rewrite hf 1:/#; apply hz.
move=> mem' safe' i hn hs2 hi1 hi2; rewrite /accinv => [#] hfr hsum hbn.
have [rlt _] := cntk i _k _ hk; 1: smt().
have e: to_uint i = to_uint _k by smt().
rewrite -e hsum; do! split => //.
by rewrite /u_add /u_sub; ring.
qed.

(* ------------------------------------------------------------------------- *)
(* The loops, total correctness                                              *)

phoare vadd_ph (_c _a _b _k : W64.t) (_m : global_mem_t) :
  [ VG.add :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k <= 256 /\
    okv _c (to_uint _k) /\ okv _a (to_uint _k) /\ okv _b (to_uint _k) /\
    sepN (to_uint _c) (to_uint _a) (1024 * to_uint _k) /\
    sepN (to_uint _c) (to_uint _b) (1024 * to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _c) j = wadd (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
    frameN _m Glob.mem (to_uint _c) (1024 * to_uint _k) /\ UGhost.safe ] = 1%r.
proof. by conseq vadd_ll (vadd_h _c _a _b _k _m). qed.

phoare vsub_ph (_c _a _b _k : W64.t) (_m : global_mem_t) :
  [ VG.sub :
    v_c = _c /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k <= 256 /\
    okv _c (to_uint _k) /\ okv _a (to_uint _k) /\ okv _b (to_uint _k) /\
    sepN (to_uint _c) (to_uint _a) (1024 * to_uint _k) /\
    sepN (to_uint _c) (to_uint _b) (1024 * to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _c) j = wsub (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
    frameN _m Glob.mem (to_uint _c) (1024 * to_uint _k) /\ UGhost.safe ] = 1%r.
proof. by conseq vsub_ll (vsub_h _c _a _b _k _m). qed.

phoare vreduce_ph (_a _k : W64.t) (_m : global_mem_t) :
  [ VG.reduce :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _a) j = Array256.map red_coef (vec_at _m (to_uint _a) j)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe ] = 1%r.
proof. by conseq vreduce_ll (vreduce_h _a _k _m). qed.

phoare vcaddq_ph (_a _k : W64.t) (_m : global_mem_t) :
  [ VG.caddq :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _a) j = Array256.map cadd_coef (vec_at _m (to_uint _a) j)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe ] = 1%r.
proof. by conseq vcaddq_ll (vcaddq_h _a _k _m). qed.

phoare vshiftl_ph (_a _k : W64.t) (_m : global_mem_t) :
  [ VG.shiftl :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _a) j = Array256.map shl13 (vec_at _m (to_uint _a) j)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe ] = 1%r.
proof. by conseq vshiftl_ll (vshiftl_h _a _k _m). qed.

phoare vntt_ph (_a _k : W64.t) (_m : global_mem_t) (B : int) :
  [ VG.ntt :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe /\
    0 <= B /\ B + qB < 2147483648 /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _a) j) B)
    ==>
    (forall j, 0 <= j < to_uint _k =>
          lifts_wpoly (vec_at Glob.mem (to_uint _a) j) = ntt (lifts_wpoly (vec_at _m (to_uint _a) j))
       /\ cbnd (vec_at Glob.mem (to_uint _a) j) (B + qB)) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe ] = 1%r.
proof. by conseq vntt_ll (vntt_h _a _k _m B). qed.

phoare vinvntt_ph (_a _k : W64.t) (_m : global_mem_t) :
  [ VG.invntt :
    v_a = _a /\ v_k = _k /\ to_uint _k <= 256 /\ okv _a (to_uint _k) /\ Glob.mem = _m /\ UGhost.safe /\
    (forall j, 0 <= j < to_uint _k => cbnd (vec_at _m (to_uint _a) j) vB)
    ==>
    (forall j, 0 <= j < to_uint _k =>
          lifts_wpoly (vec_at Glob.mem (to_uint _a) j)
          = invntt (liftm_wpoly (vec_at _m (to_uint _a) j))
       /\ cbnd (vec_at Glob.mem (to_uint _a) j) invB) /\
    frameN _m Glob.mem (to_uint _a) (1024 * to_uint _k) /\ UGhost.safe ] = 1%r.
proof. by conseq vinvntt_ll (vinvntt_h _a _k _m). qed.

phoare vacc_ph (_c _u _v _k _sp : W64.t) (_m : global_mem_t) (a b : int) :
  [ VG.acc :
    v_c = _c /\ v_u = _u /\ v_v = _v /\ v_k = _k /\ 1 <= to_uint _k <= 256 /\ UStack.v_sp = _sp /\
    okp _c /\ okv _u (to_uint _k) /\ okv _v (to_uint _k) /\ 1072 <= to_uint _sp /\
    disjN (to_uint _c) 1024 (to_uint _u) (1024 * to_uint _k) /\
    disjN (to_uint _c) 1024 (to_uint _v) (1024 * to_uint _k) /\
    disjN (to_uint _sp - 1072) 1072 (to_uint _c) 1024 /\
    disjN (to_uint _sp - 1072) 1072 (to_uint _u) (1024 * to_uint _k) /\
    disjN (to_uint _sp - 1072) 1072 (to_uint _v) (1024 * to_uint _k) /\
    Glob.mem = _m /\ UGhost.safe /\
    0 <= a /\ 0 <= b /\ a * b < 2147483648 * q /\
    bndk _m (to_uint _u) (to_uint _k) a /\ bndk _m (to_uint _v) (to_uint _k) b
    ==>
    liftm_wpoly (coefs_at Glob.mem (to_uint _c))
      = dotk (to_uint _k) (pwk _m (to_uint _u) (to_uint _v)) /\
    cbnd (coefs_at Glob.mem (to_uint _c)) (to_uint _k * (q - 1)) /\
    fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 1072) 1072 /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq vacc_ll (vacc_h _c _u _v _k _sp _m a b). qed.

(* ------------------------------------------------------------------------- *)
(* The extracted procedures at their own lengths                              *)

phoare polyveck_add_87 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_add :
      v_c = _c /\ v_a = _a /\ v_b = _b /\ okv _c 8 /\ okv _a 8 /\ okv _b 8 /\
      sepN (to_uint _c) (to_uint _a) (1024 * 8) /\ sepN (to_uint _c) (to_uint _b) (1024 * 8) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 8 =>
         vec_at Glob.mem (to_uint _c) j = wadd (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
      frameN _m Glob.mem (to_uint _c) (1024 * 8) /\ UGhost.safe ] = 1%r.
proof.
conseq vaddk_87 (vadd_ph _c _a _b (W64.of_int 8) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_c{1}, v_a{1}, v_b{1}, W64.of_int 8) => />; smt().
qed.

phoare polyveck_sub_87 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_sub :
      v_c = _c /\ v_a = _a /\ v_b = _b /\ okv _c 8 /\ okv _a 8 /\ okv _b 8 /\
      sepN (to_uint _c) (to_uint _a) (1024 * 8) /\ sepN (to_uint _c) (to_uint _b) (1024 * 8) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 8 =>
         vec_at Glob.mem (to_uint _c) j = wsub (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
      frameN _m Glob.mem (to_uint _c) (1024 * 8) /\ UGhost.safe ] = 1%r.
proof.
conseq vsubk_87 (vsub_ph _c _a _b (W64.of_int 8) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_c{1}, v_a{1}, v_b{1}, W64.of_int 8) => />; smt().
qed.

phoare polyvecl_add_87 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_add :
      v_c = _c /\ v_a = _a /\ v_b = _b /\ okv _c 7 /\ okv _a 7 /\ okv _b 7 /\
      sepN (to_uint _c) (to_uint _a) (1024 * 7) /\ sepN (to_uint _c) (to_uint _b) (1024 * 7) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 7 =>
         vec_at Glob.mem (to_uint _c) j = wadd (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
      frameN _m Glob.mem (to_uint _c) (1024 * 7) /\ UGhost.safe ] = 1%r.
proof.
conseq vaddl_87 (vadd_ph _c _a _b (W64.of_int 7) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_c{1}, v_a{1}, v_b{1}, W64.of_int 7) => />; smt().
qed.

phoare polyveck_reduce_87 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_reduce :
      v_a = _a /\ okv _a 8 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 8 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map red_coef (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 8) /\ UGhost.safe ] = 1%r.
proof.
conseq vreducek_87 (vreduce_ph _a (W64.of_int 8) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 8) => />; smt().
qed.

phoare polyvecl_reduce_87 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_reduce :
      v_a = _a /\ okv _a 7 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 7 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map red_coef (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 7) /\ UGhost.safe ] = 1%r.
proof.
conseq vreducel_87 (vreduce_ph _a (W64.of_int 7) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 7) => />; smt().
qed.

phoare polyveck_caddq_87 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_caddq :
      v_a = _a /\ okv _a 8 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 8 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map cadd_coef (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 8) /\ UGhost.safe ] = 1%r.
proof.
conseq vcaddqk_87 (vcaddq_ph _a (W64.of_int 8) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 8) => />; smt().
qed.

phoare polyveck_shiftl_87 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_shiftl :
      v_a = _a /\ okv _a 8 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 8 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map shl13 (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 8) /\ UGhost.safe ] = 1%r.
proof.
conseq vshiftlk_87 (vshiftl_ph _a (W64.of_int 8) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 8) => />; smt().
qed.

phoare polyveck_ntt_87 (_a : W64.t) (_m : global_mem_t) (B : int) :
  [ UMldsa87.f_polyveck_ntt :
      v_a = _a /\ okv _a 8 /\
      Glob.mem = _m /\ UGhost.safe /\
      0 <= B /\ B + qB < 2147483648 /\ bndk _m (to_uint _a) 8 B
      ==>
      (forall j, 0 <= j < 8 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j) = ntt (lifts_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) (B + qB)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 8) /\ UGhost.safe ] = 1%r.
proof.
conseq vnttk_87 (vntt_ph _a (W64.of_int 8) _m B); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 8) => />; smt().
qed.

phoare polyvecl_ntt_87 (_a : W64.t) (_m : global_mem_t) (B : int) :
  [ UMldsa87.f_polyvecl_ntt :
      v_a = _a /\ okv _a 7 /\
      Glob.mem = _m /\ UGhost.safe /\
      0 <= B /\ B + qB < 2147483648 /\ bndk _m (to_uint _a) 7 B
      ==>
      (forall j, 0 <= j < 7 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j) = ntt (lifts_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) (B + qB)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 7) /\ UGhost.safe ] = 1%r.
proof.
conseq vnttl_87 (vntt_ph _a (W64.of_int 7) _m B); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 7) => />; smt().
qed.

phoare polyveck_invntt_87 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_invntt_tomont :
      v_a = _a /\ okv _a 8 /\
      Glob.mem = _m /\ UGhost.safe /\ bndk _m (to_uint _a) 8 vB
      ==>
      (forall j, 0 <= j < 8 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j)
            = invntt (liftm_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) invB) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 8) /\ UGhost.safe ] = 1%r.
proof.
conseq vinvnttk_87 (vinvntt_ph _a (W64.of_int 8) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 8) => />; smt().
qed.

phoare polyvecl_invntt_87 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_invntt_tomont :
      v_a = _a /\ okv _a 7 /\
      Glob.mem = _m /\ UGhost.safe /\ bndk _m (to_uint _a) 7 vB
      ==>
      (forall j, 0 <= j < 7 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j)
            = invntt (liftm_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) invB) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 7) /\ UGhost.safe ] = 1%r.
proof.
conseq vinvnttl_87 (vinvntt_ph _a (W64.of_int 7) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 7) => />; smt().
qed.

phoare polyvecl_acc_87 (_c _u _v _sp : W64.t) (_m : global_mem_t) (a b : int) :
  [ UMldsa87.f_polyvecl_pointwise_acc_montgomery :
      v_c = _c /\ v_u = _u /\ v_v = _v /\ UStack.v_sp = _sp /\
      okp _c /\ okv _u 7 /\ okv _v 7 /\ 1072 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _u) (1024 * 7) /\
      disjN (to_uint _c) 1024 (to_uint _v) (1024 * 7) /\
      disjN (to_uint _sp - 1072) 1072 (to_uint _c) 1024 /\
      disjN (to_uint _sp - 1072) 1072 (to_uint _u) (1024 * 7) /\
      disjN (to_uint _sp - 1072) 1072 (to_uint _v) (1024 * 7) /\
      Glob.mem = _m /\ UGhost.safe /\ 0 <= a /\ 0 <= b /\ a * b < 2147483648 * q /\
      bndk _m (to_uint _u) 7 a /\ bndk _m (to_uint _v) 7 b
      ==>
      liftm_wpoly (coefs_at Glob.mem (to_uint _c)) = dotk 7 (pwk _m (to_uint _u) (to_uint _v)) /\
      cbnd (coefs_at Glob.mem (to_uint _c)) (7 * (q - 1)) /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 1072) 1072 /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq vacc_87 (vacc_ph _c _u _v (W64.of_int 7) _sp _m a b); 2: by done.
by rewrite ?/bndk => &1 /> *;
  exists Glob.mem{1} UGhost.safe{1} UStack.v_sp{1} (v_c{1}, v_u{1}, v_v{1}, W64.of_int 7) => />; smt().
qed.

phoare polyveck_add_65 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_add :
      v_c = _c /\ v_a = _a /\ v_b = _b /\ okv _c 6 /\ okv _a 6 /\ okv _b 6 /\
      sepN (to_uint _c) (to_uint _a) (1024 * 6) /\ sepN (to_uint _c) (to_uint _b) (1024 * 6) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 6 =>
         vec_at Glob.mem (to_uint _c) j = wadd (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
      frameN _m Glob.mem (to_uint _c) (1024 * 6) /\ UGhost.safe ] = 1%r.
proof.
conseq vaddk_65 (vadd_ph _c _a _b (W64.of_int 6) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_c{1}, v_a{1}, v_b{1}, W64.of_int 6) => />; smt().
qed.

phoare polyveck_sub_65 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_sub :
      v_c = _c /\ v_a = _a /\ v_b = _b /\ okv _c 6 /\ okv _a 6 /\ okv _b 6 /\
      sepN (to_uint _c) (to_uint _a) (1024 * 6) /\ sepN (to_uint _c) (to_uint _b) (1024 * 6) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 6 =>
         vec_at Glob.mem (to_uint _c) j = wsub (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
      frameN _m Glob.mem (to_uint _c) (1024 * 6) /\ UGhost.safe ] = 1%r.
proof.
conseq vsubk_65 (vsub_ph _c _a _b (W64.of_int 6) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_c{1}, v_a{1}, v_b{1}, W64.of_int 6) => />; smt().
qed.

phoare polyvecl_add_65 (_c _a _b : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_add :
      v_c = _c /\ v_a = _a /\ v_b = _b /\ okv _c 5 /\ okv _a 5 /\ okv _b 5 /\
      sepN (to_uint _c) (to_uint _a) (1024 * 5) /\ sepN (to_uint _c) (to_uint _b) (1024 * 5) /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 5 =>
         vec_at Glob.mem (to_uint _c) j = wadd (vec_at _m (to_uint _a) j) (vec_at _m (to_uint _b) j)) /\
      frameN _m Glob.mem (to_uint _c) (1024 * 5) /\ UGhost.safe ] = 1%r.
proof.
conseq vaddl_65 (vadd_ph _c _a _b (W64.of_int 5) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_c{1}, v_a{1}, v_b{1}, W64.of_int 5) => />; smt().
qed.

phoare polyveck_reduce_65 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_reduce :
      v_a = _a /\ okv _a 6 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 6 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map red_coef (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 6) /\ UGhost.safe ] = 1%r.
proof.
conseq vreducek_65 (vreduce_ph _a (W64.of_int 6) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 6) => />; smt().
qed.

phoare polyvecl_reduce_65 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_reduce :
      v_a = _a /\ okv _a 5 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 5 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map red_coef (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 5) /\ UGhost.safe ] = 1%r.
proof.
conseq vreducel_65 (vreduce_ph _a (W64.of_int 5) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 5) => />; smt().
qed.

phoare polyveck_caddq_65 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_caddq :
      v_a = _a /\ okv _a 6 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 6 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map cadd_coef (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 6) /\ UGhost.safe ] = 1%r.
proof.
conseq vcaddqk_65 (vcaddq_ph _a (W64.of_int 6) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 6) => />; smt().
qed.

phoare polyveck_shiftl_65 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_shiftl :
      v_a = _a /\ okv _a 6 /\
      Glob.mem = _m /\ UGhost.safe
      ==>
      (forall j, 0 <= j < 6 =>
         vec_at Glob.mem (to_uint _a) j = Array256.map shl13 (vec_at _m (to_uint _a) j)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 6) /\ UGhost.safe ] = 1%r.
proof.
conseq vshiftlk_65 (vshiftl_ph _a (W64.of_int 6) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 6) => />; smt().
qed.

phoare polyveck_ntt_65 (_a : W64.t) (_m : global_mem_t) (B : int) :
  [ UMldsa65.f_mldsa65_polyveck_ntt :
      v_a = _a /\ okv _a 6 /\
      Glob.mem = _m /\ UGhost.safe /\
      0 <= B /\ B + qB < 2147483648 /\ bndk _m (to_uint _a) 6 B
      ==>
      (forall j, 0 <= j < 6 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j) = ntt (lifts_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) (B + qB)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 6) /\ UGhost.safe ] = 1%r.
proof.
conseq vnttk_65 (vntt_ph _a (W64.of_int 6) _m B); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 6) => />; smt().
qed.

phoare polyvecl_ntt_65 (_a : W64.t) (_m : global_mem_t) (B : int) :
  [ UMldsa65.f_mldsa65_polyvecl_ntt :
      v_a = _a /\ okv _a 5 /\
      Glob.mem = _m /\ UGhost.safe /\
      0 <= B /\ B + qB < 2147483648 /\ bndk _m (to_uint _a) 5 B
      ==>
      (forall j, 0 <= j < 5 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j) = ntt (lifts_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) (B + qB)) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 5) /\ UGhost.safe ] = 1%r.
proof.
conseq vnttl_65 (vntt_ph _a (W64.of_int 5) _m B); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 5) => />; smt().
qed.

phoare polyveck_invntt_65 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_invntt_tomont :
      v_a = _a /\ okv _a 6 /\
      Glob.mem = _m /\ UGhost.safe /\ bndk _m (to_uint _a) 6 vB
      ==>
      (forall j, 0 <= j < 6 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j)
            = invntt (liftm_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) invB) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 6) /\ UGhost.safe ] = 1%r.
proof.
conseq vinvnttk_65 (vinvntt_ph _a (W64.of_int 6) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 6) => />; smt().
qed.

phoare polyvecl_invntt_65 (_a : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_invntt_tomont :
      v_a = _a /\ okv _a 5 /\
      Glob.mem = _m /\ UGhost.safe /\ bndk _m (to_uint _a) 5 vB
      ==>
      (forall j, 0 <= j < 5 =>
            lifts_wpoly (vec_at Glob.mem (to_uint _a) j)
            = invntt (liftm_wpoly (vec_at _m (to_uint _a) j))
         /\ cbnd (vec_at Glob.mem (to_uint _a) j) invB) /\
      frameN _m Glob.mem (to_uint _a) (1024 * 5) /\ UGhost.safe ] = 1%r.
proof.
conseq vinvnttl_65 (vinvntt_ph _a (W64.of_int 5) _m); 2: by done.
by rewrite ?/bndk => &1 /> *; exists Glob.mem{1} UGhost.safe{1} (v_a{1}, W64.of_int 5) => />; smt().
qed.

phoare polyvecl_acc_65 (_c _u _v _sp : W64.t) (_m : global_mem_t) (a b : int) :
  [ UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery :
      v_c = _c /\ v_u = _u /\ v_v = _v /\ UStack.v_sp = _sp /\
      okp _c /\ okv _u 5 /\ okv _v 5 /\ 1072 <= to_uint _sp /\
      disjN (to_uint _c) 1024 (to_uint _u) (1024 * 5) /\
      disjN (to_uint _c) 1024 (to_uint _v) (1024 * 5) /\
      disjN (to_uint _sp - 1072) 1072 (to_uint _c) 1024 /\
      disjN (to_uint _sp - 1072) 1072 (to_uint _u) (1024 * 5) /\
      disjN (to_uint _sp - 1072) 1072 (to_uint _v) (1024 * 5) /\
      Glob.mem = _m /\ UGhost.safe /\ 0 <= a /\ 0 <= b /\ a * b < 2147483648 * q /\
      bndk _m (to_uint _u) 5 a /\ bndk _m (to_uint _v) 5 b
      ==>
      liftm_wpoly (coefs_at Glob.mem (to_uint _c)) = dotk 5 (pwk _m (to_uint _u) (to_uint _v)) /\
      cbnd (coefs_at Glob.mem (to_uint _c)) (5 * (q - 1)) /\
      fr2 _m Glob.mem (to_uint _c) 1024 (to_uint _sp - 1072) 1072 /\
      UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
conseq vacc_65 (vacc_ph _c _u _v (W64.of_int 5) _sp _m a b); 2: by done.
by rewrite ?/bndk => &1 /> *;
  exists Glob.mem{1} UGhost.safe{1} UStack.v_sp{1} (v_c{1}, v_u{1}, v_v{1}, W64.of_int 5) => />; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPolyvec_UAGL_Proof.ec ◇
║  kapsam ─ 58055 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4cd722ae50eb08965b024ed039508f566ef181ab5c9d271ff5c549375d7f77e5b7eb65c6990e23577b5eed170da148cff29a171fc5e474fb7d91abde8b06dd0d
║
║  03cfbd426396e3d6bac0b3c2e247e3e0d9060a4ed280990832df71198bba073650c939e0aff605457247871f3a7af04c29b0a5adc8e0c4d731907b1284ac5350
║  6bb7a4cdf159f0c16c52ec3d9654ce3069a87836b836d340e77670fc9872528b9c0f4527d10338ee0b41a2e6f357bd9249d79879333dae206343418ba1af912d
║  5baa7efdecb43cc7f973fb79c480ae1f4a2a09e4601c4bdb4fac678569010c81add29e0e83a42adb04e57e3e88edafde7a3608ad821100c978ab86aa79a8f7eb
║  fb75883b2baa9423632412f5c24d24b6aab9e715b26a7dd08ce62cac4d758679085ee8bd856f481f2911274c4b10d86285fdfb88b89aa411700f6dc7ec72f3a9
║  b73e516c9d8ae6694080e62f4f74799d5b05dd932a44dccb69fb2a0c1d81361043cdb3295cc2e62d9791b3629e02179737e47918e9cc36c32d764b8a5b941382
║  953885a1318e5c1b55e97a8f84e72eb2d6058dc9b078da5ec99d3d1e6b89bbfcf495c06f19124c0977a6470d88b5b10105c65bcdd42beb4f79cab1188a37e2a3
║  323ff54531b1e8c206e8930e6e7860d60e7b91f0b20e96c1108cb5901d7136ee99c45266f74a85744f800277298270a7d8fe77d62f1b5af0e08cadbb35a4bbf8
║  a4a240c045fa68fd794ce24c05a051d79e524207786053f2e1fd76ee812a88b65313383d5defee796f9a19469034f34fbd29aad90651bfc1c2e858545992d038
║  02477abef3d3a32e9a7450921a5c4c9dd6f2db6c03e24ac90b05f6431203f612a99bdda61f6e734952106e9b5df8856f9e2bfc3bf60ef637cb9304e1fe718bf4
║  5676644f8f8dededb18ed09b36a4c14bb69ab2dfb065e59607e7f4e579129e7acfa77d3ed41fc7c5e99f297ef2a79e7729849c34869bfef13f6e564b3835f098
║  c6c67e206dab3bc6b125b6111f823d765d3730f0c1559c9683737b77f61481e079531c1dd5bda0b7eac81b85deccc1b833fdfbc710245829ac7f8c9f54a3a77d
║  20b079f0ef05ed123e40a57ee95a571b8f4df1fed7bb8d387110e1f300babcd2373bbbe2147d021029b00b2f8b8eefe839b3e990c0dc83b6c94dd1c6d196b8a5
║  58aa628bfe8839cabc96c19eaf95a704175936741b5b5733b71403f3546b22be8ab628044cdea36c1a4b6e81708cac7a727907c9a4c6e7bdcb99d1201412cdfd
║  40acb36cf4f3e5517483ecd4d0579f6cc8a38b546bfb85067ad70d8e855a6e0eab89913be4e29f478522221a955194c6c8cc7b3e20da15878634756d943a5a8d
║  63cc09240c55bacac7ec895baa685474e53f38a82f4edd676e104bbf830391142e6166927de28fa54add2acb1b9de6f9ca376e2a794640a53e6546cb39545b24
║  964978244123ec54cfdfb6e61744ded45fb2f5d5e13f07b38d7e26612661ad17b2a66b34fcc1134c98b89217c23b420318494286a4959afa1813f337c706509f
║  89a7b8a8dbf974fd580c1834a63539b451401dd96c13fe37877be8cec708d323d095f7a03bb1d0208ed3402acabbe6b4d61f0b245038af7da3228eadb7ac5d0b
║  087367a7e52906bdc8df2ec675e1b56781161ce272fcffed3f85fb1014c13b844de323c3c0b23df92f3de1b9ee6f27d83ef2231c7f158117bfb4f83fad8eb8eb
║  d771e8669e882fb67d506db438a136e089959016d9726faff70e375e97351a5a4c870a8fe5e45208d9b9f3f58ec74958ec5e92e72d4d9b26a7e0b28127fc3320
║  1abb2968114a998c29d770e17757b94bbb041fef7a8b926ab73845381bdd25f5c754c12662f6c41b6d360af273dac322497788f35c9c433749dcf0e9b6181913
║  84efdb8ca334df2a34b90503ff48ef445603666dee4d4f0b5adda80b6258e12a84b50e59b420fe1715ebda75b9666e1a82135576285250ebdb57b75f601796cd
║  df11b7278a5d35e563047553f0b1f43db3497969658fd381f8fb41eee4851f8ba4fa0e7d532c5fc4af708a796225d51d84ce0dbb1f50a728dbbdb2b85abba604
║  18362c031c716ac96fae5a4fb14d29a82ed7fb4ccf4d3c6245e84032e7e92e64a742011fd7f9ffe3743da57528ddc4895bb0a1adf8763812b0c536133bd59b6c
║  b36c1bbcbbebf84b78242f54de5caa8bac5473726b187d80ebcc3d488a5224ef66b56d4d76d16e0c74725b7a86ccba1a0e2315828c213ab71255990b59511fd5
║  133e6634655ba6107d95dd6ac43a0887bba7b3ca412b0f4f6a2645d57d852c3141707de1e5b3760c26120a0622964900d1bd3db9ec7b52df78dbb8eb2031fb1d
║  091f887b05d76745a0af234803680cd630f7624e9662514d054729119cdfe2236bf6bfd076bcbcda26470093f083eb8e5eed7b0b6dc1aea1139b0150a05a59b2
║  846e49166923871cfe4b4d7a14bb5b6c3719ea54c372e05b64a8c630b691e03725ee8d1efced6bb4482e24de05d65501cc77231f5798a6c8ca555176f3fe08df
║  eff935d39978b862e5dafdd47231dbed9f2842329be6711180d4a96bd48d7f70a889070c3afbc07d8f7ba34cd88319c316fbaa993e1007015e9adaf2f93ecf62
║  2d6b16089202b23141a71387c0c7b0569e5b5cf1cb5d34cfd32125e650928e7ffffab4a2fe2599cda4a0d378c871bd1209d5a70cf7166c3beeabbad9cb0749b1
║  67b6e2790f97cf9499ba92a57a6963b9b50bbea4e7598e5dc294fe5e3f064073fb38864b02a7f489952a87395264c3ddcff28d525bdd3ce83d75da3166dc276d
║  bc8a5e4b212d9d13113af1d92e6216d303fc2dce936729968b464eca5189f8d35cfc50185e44de2818463948cf8e5a23e372505454cf7848716f3f7ca01e4f87
║  9d7ad336d553bb8ed4311eb9872778ce6e8152f1a5fcfc3a8c495244093d885a1eccabf592506341e53191c2a49d5222b3fb014a14e382836833860f0eefd137
║  b4696bffb80c8b70c04ec14529aa182c7473e0cfc4c9e38bd4c3a9bcefda2230c031e677aad2581911cc5736cb4cdfda27324062ff20a3e574e587995c8cc5ab
║  c7bf0712a3e888bf0320717de2c56b284f7ef18250dac12558a8709c28b2f498734f514b984ac9c6f034d5a68a2e6db19a400de89b87aa83a8d734207e52b822
║  887a89210bac1235c85adc977a306f4937aa17f3266500be70baebe80fc3fcac5232c7defe2f4ae13736530cbd9077f4d58e71b3d35ec352cf20c893d62c86db
║  9296e4d9436fa3f823df396f945bea22d6ce792d6a6cd178014ea03492a3dca872803b9e69eb1d8f858ac9a6cadc6408303ce2cbb0e40fa6fea7d4f4c61a7165
║  2c24a6dd228d21eb780ccc4c718a5d518718dc9490ac3f0b50f853c4d1cec699993380ea556c1ca06b7e79afbdcfcf8bb42c4a87653ba487aec43bff6aabee9a
║  d59caf827f355816a447af866047c16263d68a6e6e7457967580fd4657bbe14e3f0e9637dd8d3538757e144185f742adba172142d8f777339e65e00e8aa66211
║  d8375b8c4f00b8a871b17103d37f692ae572643bbd616c8fcfd108c0d5b953c87bf891d5dd697dc6ba4c794dd74078126332169b91dc30fa3a6caba70709f76b
║  964eda3e453b7703447946bad6819f3883042a203b9396abd0bd3261fa3f2c3267b5a8c78d4404686105c91d73fc4a4d01bb28f62fae987d6254a2c2dedaf50a
║  c5cde4924526759fcd4b01f673c4f13a4d95b33ace45a6989e031426fbf3ac14e6c622afda09ffa1fc5ec42a6968a2d6c6e80c2a6b7b6dd1b3d2e29521c28f09
║  09b9863c212980b28ef23653d3ec53da71c72ddc553f59d8b59da314ed55f7304002e6ad1edccb67993cae95d76b4760c2d111667549630e49ae9a450d44ec46
║  5dcfa2bc10bfbcaabfa092226479299033e49936d3c8ef6e4bb48647fb6fe1c36ba80b69279991f8f03af0006197a478ac9f8ba98efe1b13509950c46e27a0aa
║  cc9c5b8a45fb945fb9a64e038ecfecd5b616c170a7d1f22ff67d1991d80c84dbb0869bb1eb3d27e08dcdb36c482d9909d98d1c3658f29679abe18be21bff5363
║  d8e25de33c451923384fb4e94931418402c4e90385a71d0d4c3e07b03fcdeda50458c427431a4a9c34d17499436bcb34b9d3ae176889adb3394a5fd76ba2c71b
║  3c27f5e24d9f48ab741972d57f81e580087101e660518f6e8591f6045c818ddb0974933bd925b94d53052f240edbb63ff169705991b0c3dbcddfa83b79bba051
║  b9f438a6d070c62f08850e9253a9adfe83dcd587e0ca9a8ff78e687825fa4769610ee9fa7725e759225fc6098d165a70a763e9e873796428c98fdf8b267c794f
║  b8deb46292e7e8302a9f6f3901eda76f9c90ada61e4e79614b8cdd861fe083bfa4f4a61173bf796d50254a83cba5eed5d221ab32987a315d5f31a8a347ff0103
║  a04e945dd0f93323221062ae23290994c7fd026a4ddbe84853a17057b9a64c833015254b88ad61d73b1d2c3e7cfff3a3d7aca07dcd67203cc20fa9e61917e789
║  9f4f44e40d15e5c150c248531f556f0d47287e679d597372c53dea73bb1ed1b53780c6c4f26a77aa00ce2d2c8383b25dad33940bfc1a4c7edaa053955432ac9a
║  d630e36a1276378f8b4306969f2e85115514d25fd11405421190ed095b909b404fda67eb1a68c26ea7b462581c8880ee2104d2b93476efe2cca7b8c192735281
║  1060bb523d8c0c38657b4b82f4fb5cc3f8ddbeaf38eaca7f0cbab91b595ac4688ea493ed324fe7342efb055c6e9849f683abaf29bea11996fdbb7f7dce10b2c0
║  ef3c9a375e0dd4f0be5ae33b051831e3951206d172777f98547f90afb6afe548a7c0d3a4e629714c5564b28339cec45fe4e8f11a34a3ba4e0c8886ce3a28e5e8
║  6a8ad13e5f6988ce68d85ce969c75dc6ed6379a9aa5f92f9d667fca1bc4ebe2607364b2d98e3ddcf87b42e40cdba6d07fbf00714fc5f1690f36373499e876d8f
║  6dfc6be1e2c42955522cfc6eb3fefc472487e37a653af40e7c585f52ccb6ab4831689e53edcaf7dbaf63e3989f724ca2f8ccdb219270d8eef4a3ad6cae847843
║  e2a08a75acc592c7da610cd3ed904a718bf7001dccace6b2edb6ff9bab5c73dae28b111bce6ec06e3216c1902f03f31176c8f13a6e6c9a185604cdc198b7bbaa
║  fc50c1c8b9c4c6f45210c558ce8c2908ff470ce222853294b85dca3f7894d11124e28d6a0613a6cca93359baa80d037945bb0531fe45e137d8e37807be67655a
║  e5ae0a4f1559dec93739ae8d4a58d1b74afa7d10ca4b91be75c4cf425605d0a2dc38378f8bb6975633a6c5d404d30889026273c5b0848d237c9ef62f05123e6d
║  f6477c1f5b7290f9a0aa337f059acdbd4c98e75d9edd20720dae67fd23509f93b7b4a13a68dfa3765b6bfe018e9f3d00c8f19eadb10930ea904097d9045b837f
║  b59fb20848aad8b8040cea9f7b143cdb30dac86ae746dfe97e6251215edc4961b9d0af1bd38bd00339ca22d1905f41553613bb6192e4d9594970fa5f6b432b13
║  b50f33218bc101fd01dbd3515e85fcf1c6bcd6ad7e987d4da6ac194728ef31a8c7d8653bbebab2fc5b79e10f6efc9ae9ee0658278d2adb851b90c6cc2f6cb6f4
║  00fe0273226831d1c674082b3071eab14024a5e20155d9039022604071dd608a49afef7bbaf0d4e6addf43a6039d193072bf5596c058d66656cd1a303645f8a4
║  859e6202ecd946b6dbb9e3c54d4d54154a5fd0b06e06cd0fd208d3a840f2b90268313c2894e7bb5a32bf59ab91a01e09bdf50286eb86d0d1fb2d78e912a73089
║  6b5dc2177b1924ce92388dc56f051584800c962e797bf63dea54facab66e942d637094ed4d1052c8a6b6fdb6d110300e513d9d3a9d708280d33c7e82a129b204
║  250486802abb9f3914889fef78b1b5b9561a0e426b2b38da3fbc9600f7aa9fb615e83032ae69cf0b51996ec218439e380aa0001fe7fd3f02a6051c5c9f208dba
║  a731665f2356e1c90b3d9c13905342e4bbd433fe927b0e1bc176c046d1fc5f93f2f52d4e4d445b7cd43ecbdc9ad9b98d91e988d9f0a74fbd069c2cf35a79e476
║  1f42614d1478c689ed0e6b39fa4227e5099faabb5f9e80e3a2e1d98ef6649cce4fb89e7a04cadbac7ce1162b03f0d4143a44388017d37643b2cd10c1e3b24088
║  c3cacd7f33df0a8aed58f0c67b0153f550b0a51726ebb7fa1d1c5e1bc744f867e870dbe32651d8a5680fb8a5da66772e1e5b70b696fcf28b42670a8d4c8a2253
║  e4aafa86c4cfbfa60d56940d1ed7e8bd012c50032895ebcd01ff8ba446aca3969e9fa0a46dd59d36dbb685c4ff31e77974ce0f91431b86e29811d440c93644a1
║  119e0ca9674abdd597920d45014e56f2bccccf6178a649363f49f4212d697569e41c781b0d0e2fe87fa155b1085fae509e7c30580e69dc1a90c5feeb8269a027
║  f09bf587413318eebc12c1effb011ce045b72577cbd302700ed0cfdea35df1678a3f6371fac94e449c950499d0837fdeb8928bed766e26ebae70356b8a2c48cc
║  09192a3f7cf60b0f33999af22834475a5d75bccbd7f051c80c556397da103b626e7fa7b1c2d2334aea486f729ce6ff0000000000000000000000000000000000
║  0000000000000000000000060c16181d26292f
╚═══ 1 ═══╝
*)
