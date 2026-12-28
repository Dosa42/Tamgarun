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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  88a56d9270bdf5e615dcbae3d6c60e4e2eb3e7a7bff6e422fe10e260770f7f93b6885f17a84ba1614057dea9c2eb667d1757d85e4831f63af1ea9f198697f30b
║
║  a4ff128bfcee34e5434c095046100e7c6b85a9fd23d7ba970fdaf4c2f99ca0682953cccb8e557f8452e307749a60b86f811afa4e3c507281495576b575603ecd
║  9e9f0fd2cdfe0b0990c7e322e176c200356e780a08455c7e1ee3c46535691d4e22de86fab6f3c95e5df605c4743461cf0bed71eaf3dcb2c58487edb2d3b1209b
║  a256f231ec983a01729059b2f611f482fb8258be36ff587aa2b26a10ab9857c73936c3024f6e23ea44125ef39be165f7a4e9926af9257b7a6d470cfe973aa407
║  e18ed75579d174faea6e3bcd8f1b1c559db6bfd2fe8de7b95433e588cdccd1455f8517088961ab659954f29b8ad05e7f2cad77c0589fbe6d6548466ff841758b
║  e925c719cffead1053dc79a2d0e8e551bf6c0d3c0f340e3856001d75b84b4f14b42c61f2e098ec062d36ed31945e8e7c3b1cc9a0113c6544d3eea9a88e545b03
║  6e22bd630dae2e5834f19f29db240e9dca35542cc4d8f66ae11d5ae545e6cefc2d81254122277f56653391b2dfd8cf58dfdfcec76d426f2e7dd66f7933f5e074
║  ff1df42ea3a6ea04b252d8a0bbfd51b5c32a346e9d36786c46cb21879f720e97256387a584f12ae5712f17c141787cfd20b3f56f2d1b02f86e332a5626a4ed66
║  b29c9c3619c1ad8d9093c597efe029b80b36f6341242ebdb89f6c1f2610fc7d7cb77b846dbfa0e4c706f372348e4b0df101495560dd7fc584158829e237037ed
║  93e1f7386a7a9557e7f053cc722b2ed2a35ec77a5f07769b3cfc4309b7f9eb3f20a3b513f39cdf20d54c7e948d9d038a28ada53f09329bc10f56227855788e96
║  c3e7792158ef4bcf8bf88a67e10f5b84e3b2fb93199c5f63d1c70cac301898ee471c2dfeb74c32b9a925753192aedc846c303909deaf31457178143e8d58d0c8
║  a59e382b3939259edeb834ffc90047242d8e36013c04479929fac8256f2dfae1574302f69d039f84dadedd481ebd4df28bcd9f376dbb2f5267ccae7f085157b2
║  30a687ef5677fe7acee1c8ded6b355ff80de05e5f79d843bcfe155f2abd9b4c220bfdc960d5add8a30bc0d6fbc2357cbc64d142e144bec99d61a9775d3b74d08
║  217b2c7cf16e0c7195424bd57a1a391a088d0dd9c5dec37d1cb8503a160bff8ecb0529ccba7912acd09fc902d6090f8bc33ecd26fa7b0e394fb949ae0c5b6339
║  7ded66194370ce5839cb731e7b4e7a679796e40d19a52461dccfd97a870a25cb3f3f3eb06119368a66d1825f7a82b0f04503e95d60eef401108071fb1475ad16
║  0c06c30e59e0e56cbe6d9ab6f2bc0f865a31c8959dec694baf09cfac3f91fd85f85997abe19f89abda6a064256fa824826e4d24819beba30ad9eb5079d70c7b3
║  9fc2f925aec3c7467e1c7de9942f56c7c93847011fb793c1cfa11808e00f1b8d7d9db7b88a3820edaaeae32edff7759affaeca85fdad863e94e782143bc444d5
║  397196d05a6a68344e218c5696a46097957def4c20fd82297752d9296dd11cc4a5fb655a5239758898a9c92112174505fa0ca2d2b39e4892a0824d409df64d38
║  38b0ee1cca0ac63d9f9b13fe75dcde253aa54cb6f8acfb14767ae9c01b809cd40bb7a1ce924206304e95d782e9835c8faa2e7f9b38348ce08bb3ee52c1e75760
║  a55bc097c528d0ed9f1861a1fc606ba5c89cb9e5ef45fa3cf0281a96afed22399b2bb1919cd8bde8e4960afd5386c59add76f3d0e62e777340b0092d6e94ff37
║  4b460c1e6050754a85831d2fb7e16b9c10b001c30f3de4dfacfa8c7e27c929a0789cfa4080a8d11ad6e2fadf63af511ed861c0385b9292de1c639dbe726f32cf
║  c2fa9429a51ec95eb731021bf305a0f5670589bcf6f8389c918790c9ba28089780d43a2871ed2bd0ea67a0e7060f76b9d5a2685a1ed9ef51b578f2e178b6a195
║  789ad2d30446cac0fc81ca78f021926b8b2be0839be4281956e4b87b1e502046100e6d356f960f16bf2d528283997fd822ab380a2524cf48ea259cfaf673d2a7
║  4a33bfbb6029a514acae40ca0abb8ec7bfbd0f48d227683f087b3aa31c9a579f39a97f6e9eff904d5f19f6c9061a93196e9261bcc6292f720dff575258d69e98
║  073bd85bb2e7485386ad80a230096f5e440922a78f6cd79c993a364c65a092e6deba43d789a8831c7c62616cd1e6e66b8425d4666b1b6f623896680c2a241297
║  a5651790cc4f92864bc9934df599b7d2ba9af8bbc935003c23b940b04337f815d0c96442daf230b4f9e4ef8178c51cec7be80cff74c7e0c3fff36e05130d0d4d
║  626db08c15d010b5d375940d70f0a7ca89f8fb7182db11cbc9808371821391a8b5b18d687742079384df46319619758cc634b4b329143b256a2aaafa8aa42a9d
║  a86cd43ecd1014327582ea9374b0e4eba2c367ace6d40f72619d420cee6ecfb9e98f2d603acfd19310b676d5f4a088ffa8176ad39cd02e676cb5c4309746f75e
║  12e2dff29144070dd45633a73e8a9e436806cf2c10c6271866be28144f160da9f0751aa19a3b3928f4e908cd61158789bec1f45fc50be7450f905bf5fdafe3c0
║  64c8552fba680f832e768ee8f471a7961c87155057c67d3d65614cbafd60f3c025f7f81466201190c080c0306073c67d8bd995fadff50d855073e22bbb62b9a3
║  042dfd7ce4d316ee00ba4fd4edc4e3c5227b218c08557ccf56374df9142fb017ed375333f22b30ea32d3dc96083c7457aed95f698b1209c39cbd1238694c6126
║  a9a9ffc3f56f73b6575dd67f5a1bf1b3eadf8a6c75dd04b2a3be8d2a8c752735eeb02a19319db78c36fd4dc01da07c52ae9fae5c01141e74b59983e2ad67484d
║  0a5172fa086aebeea5225ebabbd414a80d80f3c45b90f001abd9617ec499275d5b4fe626664b7122d34272d4850d93735bed7eb1d27abed8b4a738734f9c8960
║  d0281cb3a1525cf20b200a73424b618e211410528b724c10f504e0f647a4c772f7423ddae5a6d109c8036700c5719aef5b9892a52943ac860059db83d16a2d57
║  548c4cc88152eaa12b318aa4a05657082a58beb0059acf85677d4949093613594e9b9d92a73a578158c8b08854525da0da6018c6379a62396105a08bc2e09b8c
║  a0350d47cb954ed773aff9160d8209f31614e8dd80c6c521d6ad5b69f285010bdd19adf296549626944dec8fae11d933b48c59b5c779d91c0e99826910b9075c
║  02167ffdbc8d916c6d4d62f639dfca3f585403e29c9273f865493379c5a41e7026b40a5393b1b078da761decaeeb53d749e3193605f18e9c8c6b6c32dedb4eea
║  3eb6d95ecefebeb45fe44f2f7a7fde5ed0e7772cefec14fb54c67d1bbeb5b1f6672164bf237292cc0c77f8ed53251829eb37e953bf07ecd81991e7fca4099d6d
║  28c6db856f83e70dd761a8e83d91fe9f71cd677d0474a54c65556d664b0edad4f7be9da69ecd65575b7939327045fd7267464b45ecd3d4eac3e08306771d166d
║  7f32361d2d030eaf5a1a0887e878055d6c6d5099bda2f31baf39b8c9df4d181235043600242abf3228c4623bb3c57ce8e3a1759f267b007921b6d1ccbbd206b1
║  4e213d9fb0986972201ed69ea7cf5da27684f8b7181ff2a38374bed0a773ed321a585330c58813c9ad15d4d547faca7ce851b2b35acf9270b64f183d8ad246ce
║  1c4d2cb9211c4fa5617e848204441d285c3f7cbfd4bd225a4f0e4bbfb81e02a5472464c1687749c924eb664c43bacb784350b36c7fce82a0cc8479bc80c344dc
║  96c4c821506d0b29c77f21898b1fe0a7bc9cbe6fc62d56b9ada612fd0f4972bd09bc1f32071abea5c31ac16262b53d177720654bf511c468081610efaac5f9d6
║  9ed87dc2554c2de721bafd3e9374881eb6840887a51b1fdc3cb05668b8eecb13027f65368deb14aebd470282915e75664c601d05059cb8f17ea49dc1ada9e102
║  c7bf19a11e77cf1d45427453e35cb745bf1e6f12bed5abc582abcfe34df872a8d1dfa89b0df51f5d5738e0aa00c086b54edbc415cba4e6dd71be2824faa5e232
║  b3f4d1d4fb3565e7fac454c2a122d3c46637236f4ea221ab0bc839663bc2ed9835c2d13d8d663785a54a750b6da5adf9a98ba131398175f540d17a980a7b89e2
║  562ae9be7234239091a198740560679e07c1e8f0315ec5073ea7f5797d082710f6312abe8c1882de4d8d2bca9f96b518796297c9300bebfd0f1a29a49ff97afa
║  47a3b553a2a2fbfcbdedb2670c835a5ac6b85d00a479e267080932425da8e785a6a41b2219ef3f2e9e7beb0a3061ef32e61d9fda7dd50817647e17dc366b9f09
║  921459b09ca758708e84ebe25d8861357ca902d29a87e100061bfe06478e6e821a670fb84bc37e38a1a77f259b223aeb65c00b5e7b3cac9e0d40882ccd912f78
║  3f6037dac3ed8087a9aee8e4710ff3737cefa9a9c9c03f84c743a9cd530c70801f84a0a80e4521533f867bb6a348a56cd56bf427f8fc16baff8f3e72cf0c636c
║  4e1da26b97a060f216c67c23b558a8d2a0e703f85f84c797373c48cda8fe5f3fbb81b9a525c71a31d4242d6f297aac42d8ba536f1d7cac1c8a61881e091f456d
║  11dd9821f0eac3f44d497b92c319703d38077d62f2f5489a79f5edeba5ec005a498a005e65e4de7dd1a3ada8f7c4633b79aac696faa46c476cd55fc773e98cc4
║  bffc3a7b9f547b58371753fd5a7698c72e5aa243d2a89c3b76dceeb8767da6aac74a55f67b19105d2df15738fc3f3f9e496909c836e9889e34c89c74e9b75fcd
║  d6dc73c82162d34bef2f9092f1b18e4e3b242d7563984686e14dc7e742f1a329b3b4bd47dc45ed9887f7c8d85f1489789ef64c0edcbd9dca0b2848fa49b6b410
║  1a639676896273b5961d8888e9a6cf0eab2ab452316f0454c6e639a5b2e1997676ec6b8355cc8d08df146a86322f22fa71a820890ca06008744fd78ae30113c6
║  1dafb28072067f556a568f6a89064811a21e2a4fc1752766dd68ab43201c84fb580ae0f537370e4baabfb96259f2c17de1749551d1204293d2a3a9d29dfaf929
║  67ee861b081e59c54104a99eb27febc1573f5cee76b1fe7979c3e83973c3fe96ca413f4b2a968e42feea27a82864b8ae0c0a264cab2fa76e8bb15a96300091f4
║  68520e7fb9b8881e28437da215a48936957412d4e3ec44721f3cc3d7096425b3d19581c43a512a2a358b5161eb71df18a4268424e00b5b16de64cc690b4b5698
║  0cbcd05a9740dc944b59b54da126648f54c3b785f28cc9a724423bf8c425e3210cc469a27c4270303624380981a332193a93cb99aafe1d37a9ce531f0cc45efd
║  74bb7f8227ca598636f9e71203c75c0dc0545f413969a1b772f5066705f1bff7b8fe3ea14c89abb772b4975a9a73aa275403ccd39534e1be307367160947c3c9
║  46419eadf268c1978e494c01c6ffb5fbbcdc4466084356970cb64e22a9e3aec19e25f8272fd29750bc7f743c07dc8320145a29f19c7fc965de837944cb1ba23e
║  51c309d010df50e4bdc489fdbb3f2746dbf4a85ecfa144f47bd8869e7f8579b4727be94543a62bff8dfd8bddf791ac770cb15e89269d2505ed56377e609739c6
║  639ec6b24b44cb8b844e4cdcb852f971883e362a923f60ccb2103e0f5ff479a2ec590a265cfffafb456de6aeaec95f4d8bc3e00bb71726e099a8dab76c7f11ce
║  ca9935e8863b8f236adff5a1e2a528277801a123723273fd666de428987f1288dde8c7e5efd112d5fc182a301ae5b540801314a60a5cffedff66b21f6f63cac0
║  0ae4ec71aedd69ce4163036973b4730cdedad090c6e6cc69b021e13ba977752577fbd94ab043dc0a127b3aa1920b36ad534417af6eb791282794fa2622e9e90a
║  25f23006e7befd4158a324fa6c182bc836060a0cdb7e9ec1fc9d252954adf229e9e8beda2e71a03aacbe5614a74400a56972844d337620f01f3ee8af95e717b0
║  e2f8280657b817af4aac739e48b4d4df773bb4495b2f40648899dfdb80bec3f33b3a8eb7e356abd7b278d37766520d8a184139d076640eab68c5eec35e127c68
║  9c178efc71c5cb6b961ce9da0325651607c7bcdbbac0aea69f4abd0d21fee17de121a0c096ba0db04a52e9570bf4ba7ce309320ae03e68c0188c0d32c3e521ce
║  e65898a991c51d2b7b052cd6846daee0799aba4b3b7c9abd2197b1111c6880dcc84bac85561c4a1158d7a5a6a7f25e03f4acd427cf0ed5cf539f4cfff15e5b40
║  c9da3b9870fdc78951881c723085d66a2437038c3ad19a0a6601cc375c99d3f4f4e51f903e1f6bfffa759f0e7e273718ffb6f7707dee192a586dc0eb2568069a
║  854d4ea4407390ba88de4f4105154a98c019a6da97f1572581e9c2f4f17b3f5c4e9fa54cd3d56c515f332a1d45b87e93d289e7ad709df9d2a4283935c6a516b6
║  ad94fd1a1ac88a430452ab6530c0bc4e0e71df4e05f1bdc087d76e921632d84ffd9e995a956be3cc6c7cfac2e968e70d3983b6c0b64e924ec152651b5974d741
║  0e353fa4d10e196b707aabbcbdbef1fc549db12f657593a1c0c7fd0e55576b9cd5e9f3f5f9fc3d600e155a6e81fa5c638a94a4ab000000000000000000000000
║  00000000000000000000000510131b26282e34
╚═══ 1 ═══╝
*)
