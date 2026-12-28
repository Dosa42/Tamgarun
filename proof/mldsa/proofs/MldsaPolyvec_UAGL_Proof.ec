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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  731aacec5070e121b8478f7ed71143e4a921e53695874b230ccc009bfbe6ea956657ddedb929b1b33a7a54e002d58f8236f06abfdb8f76f881adfa15efc1920f
║
║  e8fbf08fedbf5c6d18abfe7bbb090ffa58404e5c1686a5016ce910dec95e021dbd045d4c7f24c9c0b330a5bc1e9c411289689c40914a47f631c8f121275b0720
║  ee3f7007b2ae6c11b6b1f3e5ba68a1933f2b1d287d3b1eed3f86d7a6130d66f65e11e62e1044872fbc2796f3d59c2048a96570c48c492edb26b2c005a36e5de2
║  633c7b68f31c6d972af5f30a053fb4781c29f2eccb6a42f186ca4738c475de0a4d4b82d89cb56503fe0134a77716f733fa2f15405fdf789dcdd7da828877ecd9
║  f0837970e7769ed4d223a783c03d992a2369a72a2db53bb4a8564cf95c983cbedac07db1eeb3efb2bd49ec235811f2f9e14c791903af0a2560cbfa8855429869
║  639abcee8f913f6899ab18914e22b7e934798ad65bfd0ff461a711b6ffe301e410688a81916df198f171c07280a93813cd3ef09b633eb41f0a27a8253390e0cf
║  d241c3c98a33f946b93e49ccd786123519583b5bb6b596c9c6d27d65f7ad164ad6b5d0ad3deb1826ce333a12433bb8639c0e92334edcfaf55cbf9e21d359f200
║  7ff37929ba7d7b5c0897e6b19530e298ff53d28a63c3ddb8b9452409d08f5a680ee09d03f2e6da54f1dc8a4eade90f0eb0c88abca37275a86d456f07f1f68b16
║  e1bd9b048dfece5fe56d70c3aa1e56614b2f6104f5f1959f0ef3611e879cb6bed1bb5d75142f37cdca74657eb6e7bddb3d3eb98b566a0d9bc84388ffbb4b6b37
║  e89ef9d0551270a4f02c75ed7639e061ee6080ed7205726525e577d5d894ee059817a3f776c7f6fa5555e51e3329de745fb0433e17fe8578dca3c053f7995155
║  7371dbac8ea084a3ad03f7c1bd97af178bba081617f360efe48d884d840f878fea81698f5a3a76bfd76001000251eb6da8046e1ca2047b04feafb7b153693ea7
║  77749a5745617f09b56b08c8cc6337c163b340a716bc5a70e81971c18f4e643e9aa03623a46ae806d147ea40168616c0907aca16d4ccd165db61fb80d8c96682
║  26e21e7f1d212bc3c0356cbf062662356accb2000833246f1c934aedfa5f6089212e78c7b391b6e655a83709d53d49eea58c6d1b9df75d1608c98871e8930908
║  113f978b73b75f10f5f361d30eb4e0067eb279ad976cc93c3613d2e5968ecb1fd2e8768799f80d2a9744bc2c55d24f19f013ae54233aff0540ae27be6ed06f32
║  a99fd2c50f5b192c50459a7a4319bb51a6c5d59588874c84e2e380524837a6b3e255f6843c92f1ea72ee74d02ec3e68a1e9861268a413017ba9c9c464ccfabbb
║  2fb0bd1f7c4ae47ad5b87c64e3f6bddd5a184a9cd10fd471a8690ff8e01ed9fb71100dd4cd05005159be5020bc627d8e14980c2395c2187729659d017e742491
║  cf25d876360e3849c616eb69b06b6252730cf3e58b5b378d458282d5bff208ecb2547b0f6fededa033eef4ab6c7e3db8576318deecec81c493f15ba1f2bb1684
║  30ec757adc19045df24fbf65ced09156c125d1a3dac2cd3c09f6f2066b094b65e20cdac2cab837dea62da57c02557f5b7a424989662e81d412ed057fd2df5342
║  5334555226c098519167302c1e4dc00950757ce396b5e8fabda2efe2d1f3ce6e9f7a99576fe48db923c4b67aa9d1c6e9a44e590fee92618726b9f2bc228c3166
║  1ee5b30783ef043eddd0371f6f561420340e46f8a5ba76ebc077fc713654c6fc3b526e05311cd7e24f9b6114238a31632da5fa32a06212c32da827e4f38e6e16
║  67e860a81040de61b74414e3b7ae2eeae9dd289f8ada047599a2a91302d0cce5ef4ddf3a19846b1ea15c66cd3ee0492a4725b4735822e68c5288be590c77cf31
║  dfebbae5768018783786486b65905fb84173b1357897091b88baf5c4f2488cc9ebbb29f7b8616097fe66a05eee4afb6e99029c328266eae9d9243df7a5aafbd6
║  6b1d14283e7c1829e01272e295129ccfcb147e4f652b09e84b8935e661d14d48d0e7a26164b8027bab81e39c0acb05a53ec29e4e92f7bfe0ddb46b2fa8ad8d68
║  e1a6bd61b4b14af85bb94e9a22711029ae15499c84c906b122925a33c838595f76f4b6331158c719d7c3ca7c4bb7f8330e1deabae3152ce6efc43b8d9d626804
║  612fe3b520b097ecb3d4dd06a718214966714db0f09687c560b7a353944f7e2fe5aa15c16c131fb4a7979839021674a5dcbca1d4491d5531e372c70b1d6f6c6d
║  8d0365c12027b4edf2b02ccff128258a60106b6219a8df5fec8c88188deb5b356860fe08db425398937a5548091c73d5ac31a71b28f0c75760bb2e8693080cde
║  6bc9b2fd5103f7622c4ed1bc606f83d311661fb02489057785666767e5c7b1d5ae175f917547349131e357e63f736f3d51fa089353614320cb992aa48eefbf67
║  2b143aa71b16007f496cc7c217dce739bf87313653aff8d7b5ef5b9aadeba739340a13560879b646505beb0f62a8a6dde08c7a64098ae92dda1be752900a7ecf
║  f79851fcbfe5c3c1b68266665f77367563867504265aa78e39b3f2e5520636a99c911d53289203b5b3e233f62a0d07d31d5f4948ba7c0ffdaf2a26018cdd4938
║  dd586aec69b87e6d258be1fbf4af4b71d6fa76ae668f0a7b57da8bc21f1fce81a43ff69a47960910079626a69c24b2bc493be0582af2f704d0faa5ff1f7086bf
║  6f1b5a35f38c408b78f9ddd5fbb0e51976056b5dcbd69215b07fd7045e957759f3f63a003d39848e20b6ccd1b115329f02d7e7c51135287b31e5e6328f30779a
║  60886fe2b9716ba29e342a65b64f1568e40acdef69ac38fa81384f3dd3ddea6b92e632e801b84fc50a306caab3ab4483773bee3b0a1c0e9f1d3c0f1ed72c9cbe
║  cebfa1f6cff489102a1c9f61238649f09304854462da1e709cdc1aef3c77b16356c49de7cae0d16ce953e57bdab8ef9d7b1a8ec1b1be3d9cf0d993b74ca8030d
║  a5e15d6962223c64bd9c2e96cc8cfe6216f246db5a16b4a2fa60b8e19e6d9221d7ad4adcfcc2bc5cb4f528a59359c39682f62ccd8f5ea6fd50128a64a3a4f72d
║  846b716a5d9f23c28582c76e0d0cb55355f2bc3ec9f45a441355d159ca31d1375c77d6828584f006dcae5b975ea229ef2d3883bfa6ecd3048a4e635b606f3621
║  d0957a2c410c0865b4459e70583b76286107b86050672c014f2b577327237761ebe8299c9d46e4bf53b19cd7774e81c0b3db4e9196354feb63f38e6a6391d487
║  c5b14627ccb7c9f6a82c7df3d1b4166db8d697bce37d3a83e90ce39c537f649635da79a66336ce6a46635336de3a640228f767af4c85e6c3d068976bc973267b
║  456173c5605dbc18de33d1d7e18a6e4a07045d743cec977ae2482fb70f2194878eed8d22ba377f99425ef815d261d8626c937b6cbdf94da1a92615524eea922e
║  c58b838089610324e03624a05ad09836502564844360b99b402a7847cd0c086521eeacc18c7b164bc04ec9447920d99a99af41b1709eaed6ab87d572109b7ad7
║  50d03287b502677089cdf17d783db1ee461cf6f17acc267f4ee9b1b431e548ee4336592e01cf73ea581fbc4c191b5265dbe8d4972eae40b506f7bbe42b181d3b
║  e63a6026d9b1267a5f2d2cb8b141deb65cc90c9574c5f23bf66578da364d17c7153134270fb7e58f5c8d021e5de368ae8f7807a2b3206afddb8f4c7809178b7e
║  27354e8db7899f8de310aa28ccb4146f2177b9f33b8a431bc340088c2bd98a0e8cecbf4dc229af955e027bef0ce7176cd449de774b03d60c2942bca09b54196c
║  bafc7937bc678ef7850dfc787bbbc334ba12eff47e309ac652d61f1ec93afbade6cdbef64f2e7f05f02b29dcfe7de8d9a521c7039ad5fec2727065c433c6692c
║  d1f7e0d6d8dbd8ebf105ad5b0ea4b11737e0691ec248d5a17a75562ef6f8626f596b8c16855aeb640fbd07bc4ed0c2f8e1b38587731bc7aeb72b87ab6087183a
║  91be92f955e137936b5fe354b195448320ecd270dd14a7c6bf9f470978bf3fb0074c926e3bc7298e69be21b9329b384e06adda6dd2d1373ffeb9d87587620eb9
║  04d771f31bd9a11e57eb9dabdc9f6d97312c4b225dc3d2f4f3901adda391179465f785efb6b0115e2b9597f6f27eed40a7579fd02eb051e15b82c0f18f0a9885
║  2e7a45f35ab2fa3d4a4b624dc9e55fd37f9d5be66cb2942a7c1b81059d4819b1f0280be52d4748c0f1eaa6ea4cfaa25410db8fa0c12b56b76473f2fd7c51b1f2
║  f0d15fe45b542ca7a6e73f88d113099e7c8e61ff245187feef49b9e67bde61ea09f36c46f8ffcd3d299a614a5453f086b78e4ca6084ba866913dfe1728da0e5f
║  f44f8e0ddfc3ac876bbddda836709163b0473a28391185991c3b970b1b474e10a337b5834c1d6303897d2e48059c86074391dc3b58e8142fce5c8ab883e1cd1e
║  de63a61d95286d128b8bad04ce156bd367386e6c167da4fdf2afedbc7ea0a8a80e4bc17abb860ab906ea49f6e7f9eb64d2bec9de17a9acdbc91aa74163f4784f
║  853be95d252e28c50c3dcce636791df6d25e8c8759b87b6955286c8283f7e9f0937857b6d6a4f853b6abcbaee34e18b66d71e14bb63fc9288c63ee09175577ac
║  68a48f5204b45dbd955e2cae76e7344bb94fe6787f3dd9b3b9a0e4f185fe1545c68021130ca31ed3de663da9085ca4264329f2b984ec43c755f354e09eb67c50
║  84acf4539d20e84873d5e6c21425843e7e4fabf365108debb1f1919c9d5bd635ea1e992971881f8a8ad248cee4ce3f796030c9c9b578ebcad2c95474760c3b43
║  717f0dfdffce6e09e51717fd44d7a0bc8aff1bf201f2d2bb6b0e90f1c704108f6eef796626db4a9b7850805d9d4ed52140784b3dd6df338a651f23988deca37e
║  31c08da3d88ac0cfd2fd35dbb69cec8d5a7613a009b3d76238fe63e8b06a5a7edad5703b9affd3d33e009ac8a1c184297312aaa7e7da0d8a38faf6118656c621
║  689f985f30306d0cd9982fb82341c2390aeb378672967cd1813f825666cedc5090c38f25a31094431b7d91b1c2200dd9557e677c29e28f71ecc596509d81af51
║  98f7f8798cdfe206bc3a83ee98c778827d264efce422476a6cde0f5102c0b46e490afe30e381f4ceb78e699af38472d2671d191bf3483c681906e9945843be05
║  4c2b3c75195b1edbe1cdad56e54f19a15ff7e20a85a68c9162760db8ebbc40ab7e5df09f6c76ea805e70c4e11efca07b65286cd27878ae6f6881e1c8deb9f5ab
║  d304d140d31bb9ec86da311e4fea6713ab7c515115e40b7ed0f0b77a7ea20b97de72395a3723c361060d015aca00f0dc7941adc07ec236b7e27d360692b6fcc6
║  d167825bcc28eacfb484c666fbfade7a8fcca5d6ad1ef6176afca980971da4cf25c24c016977f5e1a98b945e36a211a6300db7d4bf6a6c8f94184a304de0442d
║  e8b68f3fbfa5b57149547f543067b4a34d1fd86a299073a1a87d332cb85fba36f7031742fb46e19d6b0a23e6cb63fe34d0f5b2f3d1b27d154357df773463dc54
║  51dabc04cddf5f21574c03529b1c16ef66a628083140305d52d3b84dd989aa9dd7e8f9a02a878ed8ff2a1235de3484dbebad5ac667c5ee6889f5a99fca5e0154
║  92ce850d8d001d6ce9c7ba22cede96c8f1ca5e17755ea6d927693c3c94ef52339aabbe7a85b637952c1c9fd4fd849fb0de1f9c9136b043ac96ed5c1b6c419e17
║  5c2c1444653c1f809a28de22a8e40bcc545ac68d2ffcc4ce2a0ef6f8c2b615e67bd9aa1408d842c156678a023aa8fa2a0abc0d9ee9e6b488af483db302a6b606
║  f94eaa77846db03fc5d270198b55f7dd933ba162007e451ef2633c4595ef9aebf34b8548e12bf02b523c9488643c52dcb2dfbbfccf63c318526855628e653ce0
║  687bf7837d8610368be5114b446faac1bcf50000be018b818ef45dc0f2a2b4675fe3449e71c3390dd989a3d649a9693c4f6ba8eeb33c6d673152c7cf9ed0ce6d
║  b1dfa4353949fceb04d7cc106ad0b1f2a14f471bdc77c123fc26e8895287fb24f7bfe0bf78f1309d70187e2dee27aad5e46d1f8264019607d42938cfadb9fe1f
║  19cb06109694b8b632f03908e5fc9c33e2cd3fe19d052b16a8c22ffcffd4ec0041c75f0b8f8459c6ddd22f5f78a8bb779391686d75f582f2795f6d1e076d48ae
║  c447cc565d8ef4970a04ce43e2f385effe4fa3247ac976a4461521c0e696f39626dd226daa63579bb8ee37a2df07c3ae9f6e42cfdd3f0236c858a32262ae6199
║  38742e72f377bff31f323d7b549177d00aa37e3c80efb38fdb186c6edcdedd0c1b89d6fc0eb818c781dc1e95a1f19f32189f049a061cbc038dab4fb0333c96aa
║  204e569563fb353d46000af144f059a0a79b6891e1567642a5389341d10a58a2530aea02a1fc5b157ce6cb02e1d79b6418a540656a81b5d1952ce2d5a4fe8a58
║  7cf6577879b0217ca217f60702459a74cb38a77d1d9d28dec3125ed70a5165151fe1c255f3a6ff515272bfb64de5cabd996ae8a57a151e80ab4e5644f0782030
║  5b7e9525676ccbd4d7dbe74b6280383dd41927344f5a738daab0bfc2d8ddef2936607097c8dcf191cef65baaf9fa000000000000000000000000000000000000
║  0000000000000000000000030b0e111f272a2e
╚═══ 1 ═══╝
*)
