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
