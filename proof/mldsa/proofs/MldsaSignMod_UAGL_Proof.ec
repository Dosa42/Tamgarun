(* The signing functions, divided into steps that share their variables.

   setA setB setC   the vectors of the key, the matrix, rho''
   i1 .. i7         one attempt: y; w; c~ and c; z; w - c s2; c t0; the hint
   enc, wipe        the encoding of the signature, the erasing          
   body             one attempt with its tests
   sign_split_*     the extracted program is the sequence of these steps      *)
require import AllCore IntDiv List.
from Jasmin require import JWord JMemory.
require import UAGL_Sem Sponge_UAGL Mldsa87Gen_UAGL Mldsa87_UAGL Mldsa65Gen_UAGL Mldsa65_UAGL.
require import Mldsa87Sign_UAGL Mldsa65Sign_UAGL MldsaRoundVec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Functions with an early return: equal inputs give equal results            *)

equiv polyvecl_chk_r_87 : UMldsa87.f_polyvecl_chknorm ~ UMldsa87.f_polyvecl_chknorm :
  ={arg, UGhost.safe, Glob.mem} ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ (b_done{1} => ={v_ret})); last by auto => /> /#.
by wp; call poly_chknorm_refl; auto => />.
qed.

equiv polyveck_chk_r_87 : UMldsa87.f_polyveck_chknorm ~ UMldsa87.f_polyveck_chknorm :
  ={arg, UGhost.safe, Glob.mem} ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ (b_done{1} => ={v_ret})); last by auto => /> /#.
by wp; call poly_chknorm_refl; auto => />.
qed.

equiv rej_uniform_r_87 : UMldsa87Gen.f_rej_uniform ~ UMldsa87Gen.f_rej_uniform :
  ={arg, UGhost.safe, Glob.mem} ==> ={res, UGhost.safe, Glob.mem}.
proof.
by proc; wp; while (={v_a, v_len, v_buf, v_buflen, v_ctr, v_pos, v_t, b_done, UGhost.safe, Glob.mem} /\
    (b_done{1} => ={v_ret}));
  auto => /> /#.
qed.

equiv poly_uniform_r_87 : UMldsa87Gen.f_poly_uniform ~ UMldsa87Gen.f_poly_uniform :
  ={arg, UGhost.safe, Glob.mem, UStack.v_sp} ==> ={res, UGhost.safe, Glob.mem, UStack.v_sp}.
proof.
proc; wp; while (={Glob.mem, UGhost.safe, UStack.v_sp, v_a, v_fp, v_buflen, v_ctr}).
+ wp; call rej_uniform_r_87; wp; call (: ={Glob.mem, UGhost.safe, UStack.v_sp}); first by sim.
  by wp; while (={Glob.mem, UGhost.safe, UStack.v_sp, v_a, v_fp, v_buflen, v_ctr} /\ ={v_i, v_off}); auto => />.
wp; call rej_uniform_r_87; wp; while (={Glob.mem, UGhost.safe, UStack.v_sp, v_a, v_fp, v_buflen, v_ctr} /\ ={v_i}).
+ by wp; call (: ={Glob.mem, UGhost.safe, UStack.v_sp}); [sim | auto => />].
by wp; call (: ={Glob.mem, UGhost.safe, UStack.v_sp}); [sim | auto => />].
qed.

equiv poly_chknorm_r_65 : UMldsa65.f_mldsa65_poly_chknorm ~ UMldsa65.f_mldsa65_poly_chknorm :
  ={arg, UGhost.safe, Glob.mem} ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; sp; if => //; first by auto.
by wp; while (={v_a, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ (b_done{1} => ={v_ret})); auto => /> /#.
qed.

equiv polyvecl_chk_r_65 : UMldsa65.f_mldsa65_polyvecl_chknorm ~ UMldsa65.f_mldsa65_polyvecl_chknorm :
  ={arg, UGhost.safe, Glob.mem} ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ (b_done{1} => ={v_ret})); last by auto => /> /#.
by wp; call poly_chknorm_r_65; auto => />.
qed.

equiv polyveck_chk_r_65 : UMldsa65.f_mldsa65_polyveck_chknorm ~ UMldsa65.f_mldsa65_polyveck_chknorm :
  ={arg, UGhost.safe, Glob.mem} ==> ={res, UGhost.safe, Glob.mem}.
proof.
proc; wp; while (={v_v, v_B, v_i, b_done, UGhost.safe, Glob.mem} /\ (b_done{1} => ={v_ret})); last by auto => /> /#.
by wp; call poly_chknorm_r_65; auto => />.
qed.

equiv rej_uniform_r_65 : UMldsa65Gen.f_mldsa65_rej_uniform ~ UMldsa65Gen.f_mldsa65_rej_uniform :
  ={arg, UGhost.safe, Glob.mem} ==> ={res, UGhost.safe, Glob.mem}.
proof.
by proc; wp; while (={v_a, v_len, v_buf, v_buflen, v_ctr, v_pos, v_t, b_done, UGhost.safe, Glob.mem} /\
    (b_done{1} => ={v_ret}));
  auto => /> /#.
qed.

equiv poly_uniform_r_65 : UMldsa65Gen.f_mldsa65_poly_uniform ~ UMldsa65Gen.f_mldsa65_poly_uniform :
  ={arg, UGhost.safe, Glob.mem, UStack.v_sp} ==> ={res, UGhost.safe, Glob.mem, UStack.v_sp}.
proof.
proc; wp; while (={Glob.mem, UGhost.safe, UStack.v_sp, v_a, v_fp, v_buflen, v_ctr}).
+ wp; call rej_uniform_r_65; wp; call (: ={Glob.mem, UGhost.safe, UStack.v_sp}); first by sim.
  by wp; while (={Glob.mem, UGhost.safe, UStack.v_sp, v_a, v_fp, v_buflen, v_ctr} /\ ={v_i, v_off}); auto => />.
wp; call rej_uniform_r_65; wp; while (={Glob.mem, UGhost.safe, UStack.v_sp, v_a, v_fp, v_buflen, v_ctr} /\ ={v_i}).
+ by wp; call (: ={Glob.mem, UGhost.safe, UStack.v_sp}); [sim | auto => />].
by wp; call (: ={Glob.mem, UGhost.safe, UStack.v_sp}); [sim | auto => />].
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

module S87 = {
  var v_i, v_j, v_r, v_kappa, v_accept, v_norm_flag, v_hint_count, v_fp, v_sig, v_sk, v_rnd : W64.t

  proc setA() : unit = {
    v_fp <- (u_sub UStack.v_sp (W64.of_int 96));
    UStack.v_sp <- v_fp;
    v_i <- (W64.of_int 0);
    v_j <- (W64.of_int 0);
    v_r <- (W64.of_int 0);
    v_kappa <- (W64.of_int 0);
    v_accept <- (W64.of_int 0);
    v_norm_flag <- (W64.of_int 0);
    v_hint_count <- (W64.of_int 0);
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 7)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 7);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 128) (u_mul v_i (W64.of_int 96))) /\
          to_uint (u_add (W64.of_int 128) (u_mul v_i (W64.of_int 96))) + 96 <= 4896);
      UMldsa87.f_polyeta_unpack((u_leas a__sign_s1 v_i 10), (u_lea8 v_sk (u_add (W64.of_int 128) (u_mul v_i (W64.of_int 96)))));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 8)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 8);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 800) (u_mul v_i (W64.of_int 96))) /\
          to_uint (u_add (W64.of_int 800) (u_mul v_i (W64.of_int 96))) + 96 <= 4896);
      UMldsa87.f_polyeta_unpack((u_leas a__sign_s2 v_i 10), (u_lea8 v_sk (u_add (W64.of_int 800) (u_mul v_i (W64.of_int 96)))));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 8)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 8);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 1568) (u_mul v_i (W64.of_int 416))) /\
          to_uint (u_add (W64.of_int 1568) (u_mul v_i (W64.of_int 416))) + 416 <= 4896);
      UMldsa87.f_polyt0_unpack((u_leas a__sign_t0 v_i 10), (u_lea8 v_sk (u_add (W64.of_int 1568) (u_mul v_i (W64.of_int 416)))));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa87.f_polyvecl_ntt(a__sign_s1);
    UMldsa87.f_polyveck_ntt(a__sign_s2);
    UMldsa87.f_polyveck_ntt(a__sign_t0);
  }

  proc setB() : unit = {
    v_r <- (W64.of_int 0);
    while (u_lt v_r (W64.of_int 8)) {
      v_i <- (W64.of_int 0);
      while (u_lt v_i (W64.of_int 7)) {
        UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (u_mul v_r (W64.of_int 7)) v_i) < 56);
        UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 32 <= 4896);
        UMldsa87Gen.f_poly_uniform((u_leas a__sign_A (u_add (u_mul v_r (W64.of_int 7)) v_i) 10), (u_lea8 v_sk (W64.of_int 0)), (u_or (u_shl v_r (W64.of_int 8)) v_i));
        v_i <- (u_add v_i (W64.of_int 1));
      }
      v_r <- (u_add v_r (W64.of_int 1));
    }
  }

  proc setC() : unit = {
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 32 <= 128);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 32) /\ to_uint (W64.of_int 32) + 32 <= 4896);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a__sign_K_rnd_mu (W64.of_int 0))) (to_uint (u_lea8 v_sk (W64.of_int 32))) 32;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 32) /\ to_uint (W64.of_int 32) + 32 <= 128);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a__sign_K_rnd_mu (W64.of_int 32))) (to_uint v_rnd) 32;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 64) /\ to_uint (W64.of_int 64) + 64 <= 128);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a__sign_K_rnd_mu (W64.of_int 64))) (to_uint (u_lea8 a__sign_mu (W64.of_int 0))) 64;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 64) <= 64);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 128) <= 128);
    USponge.f_shake256((u_lea8 a__sign_rho_pp (W64.of_int 0)), (W64.of_int 64), (u_lea8 a__sign_K_rnd_mu (W64.of_int 0)), (W64.of_int 128));
    v_kappa <- (W64.of_int 0);
    v_accept <- (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_iter) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_z_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_r0_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_ct0_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_hint_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_last_hint) (W64.of_int 0);
  }

  proc i1() : unit = {
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_iter) (u_add (loadW64 Glob.mem (to_uint a__sign_dbg_iter)) (W64.of_int 1));
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 7)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 7);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
      UMldsa87Gen.f_poly_uniform_gamma1((u_leas a__sign_y v_i 10), (u_lea8 a__sign_rho_pp (W64.of_int 0)), (u_add v_kappa v_i));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    v_kappa <- (u_add v_kappa (W64.of_int 7));
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 7)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 7);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 7);
      UMldsa87.f_poly_copy((u_leas a__sign_y_backup v_i 10), (u_leas a__sign_y v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa87.f_polyvecl_ntt(a__sign_y);
  }

  proc i2() : unit = {
    v_r <- (W64.of_int 0);
    while (u_lt v_r (W64.of_int 8)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_r < 8);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_mul v_r (W64.of_int 7)) /\
          to_uint (u_mul v_r (W64.of_int 7)) + 7 <= 56);
      UMldsa87.f_polyvecl_pointwise_acc_montgomery((u_leas a__sign_w v_r 10), (u_leas a__sign_A (u_mul v_r (W64.of_int 7)) 10), a__sign_y);
      UMldsa87.f_polyveck_reduce(a__sign_w);
      v_r <- (u_add v_r (W64.of_int 1));
    }
    UMldsa87.f_polyveck_invntt_tomont(a__sign_w);
    UMldsa87.f_polyveck_caddq(a__sign_w);
  }

  proc i3() : unit = {
    UMldsa87.f_polyveck_decompose(a__sign_w1, a__sign_w0, a__sign_w);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 1024 <= 1024);
    UMldsa87.f_polyveck_pack_w1((u_lea8 a__sign_w1_packed (W64.of_int 0)), a__sign_w1);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 1088);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a__sign_mu_w1 (W64.of_int 0))) (to_uint (u_lea8 a__sign_mu (W64.of_int 0))) 64;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 64) /\ to_uint (W64.of_int 64) + 1024 <= 1088);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 1024 <= 1024);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a__sign_mu_w1 (W64.of_int 64))) (to_uint (u_lea8 a__sign_w1_packed (W64.of_int 0))) 1024;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 64) <= 4627);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 1088) <= 1088);
    USponge.f_shake256((u_lea8 v_sig (W64.of_int 0)), (W64.of_int 64), (u_lea8 a__sign_mu_w1 (W64.of_int 0)), (W64.of_int 1088));
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 4627);
    UMldsa87Gen.f_poly_challenge(a__sign_c_poly, (u_lea8 v_sig (W64.of_int 0)));
    UMldsa87.f_poly_ntt(a__sign_c_poly);
  }

  proc i4() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 7)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 7);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 7);
      UMldsa87.f_poly_pointwise_montgomery((u_leas a__sign_z v_i 10), a__sign_c_poly, (u_leas a__sign_s1 v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa87.f_polyvecl_invntt_tomont(a__sign_z);
    UMldsa87.f_polyvecl_add(a__sign_z, a__sign_z, a__sign_y_backup);
    UMldsa87.f_polyvecl_reduce(a__sign_z);
    v_norm_flag <@ UMldsa87.f_polyvecl_chknorm(a__sign_z, (W64.of_int 524168));
    if (u_nez (u_ldrsw v_norm_flag)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_z_fail) (u_add (loadW64 Glob.mem (to_uint a__sign_dbg_norm_z_fail)) (W64.of_int 1));
    }
  }

  proc i5() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 8)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 8);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 8);
      UMldsa87.f_poly_pointwise_montgomery((u_leas a__sign_cs2 v_i 10), a__sign_c_poly, (u_leas a__sign_s2 v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa87.f_polyveck_invntt_tomont(a__sign_cs2);
    UMldsa87.f_polyveck_sub(a__sign_w_minus_cs2, a__sign_w, a__sign_cs2);
    UMldsa87.f_polyveck_reduce(a__sign_w_minus_cs2);
    UMldsa87.f_polyveck_caddq(a__sign_w_minus_cs2);
    UMldsa87.f_polyveck_decompose(a__sign_w1, a__sign_w0, a__sign_w_minus_cs2);
    v_norm_flag <@ UMldsa87.f_polyveck_chknorm(a__sign_w0, (W64.of_int 261768));
    if (u_nez (u_ldrsw v_norm_flag)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_r0_fail) (u_add (loadW64 Glob.mem (to_uint a__sign_dbg_norm_r0_fail)) (W64.of_int 1));
    }
  }

  proc i6() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 8)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 8);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 8);
      UMldsa87.f_poly_pointwise_montgomery((u_leas a__sign_ct0 v_i 10), a__sign_c_poly, (u_leas a__sign_t0 v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa87.f_polyveck_invntt_tomont(a__sign_ct0);
    UMldsa87.f_polyveck_reduce(a__sign_ct0);
    v_norm_flag <@ UMldsa87.f_polyveck_chknorm(a__sign_ct0, (W64.of_int 261888));
    if (u_nez (u_ldrsw v_norm_flag)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_ct0_fail) (u_add (loadW64 Glob.mem (to_uint a__sign_dbg_norm_ct0_fail)) (W64.of_int 1));
    }
  }

  proc i7() : unit = {
    UMldsa87.f_polyveck_sub(a__sign_w, a__sign_w, a__sign_w);
    UMldsa87.f_polyveck_sub(a__sign_w, a__sign_w, a__sign_ct0);
    UMldsa87.f_polyveck_add(a__sign_w_minus_cs2, a__sign_w_minus_cs2, a__sign_ct0);
    v_hint_count <@ UMldsa87.f_polyveck_make_hint(a__sign_h, a__sign_w, a__sign_w_minus_cs2);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_last_hint) (u_ldrsw v_hint_count);
    if (u_le (u_ldrsw v_hint_count) (W64.of_int 75)) {
      v_accept <- (W64.of_int 1);
    }
    if (u_gt (u_ldrsw v_hint_count) (W64.of_int 75)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_hint_fail) (u_add (loadW64 Glob.mem (to_uint a__sign_dbg_hint_fail)) (W64.of_int 1));
    }
  }

  proc enc() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 7)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 64) (u_mul v_i (W64.of_int 640))) /\
          to_uint (u_add (W64.of_int 64) (u_mul v_i (W64.of_int 640))) + 640 <= 4627);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 7);
      UMldsa87.f_polyz_pack((u_lea8 v_sig (u_add (W64.of_int 64) (u_mul v_i (W64.of_int 640)))), (u_leas a__sign_z v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 4544) /\ to_uint (W64.of_int 4544) + 83 <= 4627);
    UMldsa87.f_pack_h((u_lea8 v_sig (W64.of_int 4544)), a__sign_h);
  }

  proc wipe() : unit = {
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_s1) (u_trunc8 (W64.of_int 0)) 7168;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_s2) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_t0) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_y) (u_trunc8 (W64.of_int 0)) 7168;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_y_backup) (u_trunc8 (W64.of_int 0)) 7168;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_z) (u_trunc8 (W64.of_int 0)) 7168;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_w) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_w0) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_w1) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_cs2) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_ct0) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_w_minus_cs2) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_h) (u_trunc8 (W64.of_int 0)) 8192;
    Glob.mem <- u_memset Glob.mem (to_uint a__sign_c_poly) (u_trunc8 (W64.of_int 0)) 1024;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
    Glob.mem <- u_memset Glob.mem (to_uint (u_lea8 a__sign_mu (W64.of_int 0))) (u_trunc8 (W64.of_int 0)) 64;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
    Glob.mem <- u_memset Glob.mem (to_uint (u_lea8 a__sign_rho_pp (W64.of_int 0))) (u_trunc8 (W64.of_int 0)) 64;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 128 <= 128);
    Glob.mem <- u_memset Glob.mem (to_uint (u_lea8 a__sign_K_rnd_mu (W64.of_int 0))) (u_trunc8 (W64.of_int 0)) 128;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 1088 <= 1088);
    Glob.mem <- u_memset Glob.mem (to_uint (u_lea8 a__sign_mu_w1 (W64.of_int 0))) (u_trunc8 (W64.of_int 0)) 1088;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 1024 <= 1024);
    Glob.mem <- u_memset Glob.mem (to_uint (u_lea8 a__sign_w1_packed (W64.of_int 0))) (u_trunc8 (W64.of_int 0)) 1024;
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_iter) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_z_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_r0_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_norm_ct0_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_hint_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a__sign_dbg_last_hint) (W64.of_int 0);
  }

  proc body() : unit = {
    i1();
    i2();
    i3();
    i4();
    if (u_eq (u_ldrsw v_norm_flag) (W64.of_int 0)) {
      i5();
      if (u_eq (u_ldrsw v_norm_flag) (W64.of_int 0)) {
        i6();
        if (u_eq (u_ldrsw v_norm_flag) (W64.of_int 0)) {
          i7();
        }
      }
    }
  }

  proc main(p_sig : W64.t, p_sk : W64.t, p_rnd : W64.t) : W64.t = {
    v_sig <- p_sig;
    v_sk <- p_sk;
    v_rnd <- p_rnd;
    setA(); setB(); setC();
    while (! u_eq (u_ldrsw v_accept) (W64.of_int 1)) {
      body();
    }
    enc(); wipe();
    UStack.v_sp <- (u_add v_fp (W64.of_int 96));
    return (W64.of_int 0);
  }
}.

equiv sign_split_87 : UMldsa87Sign.f__mldsa87_sign_core ~ S87.main :
  ={arg, Glob.mem, UGhost.safe, UStack.v_sp} ==> ={res, Glob.mem, UGhost.safe, UStack.v_sp}.
proof.
proc; sp 0 3.
seq 18 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_sk{1} = S87.v_sk{2} /\ v_rnd{1} = S87.v_rnd{2}); first by inline{2} 1; sim.
seq 2 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_sk{1} = S87.v_sk{2} /\ v_rnd{1} = S87.v_rnd{2}).
+ inline{2} 1; sp 1 1; while (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\
    v_sig{1} = S87.v_sig{2} /\ v_sk{1} = S87.v_sk{2} /\ v_rnd{1} = S87.v_rnd{2} /\
    v_r{1} = S87.v_r{2}); last by auto => />.
  wp; while (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
      v_sk{1} = S87.v_sk{2} /\ v_rnd{1} = S87.v_rnd{2} /\ v_r{1} = S87.v_r{2} /\
      v_i{1} = S87.v_i{2}); last by auto => />.
  by wp; call poly_uniform_r_87; auto => />.
seq 19 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_sk{1} = S87.v_sk{2} /\ v_rnd{1} = S87.v_rnd{2} /\ v_kappa{1} = S87.v_kappa{2} /\
    v_accept{1} = S87.v_accept{2}); first by inline{2} 1; sim.
seq 1 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); last by inline{2} 1; inline{2} S87.wipe; sim.
while (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); last by auto => />.
inline{2} 1.
seq 7 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); first by inline{2} 1; sim.
seq 4 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); first by inline{2} 1; sim.
seq 15 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); first by inline{2} 1; sim.
seq 7 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2} /\ v_norm_flag{1} = S87.v_norm_flag{2}).
+ inline{2} 1; seq 5 5 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\
    v_sig{1} = S87.v_sig{2} /\ v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); first by sim.
  by wp; call polyvecl_chk_r_87; auto => />.
if => //.
seq 9 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2} /\ v_norm_flag{1} = S87.v_norm_flag{2}).
+ inline{2} 1; seq 7 7 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\
    v_sig{1} = S87.v_sig{2} /\ v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); first by sim.
  by wp; call polyveck_chk_r_87; auto => />.
if => //.
seq 6 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\ v_sig{1} = S87.v_sig{2} /\
    v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2} /\ v_norm_flag{1} = S87.v_norm_flag{2}).
+ inline{2} 1; seq 4 4 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\
    v_sig{1} = S87.v_sig{2} /\ v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2}); first by sim.
  by wp; call polyveck_chk_r_87; auto => />.
if => //.
inline{2} 1; seq 5 5 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S87.v_fp{2} /\
    v_sig{1} = S87.v_sig{2} /\ v_kappa{1} = S87.v_kappa{2} /\ v_accept{1} = S87.v_accept{2} /\
    v_norm_flag{1} = S87.v_norm_flag{2} /\ v_hint_count{1} = S87.v_hint_count{2}); first by sim.
by auto => />.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

module S65 = {
  var v_i, v_j, v_r, v_kappa, v_accept, v_norm_flag, v_hint_count, v_ret, v_fp, v_sig, v_mu, v_sk, v_rnd : W64.t
  var b_done : bool

  proc setA() : unit = {
    v_fp <- (u_sub UStack.v_sp (W64.of_int 112));
    UStack.v_sp <- v_fp;
    b_done <- false;
    v_i <- (W64.of_int 0);
    v_j <- (W64.of_int 0);
    v_r <- (W64.of_int 0);
    v_kappa <- (W64.of_int 0);
    v_accept <- (W64.of_int 0);
    v_norm_flag <- (W64.of_int 0);
    v_hint_count <- (W64.of_int 0);
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 5)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 5);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 128) (u_smull v_i (W64.of_int 128))) /\
          to_uint (u_add (W64.of_int 128) (u_smull v_i (W64.of_int 128))) + 128 <= 4032);
      UMldsa65.f_mldsa65_polyeta_unpack((u_leas a_mldsa65__sign_s1 v_i 10), (u_lea8 v_sk (u_add (W64.of_int 128) (u_smull v_i (W64.of_int 128)))));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 6)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 6);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 768) (u_smull v_i (W64.of_int 128))) /\
          to_uint (u_add (W64.of_int 768) (u_smull v_i (W64.of_int 128))) + 128 <= 4032);
      UMldsa65.f_mldsa65_polyeta_unpack((u_leas a_mldsa65__sign_s2 v_i 10), (u_lea8 v_sk (u_add (W64.of_int 768) (u_smull v_i (W64.of_int 128)))));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 6)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 6);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 1536) (u_mul v_i (W64.of_int 416))) /\
          to_uint (u_add (W64.of_int 1536) (u_mul v_i (W64.of_int 416))) + 416 <= 4032);
      UMldsa65.f_mldsa65_polyt0_unpack((u_leas a_mldsa65__sign_t0 v_i 10), (u_lea8 v_sk (u_add (W64.of_int 1536) (u_mul v_i (W64.of_int 416)))));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa65.f_mldsa65_polyvecl_ntt(a_mldsa65__sign_s1);
    UMldsa65.f_mldsa65_polyveck_ntt(a_mldsa65__sign_s2);
    UMldsa65.f_mldsa65_polyveck_ntt(a_mldsa65__sign_t0);
  }

  proc setB() : unit = {
    v_r <- (W64.of_int 0);
    while (u_lt v_r (W64.of_int 6)) {
      v_i <- (W64.of_int 0);
      while (u_lt v_i (W64.of_int 5)) {
        UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (u_smull v_r (W64.of_int 5)) v_i) < 30);
        UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 32 <= 4032);
        UMldsa65Gen.f_mldsa65_poly_uniform((u_leas a_mldsa65__sign_A (u_add (u_smull v_r (W64.of_int 5)) v_i) 10), (u_lea8 v_sk (W64.of_int 0)), (u_or (u_shl v_r (W64.of_int 8)) v_i));
        v_i <- (u_add v_i (W64.of_int 1));
      }
      v_r <- (u_add v_r (W64.of_int 1));
    }
  }

  proc setC() : unit = {
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a_mldsa65__sign_mu (W64.of_int 0))) (to_uint v_mu) 64;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 32 <= 128);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 32) /\ to_uint (W64.of_int 32) + 32 <= 4032);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a_mldsa65__sign_K_rnd_mu (W64.of_int 0))) (to_uint (u_lea8 v_sk (W64.of_int 32))) 32;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 32) /\ to_uint (W64.of_int 32) + 32 <= 128);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a_mldsa65__sign_K_rnd_mu (W64.of_int 32))) (to_uint v_rnd) 32;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 64) /\ to_uint (W64.of_int 64) + 64 <= 128);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a_mldsa65__sign_K_rnd_mu (W64.of_int 64))) (to_uint (u_lea8 a_mldsa65__sign_mu (W64.of_int 0))) 64;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 64) <= 64);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 128) <= 128);
    USponge.f_shake256((u_lea8 a_mldsa65__sign_rho_pp (W64.of_int 0)), (W64.of_int 64), (u_lea8 a_mldsa65__sign_K_rnd_mu (W64.of_int 0)), (W64.of_int 128));
    v_kappa <- (W64.of_int 0);
    v_accept <- (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_iter) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_z_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_r0_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_ct0_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_hint_fail) (W64.of_int 0);
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_last_hint) (W64.of_int 0);
  }

  proc i1() : unit = {
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_iter) (u_add (loadW64 Glob.mem (to_uint a_mldsa65__sign_dbg_iter)) (W64.of_int 1));
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 5)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 5);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
      UMldsa65Gen.f_mldsa65_poly_uniform_gamma1((u_leas a_mldsa65__sign_y v_i 10), (u_lea8 a_mldsa65__sign_rho_pp (W64.of_int 0)), (u_add v_kappa v_i));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    v_kappa <- (u_add v_kappa (W64.of_int 5));
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 5)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 5);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 5);
      UMldsa65.f_mldsa65_poly_copy((u_leas a_mldsa65__sign_y_backup v_i 10), (u_leas a_mldsa65__sign_y v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa65.f_mldsa65_polyvecl_ntt(a_mldsa65__sign_y);
  }

  proc i2() : unit = {
    v_r <- (W64.of_int 0);
    while (u_lt v_r (W64.of_int 6)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_r < 6);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_smull v_r (W64.of_int 5)) /\
          to_uint (u_smull v_r (W64.of_int 5)) + 5 <= 30);
      UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery((u_leas a_mldsa65__sign_w v_r 10), (u_leas a_mldsa65__sign_A (u_smull v_r (W64.of_int 5)) 10), a_mldsa65__sign_y);
      UMldsa65.f_mldsa65_polyveck_reduce(a_mldsa65__sign_w);
      v_r <- (u_add v_r (W64.of_int 1));
    }
    UMldsa65.f_mldsa65_polyveck_invntt_tomont(a_mldsa65__sign_w);
    UMldsa65.f_mldsa65_polyveck_caddq(a_mldsa65__sign_w);
  }

  proc i3() : unit = {
    UMldsa65.f_mldsa65_polyveck_decompose(a_mldsa65__sign_w1, a_mldsa65__sign_w0, a_mldsa65__sign_w);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 768 <= 768);
    UMldsa65.f_mldsa65_polyveck_pack_w1((u_lea8 a_mldsa65__sign_w1_packed (W64.of_int 0)), a_mldsa65__sign_w1);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 832);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 64 <= 64);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a_mldsa65__sign_mu_w1 (W64.of_int 0))) (to_uint (u_lea8 a_mldsa65__sign_mu (W64.of_int 0))) 64;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 64) /\ to_uint (W64.of_int 64) + 768 <= 832);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 768 <= 768);
    Glob.mem <- u_memcpy Glob.mem (to_uint (u_lea8 a_mldsa65__sign_mu_w1 (W64.of_int 64))) (to_uint (u_lea8 a_mldsa65__sign_w1_packed (W64.of_int 0))) 768;
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 48) <= 3309);
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\
        to_uint (W64.of_int 0) + 1 * to_uint (W64.of_int 832) <= 832);
    USponge.f_shake256((u_lea8 v_sig (W64.of_int 0)), (W64.of_int 48), (u_lea8 a_mldsa65__sign_mu_w1 (W64.of_int 0)), (W64.of_int 832));
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 0) /\ to_uint (W64.of_int 0) + 48 <= 3309);
    UMldsa65Gen.f_mldsa65_poly_challenge(a_mldsa65__sign_c_poly, (u_lea8 v_sig (W64.of_int 0)));
    UMldsa65.f_mldsa65_poly_ntt(a_mldsa65__sign_c_poly);
  }

  proc i4() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 5)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 5);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 5);
      UMldsa65.f_mldsa65_poly_pointwise_montgomery((u_leas a_mldsa65__sign_z v_i 10), a_mldsa65__sign_c_poly, (u_leas a_mldsa65__sign_s1 v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa65.f_mldsa65_polyvecl_invntt_tomont(a_mldsa65__sign_z);
    UMldsa65.f_mldsa65_polyvecl_add(a_mldsa65__sign_z, a_mldsa65__sign_z, a_mldsa65__sign_y_backup);
    UMldsa65.f_mldsa65_polyvecl_reduce(a_mldsa65__sign_z);
    v_norm_flag <@ UMldsa65.f_mldsa65_polyvecl_chknorm(a_mldsa65__sign_z, (W64.of_int 524092));
    if (u_nez (u_ldrsw v_norm_flag)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_z_fail) (u_add (loadW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_z_fail)) (W64.of_int 1));
    }
  }

  proc i5() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 6)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 6);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 6);
      UMldsa65.f_mldsa65_poly_pointwise_montgomery((u_leas a_mldsa65__sign_cs2 v_i 10), a_mldsa65__sign_c_poly, (u_leas a_mldsa65__sign_s2 v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa65.f_mldsa65_polyveck_invntt_tomont(a_mldsa65__sign_cs2);
    UMldsa65.f_mldsa65_polyveck_sub(a_mldsa65__sign_w_minus_cs2, a_mldsa65__sign_w, a_mldsa65__sign_cs2);
    UMldsa65.f_mldsa65_polyveck_reduce(a_mldsa65__sign_w_minus_cs2);
    UMldsa65.f_mldsa65_polyveck_caddq(a_mldsa65__sign_w_minus_cs2);
    UMldsa65.f_mldsa65_polyveck_decompose(a_mldsa65__sign_w1, a_mldsa65__sign_w0, a_mldsa65__sign_w_minus_cs2);
    v_norm_flag <@ UMldsa65.f_mldsa65_polyveck_chknorm(a_mldsa65__sign_w0, (W64.of_int 261692));
    if (u_nez (u_ldrsw v_norm_flag)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_r0_fail) (u_add (loadW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_r0_fail)) (W64.of_int 1));
    }
  }

  proc i6() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 6)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 6);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 6);
      UMldsa65.f_mldsa65_poly_pointwise_montgomery((u_leas a_mldsa65__sign_ct0 v_i 10), a_mldsa65__sign_c_poly, (u_leas a_mldsa65__sign_t0 v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UMldsa65.f_mldsa65_polyveck_invntt_tomont(a_mldsa65__sign_ct0);
    UMldsa65.f_mldsa65_polyveck_reduce(a_mldsa65__sign_ct0);
    v_norm_flag <@ UMldsa65.f_mldsa65_polyveck_chknorm(a_mldsa65__sign_ct0, (W64.of_int 261888));
    if (u_nez (u_ldrsw v_norm_flag)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_ct0_fail) (u_add (loadW64 Glob.mem (to_uint a_mldsa65__sign_dbg_norm_ct0_fail)) (W64.of_int 1));
    }
  }

  proc i7() : unit = {
    UMldsa65.f_mldsa65_polyveck_sub(a_mldsa65__sign_w, a_mldsa65__sign_w, a_mldsa65__sign_w);
    UMldsa65.f_mldsa65_polyveck_sub(a_mldsa65__sign_w, a_mldsa65__sign_w, a_mldsa65__sign_ct0);
    UMldsa65.f_mldsa65_polyveck_add(a_mldsa65__sign_w_minus_cs2, a_mldsa65__sign_w_minus_cs2, a_mldsa65__sign_ct0);
    v_hint_count <@ UMldsa65.f_mldsa65_polyveck_make_hint(a_mldsa65__sign_h, a_mldsa65__sign_w, a_mldsa65__sign_w_minus_cs2);
    Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_last_hint) (u_ldrsw v_hint_count);
    if (u_le (u_ldrsw v_hint_count) (W64.of_int 55)) {
      v_accept <- (W64.of_int 1);
    }
    if (u_gt (u_ldrsw v_hint_count) (W64.of_int 55)) {
      Glob.mem <- storeW64 Glob.mem (to_uint a_mldsa65__sign_dbg_hint_fail) (u_add (loadW64 Glob.mem (to_uint a_mldsa65__sign_dbg_hint_fail)) (W64.of_int 1));
    }
  }

  proc enc() : unit = {
    v_i <- (W64.of_int 0);
    while (u_lt v_i (W64.of_int 5)) {
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint (u_add (W64.of_int 48) (u_mul v_i (W64.of_int 640))) /\
          to_uint (u_add (W64.of_int 48) (u_mul v_i (W64.of_int 640))) + 640 <= 3309);
      UGhost.safe <- UGhost.safe /\ (0 <= to_uint v_i < 5);
      UMldsa65.f_mldsa65_polyz_pack((u_lea8 v_sig (u_add (W64.of_int 48) (u_mul v_i (W64.of_int 640)))), (u_leas a_mldsa65__sign_z v_i 10));
      v_i <- (u_add v_i (W64.of_int 1));
    }
    UGhost.safe <- UGhost.safe /\ (0 <= to_uint (W64.of_int 3248) /\ to_uint (W64.of_int 3248) + 61 <= 3309);
    UMldsa65.f_mldsa65_pack_h((u_lea8 v_sig (W64.of_int 3248)), a_mldsa65__sign_h);
    v_ret <- (W64.of_int 0);
  }

  proc body() : unit = {
    i1();
    i2();
    i3();
    i4();
    if (u_eq (u_ldrsw v_norm_flag) (W64.of_int 0)) {
      i5();
      if (u_eq (u_ldrsw v_norm_flag) (W64.of_int 0)) {
        i6();
        if (u_eq (u_ldrsw v_norm_flag) (W64.of_int 0)) {
          i7();
        }
      }
    }
  }

  proc main(p_sig : W64.t, p_mu : W64.t, p_sk : W64.t, p_rnd : W64.t) : W64.t = {
    v_sig <- p_sig;
    v_mu <- p_mu;
    v_sk <- p_sk;
    v_rnd <- p_rnd;
    setA(); setB(); setC();
    while (! b_done /\ ! u_eq (u_ldrsw v_accept) (W64.of_int 1)) {
      if (u_gt v_kappa (W64.of_int 65531)) {
        v_ret <- (W64.of_int (-5));
        b_done <- true;
      } else {
        body();
      }
    }
    if (! b_done) {
      enc();
    }
    UStack.v_sp <- (u_add v_fp (W64.of_int 112));
    return v_ret;
  }
}.

equiv sign_split_65 : UMldsa65Sign.f_mldsa65_sign_mu ~ S65.main :
  ={arg, Glob.mem, UGhost.safe, UStack.v_sp} ==> ={res, Glob.mem, UGhost.safe, UStack.v_sp}.
proof.
proc; sp 0 4.
inline{2} 1.
seq 3 3 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\ b_done{1} = S65.b_done{2} /\
    !b_done{1}); first by auto => />.
seq 16 16 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\ b_done{1} = S65.b_done{2} /\
    !b_done{1}); first by conseq (: _ ==> ={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\
    v_sig{1} = S65.v_sig{2} /\ v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\
    b_done{1} = S65.b_done{2}) => //; sim.
seq 2 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\ b_done{1} = S65.b_done{2} /\
    !b_done{1}).
+ conseq (: _ ==> ={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\ b_done{1} = S65.b_done{2}) => //.
  inline{2} 1; sp 1 1; while (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\
      v_sig{1} = S65.v_sig{2} /\ v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\
      b_done{1} = S65.b_done{2} /\ v_r{1} = S65.v_r{2}); last by auto => />.
  wp; while (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
      v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\ b_done{1} = S65.b_done{2} /\
      v_r{1} = S65.v_r{2} /\ v_i{1} = S65.v_i{2}); last by auto => />.
  by wp; call poly_uniform_r_65; auto => />.
seq 21 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\ b_done{1} = S65.b_done{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    !b_done{1}); first by conseq (: _ ==> ={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\
    v_sig{1} = S65.v_sig{2} /\ v_sk{1} = S65.v_sk{2} /\ v_rnd{1} = S65.v_rnd{2} /\ v_mu{1} = S65.v_mu{2} /\
    b_done{1} = S65.b_done{2} /\ v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2}) =>
    //; inline{2} 1; sim.
seq 1 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\ b_done{1} = S65.b_done{2} /\
    (b_done{1} => v_ret{1} = S65.v_ret{2})); last first.
+ wp; if; 1: smt(); last by auto => /> /#.
  by inline{2} 1; sim.
while (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\ b_done{1} = S65.b_done{2} /\
    (b_done{1} => v_ret{1} = S65.v_ret{2})); last by auto => /> /#.
if; 1: smt(); first by auto => />.
conseq (: _ ==> ={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\ b_done{1} = S65.b_done{2}) => //.
inline{2} 1.
seq 7 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    b_done{1} = S65.b_done{2}); first by inline{2} 1; sim.
seq 4 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    b_done{1} = S65.b_done{2}); first by inline{2} 1; sim.
seq 15 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    b_done{1} = S65.b_done{2}); first by inline{2} 1; sim.
seq 7 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\ b_done{1} = S65.b_done{2} /\
    v_norm_flag{1} = S65.v_norm_flag{2}).
+ inline{2} 1; seq 5 5 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\
    v_sig{1} = S65.v_sig{2} /\ v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    b_done{1} = S65.b_done{2}); first by sim.
  by wp; call polyvecl_chk_r_65; auto => />.
if => //.
seq 9 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\ b_done{1} = S65.b_done{2} /\
    v_norm_flag{1} = S65.v_norm_flag{2}).
+ inline{2} 1; seq 7 7 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\
    v_sig{1} = S65.v_sig{2} /\ v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    b_done{1} = S65.b_done{2}); first by sim.
  by wp; call polyveck_chk_r_65; auto => />.
if => //.
seq 6 1 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\ v_sig{1} = S65.v_sig{2} /\
    v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\ b_done{1} = S65.b_done{2} /\
    v_norm_flag{1} = S65.v_norm_flag{2}).
+ inline{2} 1; seq 4 4 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\
    v_sig{1} = S65.v_sig{2} /\ v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    b_done{1} = S65.b_done{2}); first by sim.
  by wp; call polyveck_chk_r_65; auto => />.
if => //.
inline{2} 1; seq 5 5 : (={Glob.mem, UGhost.safe, UStack.v_sp} /\ v_fp{1} = S65.v_fp{2} /\
    v_sig{1} = S65.v_sig{2} /\ v_kappa{1} = S65.v_kappa{2} /\ v_accept{1} = S65.v_accept{2} /\
    b_done{1} = S65.b_done{2} /\ v_norm_flag{1} = S65.v_norm_flag{2} /\
    v_hint_count{1} = S65.v_hint_count{2}); first by sim.
by auto => />.
qed.
