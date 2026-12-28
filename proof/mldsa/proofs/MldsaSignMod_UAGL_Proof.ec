(*
UAGL ─ MldsaSignMod_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignMod_UAGL_Proof.ec ◇
║  kapsam ─ 44443 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8f90a9fa5502a65788fdf7cfecd2e8d36c3bd58aa9e7c3314f2bd1430d4b36df1ee04e2e471dbf4c17293ce034cc37c22fdee55cf926033f58f71aa7c7be2601
║
║  610effc5faac5eb407a94333169dd942c8aff2354fd09aea1623d132d3eb80f0085c37b4169fbb205cd283641682cf2b02f48b06dfe44405dc3138f1c62911b0
║  c4131e212c4f026e94ecdb3d4b9453a8bf30c766ba5b00ff139234ecfd7b956dc27ad0fdfa64c4ebf38c7a46814945a49542eefe5507a6a4773c497cde3799ec
║  d975ed6b84c19a90caa7b6ff27487e125d1cf02b62a8706cdc49b57dd3bbb06f722cf644b2eca7750e8bbe66ad028b3c243d2b927ec5f1a967c0e070e48a83e0
║  166093adf1b5ca0a2a0df371cfbe3f3145f3ef5e0c149f03cb1f7ef9ee2a0e89aa9befdeccd2a05c8a723f4354046aad38945d76e9d010ad1af7a84894072e56
║  2b312c19474b5c353b7a062d45a9bf0451c3b99fb5f3a3359ae6449f63602b695d16dd54092ef6bdf7784fc89fee4dd33d4c69346bd179118ac0e14d3dd4e8e4
║  62f65439b05e6db8ac116918fc1d2fbe3ea1f29ba59d71f4996b21b41eabef44f4ed63912e6945430ef4ba5800cb37e3c3a11857a4e107ba7c2365c48f4671c9
║  585d87f16176d1a19999bb06ab9632ece6d62da02d9aa93b1037faf71914484e0715841f09039fbad7f1cafe84226c2d573932847e4a231e40639ba44cf7d25d
║  c1e18bd485f6c17e747773afe8560e28c91299351044210b6c1ff855706bbfc360238fc1668517019b56eef40ce543043ba36d316728c89dd78ff77ae7066cb3
║  820c87be82231be8961f0905d222908f84a6f273f29b7614e7add33e91c46043212d76163bd1113f69e1d3ffd3f1e3dbe59747a5b93a724415a383515405bffa
║  247d0ed10d9d6650951dbe287f7943ea8cf3b0055aee8a7bd36b82839fba064b379f864a99e0a6982a53441a9eddf72f30f66af902bf538d3ebb19ab8d21a447
║  eeea05249e570bb739e07a73e4e7ffeb1667e914cf0043c5166a8028edf9cb9cc0f7f4d4184905e2614d52558195ada6431cdb483f26623ea2bccbbc5b0be2da
║  6f2664497baf86cf806685c847c303791e138e7755d50a1a4a345144acd724cce8ab8835f856cf16a431bc88b72765810c8e086306edeb7799f0b0a628210b49
║  04ba82e9e5f31242b3c91b411cd6e279471fa3ddbb7c51321d16be48cd4305f735942fa20c75aac9a95b684e075864838b8bf45f3af876588b19dbf38582db06
║  b2b8c5279aacb7f9e6f1a9870fe0ad22bac78fca91ed989ebf2c5a650628c4bbce517218c286a5d0903e9772376dff139e44f2377f54c3246a90b7d7a446b3dd
║  a5b96a01abc1dfe342738a131332cb7956c6619c88a3e378bde2633f17adb7c2797d75574c00add8e3b9a8a6ed69e72e3f22f18e89a1ad2252956999fd51bcfd
║  003de90cb2bbddce1077cf5ffdc814aa7be4f3ffcb4466c1801810f71111682164c85ddaddbbfc3bc071d6f005c9f0ed4db9375af5d82e854c8e5e8b53998d09
║  0384bb93b540564c70aec577d9b8a8c16a956f0269d9915b9badec732e30fd0c8abfb577d3b7a50b6b60a126e5943980c3ca1b298281c929b73098877f860bd0
║  9f61cf4d07ca593f078b261ab9f8922c3a89b5e96f0794e794f269bc763031383ba7dd39ef424c1977a14f4beb8f8abbaeaa1e504ec313b20c0b0b6b87622aeb
║  6a400a3c954728662eb24e082d77aeb0db042c0b8d3358e89c9fd7b4626cbf580b83f90c708372eb36f4a10f7ce62eed9b1188b32d9543b0249e225fd34d9754
║  a567a87baafa0fede4edb8e2cedcdc76e3224e0d2506aeea9e26f17a3bb193f3439196c1d3387c0f201839500a9ce53d4400c484c6abc823c4456b949f7d9fad
║  ff73391b7bcc8e7a0bc4d444b8a661fd2aec5e4e689753feefb8f4bd6e447b1e98d2ef114933cf55bd0dc69276946fbe970897181811411065ba6f4a79275b19
║  5811d34eb868054556ff11d30df3f6310686835f35231dc98d6b9c4d5deb8bb4e5527c8dd758f8dd02d7efa63e97bcc92b761f0473cd2d442788b52f2e33a750
║  20ef8c8da3365722c1e2e10de68eed32f2e1e559deb3cbe1d74f91004ce61ae2ec6c38864c61d50ba3aa36f39b853b113a7ca04162ca27f28976353e6ea90fe8
║  601d1029188222ce9ddbf243e21e50d4860e8f7e621784217a4caca14d1b5b78b337b15b942f84edd15e3ad27765f421889a3254ea0f9b58cf95c8862ad67a11
║  b37a09def004e6788da4a828d95cd5dc2d4738236c69ebc8de8d77037601c38843855a570249a05939d4963f06dd84ba5d0337c1cc826574ff2c622503c79a4e
║  29228f5611406e76fdeb818022140769105553ddd72c915be6332739adbe6b1b77503157e7e4e741f0ea8da4cc18d3500c66c43e4920edbc7316b67d14bfe008
║  a6746b31611d866a2386ee0f52f09842096601e77fce4ef0c61e7eff426eab87b71e4b1fd13c860725a2100bc8f7072dcb15c507fee0bc17a22ce5e42efd5967
║  42996b8a05d94351e9fba95c2c5e84c45a4443bdd6f8314bf2da78b9467e13d8f40c2a77eb8573c7a62e2288b4fc9682c3eda902f6e757d5655567c4b9029393
║  4b36b641e1b3e1cd265eed0508f44b8047139263a9fa2fc24fa75aeff3e86a09a15a8e8fe8e7840ea016d14b7a154da5359c99e4acba1c1845829ca299e65996
║  f4136574447869ccd8dadc7fc310793ddac1a1969ac435b5b824a0f28942019c6fa81b76ac34f9f610ca2abcd160ca555415f4f03a01f94337b73164c110398b
║  22a0472e603998a20d91de20150091b0f64df59bb0d18c07d435710b62629ac8c6d0cf48fc6d5eab78539c3a45257485466dffee7bf8dad45b7e0e554d29d36d
║  9f65ab96649dbc4d6836e5c282029ee90b637ec9af59d28c41d9350c5eadddbdb2dd65ea5b2ae80f07315083f2bf60bb93840457682190e5b0da629e2bbb6dda
║  6d4d2b6e9e36a6e78cbdbce21e671ba8a8e1ae1e1f838913e4caaa28b49f63ac305c5286b427795b1f6b57489b2c0bcdf09c1fd21a84f462c582a5cf40b6cea3
║  ac1ac51a8e103f98292f4a04b67dc1b23713a115336412dfc8b0183625e9842be8d314cef6f8ae007e295a9557974f20d2689e6a1c28bfbed86152ff0fb6e79a
║  44333b45aff155bdde65f9325f52213e39f4f5934b3566492c68abcd8599193a458156006a072b5e779049795dfbba88aac57a9dbce6ea24391f9ea9167000f7
║  d92648849893bba59b81921b538500840f625c361beb5851885a9507708c4152cfcdd7e278c8c96ebc1a4117777955341c597b27a4a0891d53f55114cb04c346
║  1aec04d19286bfefccd047a365702185604f224836f822bff41dce5b3e2beea13b6735be59ee1925e7a4964078196a9fd48ab7fc7eca9aec04a633293c6913fa
║  bf6b0b7c4902590f64f4c67426bd547eea8222c8c40f6f1fe8d2aa5333c908809fec05cbb4db76169e868345acdc339a38b1d1f9f90a9065b95c52a05f3891f3
║  d9d318ff6a847884c2964cc05c7c554787e4eea7a60e89d8946813b1de679c82fb27a9e25194aeab3161a46bf7d36cf5717d2a9eadae812780cb67a828e70777
║  3ff9bbeed6555cb5f6f68fc0b490e9705efcda57966c652c708a226c29bcd511842e39b068ca38c2992308f2aca2f8b5a5783057601e0acb6636f28782b61f2b
║  346360ae16bdb6a9f1aacfbfe4186fcba40dcac48b51b1afdbcfe4e839d6334d3f21cb94af1494e11155cae8b3fb5d5b61c39a5c8d8735ebb36cf7f5ecc89ee3
║  3917537ee9f51cf3b958824cf624b70d5e7d9dfdf147ee32516d5e2b8e14a623d93e838fe644828818520d21e2d7edbb670980705184dd47b8772271bb1d4316
║  7555792e10a4e208434b79280e3d41b8f7e0daea563fbf501413fa302ece7dc878751821f3f9e22abd447ed03e1d59d447d94400ace6e4f9e6535dcfebecd5c6
║  5f64ac6b093c9cca265bf5ee20a3bafcd88b0f05c5dd107a1c02d6c12e9df06b559448d97b4615f3b80df5e0c5e5b01e070db5b0c0df43aff9a6b6c44cd90990
║  562cf4ef7adc3f93e03546966ab2f06fdbcdbaa7aee381e3d7d077bdf0a69ca22d3dfbf25401ad4aa874b56e49efb4f7cba14aef5efb8b5bd6b5d8461c6d170b
║  de2fbcac84b1c2758689a1fe3252252667c0bce7d2d9e86772172bdae96f45b8be38b0a7f493e39f2d0d896eb422a0c51fd36db71b8803a6686669d5f5206f34
║  fbc90c70840b6380f17fcecc81fa16460ff455c26ea13236efe8e964a2fb596221538d3da149da11929587440406c95fbd14ed5e579a702905a97a4d809f7cdd
║  c06fabd45cd01a4b442d9893e2eb8abc83c7fcd9e45061a73acf30fd30c8b4099b748cf767794a74f1486bd6122d2900a3cbbb45b8f9a45a61d3b0edb7fc21ea
║  0edf8de78a75c5708007ffcfaf898abf524f9371260519d2c50410c85bba6016e9e8f56df807f8da0a3b12c71a508d77ca4fa27f2cfa2d4ee4eb0965930889a4
║  0528e1598cb6d104645c96db97c923c30ccd11ebcc2718a56f1856f829a9980cfa6b9ac578910162aad4c20843af67e0cc6ff48b193783d59a96a4c7ef68b7eb
║  88930b1fa9ecbf77866d2a1b4c283975f6f4a003a77b7876310c0a11fc40cf58974fa94a905087db5be8d0284fcaa11c0663b207598c2793f84c480f5b631b2d
║  15f6b4ec4bbf9a04445f4442f2bdd7f440d0f9692359f6ad95fb88f57616acc9518c89dd9cf03dba3bb41ba581e9cf358a661d9b2ad381bbc6bea1dfe3e0f7d9
║  ee3bf9a5a5017d8a37e3d5a163b252772c478f6327a0c048116c01e25f556a1024539815588d669dfc7b66e74e438ce9a944bd8f18f09b48ced8f8159dcd074b
║  75d1b9f7b854aa1c9c493b1a70ea943aa097d4cd848ef88e5dce74c03cd6748ce62e8188a763e9e73e6ca3c011ae892e58acc912898fbceaad76cdc42b451663
║  590b17acf07999a01e28952f2e9353b0aefd5e8f7a3fa6616ce7df5e450c868e1dee52ca8b92db4360670f603b4596b998f00566c8712019d474685a2c438922
║  208608aad22d875595a61e2982d214d14c9887b008bfc58b48b3068f531a3843db73b9984d51fa030932a647ce50fc1aeda566858eb2510cbdde7a40cd94ed7b
║  3fe9ed809c6ec63399be281e91d6bef7fd446796e5ddb8e696e95e19c1b259bb80ef70e6d14ac39758131c2a298f015511c51a974c03a1d621a0b6804f79e3e9
║  a5387451d25172f9a1b16969b0f54e261f84d1afef6885a8e21d0e88a9882e286f74eced8902cd25ace434cbcfc5837b8ea58b14228fd171d43717e0d4beb49c
║  6ef23c7a8c073796b957cbb1f28836509e4355b5bf8f46ee34813f73e31694855c25555587f34515f73a01645339369b24ee19b9121be998ee191a65072f71c8
║  34c4474dddce6f88027cb46ad04e6a6ed7306693ac08a503da9421c619e566f5529beef0208298ea16443888f800bc42f4d8600f3dd6b442e74901f589b6726d
║  7eeabff29317397ff661ba8f230c9f3ba6d03f004a73e98c83e4da745da52efc15ae12dd7a00e640843583790dc9254a8f2196461ddb1b20393c731740c35e06
║  cf1dbf56ffa238d2eb5e0d9ac247cd03c231891f7ba7397f04f83b921d662a1d0fbcdce37125e5dc97bf61ed6f470942ae59fe1c00072ef19d08e226bd25cf18
║  7eec78b1e95be677bf75b99d3f0c31c88fbd27e60456d108889c5d02e4456115cf34f090f3838fcdefa98d66375ad634c9c05a054b3d767f93acb02cdc185e4d
║  e491cdff19247f37c464d2711190b736271ba5f1f7828e6b1a552684566a9b3a7a2488194549189b234527621b2c0e14f01a43235d668eeb21cba7f95449d9d8
║  45a07ebdc80b2bb46d3f70cd856d07c86612c16934539f3b8b4643b542d74905e0e3b2cf3e0334406142389351ed577b8b90ec18320d66f0df021b2a15668f24
║  05d18deebf7b0aca21da33c024bf4ed1461eddbb5d428efd1760f50179d58077e8f3ff73ecb5b9b039aefcaf54f8489c4250d64a73c6de9ce5df2d2c2c0eb0ec
║  38033e0c1cc44ab4362c62c2f5e8b8648ecf2300a38183cf3baac36e1d29a7b9594280670eea5648bc31d8a0b197969bad832cce357b3fda5cc9f961a4ef7779
║  6a759bc9e187174fe35ab94ba0d3b3943c0938cb0530ad3b3afae05a3037ba9f709a7363a01b5e4e1a08555f8c917ad3f824598abb5e9054b7f3381eda759dbb
║  40ba092853c36c1e297e29f922b92857c1b78f45c77d0fe9a585ecc18ff8840b90a980484ca6e7170e4971ade18e3ccec4cf307c59d61f4f7c76454fe9ded37b
║  25be6059df5e8f0391cc65327284ef0de31ca5cf80c675e1aa50a5ae0acb6432336b98ff48c9ccff7cee903014ac33e88bcf5f0df6603a13eafa9831319c3e7a
║  b0c0c4bc88e34b7779a334167444948766bf1a8d681ddf972e792962fb4a67a417eb00e13b7c16cc84580a842209800462a0d32077a809507929275d883b135f
║  11304c5e90aab4eb2c4176888dec393b87b8bef6f808111c23355c6a778baebdc0d0fd06334d6b7597df070d1e4d6e969fdde5f0145255adcadf000000000000
║  000000000000000000000003080e15232a343a
╚═══ 1 ═══╝
*)
