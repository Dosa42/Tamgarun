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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1eeef664bea8df283dfc4f7cf81bf42aadf3599b7162ebe3254aecd833bffa40a3942163b1e8dc5ef138a70d0334393b7b09ba70b9e6aba6caad19624f2c2403
║
║  b63fc88cba30f4f36af9638ae4082fb313840fe0b9fe62f85446f12381c50379ca170c7bf0875d0052414c46b3e37a5c5fb1b858fffc3fa36ae525e449fd6574
║  1825fb248cfe47a674b122cd7f1998f9005fc4e96dd6af52e0a7f9f8e3ed204b7f6607ad88f39fb94bbd98a62141878e9b738ea82c1466aace8e47878c55cc0c
║  b15e1ff7629c379c10fab0510b707587e61ab8f441ab3d48fcecf0b49124b555d6bc6767545a5103c619d1a5c65e2b8220309435e22c96205ea818b99a4651e4
║  93c9c269bb10e07ab9037301674d3e2cbab724baf77f8a50c48f70d042004bdb3a61a839f4d5d04d72fac2fde261cbbcc3d7dec260b7dabd94655dfe677b158e
║  6040a337c60609179067bcefac8997f5e8f1e6e6bf3512e85f5feac2a05317d627c039f54df1aebd373937832869e6561b0ded98dc31770934aa694dd1e06fe1
║  ed06128b4584415b7b8af737eaa70889b1865bf60b339d330bd7ce1e03b5494ee64d4d2fd9a07ad625f087b1abea31036f8c3378d269e8050042a25ae1563a94
║  3ad007e1432e9272dbaaf0bcc016a4388162d51cbc3c4cd5cbc6a487c369632df6c936e680ad00b42b8596862e942ac0e0026072bdc405cccac316ce9b2d6208
║  1f74f27ca26abcd7fb6ecdb013081305e511067f312fb8183013afd8c98431cf2b087e4017d10f6272e205a29b1138b43465ed2e52409b0d32ecdb6c3d1ffe94
║  266e4aa56b00c607ea0b60709e5604440fc47e927beb546443ab781086366391c7457e4b47845c341a1f3b2f6b63ec59528b20b3cf9f0445ebfaf082bd91dcd3
║  353fd0b86006c9f6f52750dd47b9ea4e4dfcd8c8d47920ba616ab700443d115c144862c8fe6fe7989e439af39c36b9910d10a0c242c32d82bd8b49f85ae7a719
║  e76fa20049625811451ccf3d7588939cd986814179d23be5168100ae4e54527db4da18727e88f5be1f1a4c84e95dd9c676d5583d2f2b56ae10039122abb3d949
║  d9b6df972456bc2a303801eeadaf0dc4ae7c32dfc9cd866fdcaecd8a97dd54699d9ea1a18c40c7b7effd07501176e755db34ef0e71af0fc8bd839811a12df1bf
║  cb1516e65e9f562c6dba4b51dfdf49bd946ee8ed290392e5398488d25d843ec04304bed193b0da5a2c1515ba12c4a28b5403aec83f71463587c05308d71f7b7a
║  89be1db6a2647d1d090bdb625b70b15a0ae0687546ba5a0ff6041316409d3b1abfe216e57aaaa4cb88c2748c0b7c0d9fd1fccbb9a6c7f7d77963d11830593c17
║  a326aba77e9ad996e497379118d106310dfea7dfc6fc9b8dfff9ab3e416b8a35321040337f9ad05765ace08223325498eddf9514cf28b192226abad5058100b5
║  27b42fa915c388af27c9d38c60e69527d2b7be54095b603da59324ceb17970139e13ef2dde282780af6bd60879465fd8cd3f070e4fc98509553f013bfe170091
║  c969db768769a62cfc1b9a71789b6b5e6f060b43831988ecda451daf378ad68246a4aeb427c613e0eeca319458b7f01f4eceb6d2f0483bf2aa8ee85390085089
║  a1c1a0fcc533a2944af821bf89d7a51acb01093b1fd3adfce2df4e9d6b94b7a08dce5c851120a5ffb727497c6b24a666fef4e3c15b87bf2310c5ae516591e6c6
║  45bc9b1c64a52c8baeda5afa1921b0386d730b861666a449f4500b4a063fd3b8a9de0bcef6d185d877634127053be32ed7d9b100b971ce9d96d12e565de8d2a8
║  6fd29bbb2ee2fc144d8a89e4288c039a9f2f80bdad8a4cc597b9a6b6803179d71b706229d2154509b3dc6da622c88aa721703da8a6ea3e5c92b6d5e21490ff18
║  e68114158d8132917e1bbfb2c335dd4268914d8dc6daf2604595ea32c46451bb7372a03b47402f12be502ee4699541ef27ce95b32f633b6dbdb5596ac35a6c83
║  b5c7c52eeb81386c46b661f84d05aff006806618119dfa67c55458923cab2c364898f472f4b889604518d52785bda6cb1a8eddb511d997d076110d9e3442d91b
║  ae1519d47ccc8dd274db57e29e92e5b102ade24de6946a826e203154a1f6f7f8c14b488bd6d2f826e3b3738c155b1e36343ab932a387159fed029cbe4cc80af9
║  c356fab8f6282636d57e15c899003a92dd3f68c179a6399f49b5ccb988330c9068ff9a10085bad5f759fd55fe4cf34973c68997998fa952efe691afdadc7fcbb
║  8e05a4fb36c3ed9c3bbf1ca4cf2090a235c9ab82ef57d8bf35456dc2981f172d384c146cd16d40954007948b863ac5d8e5debc12cc3b1d7916e1b9d01e27b4ad
║  ea08d61993059cf071b1b784169ad8b4a0b5c313dbbdba83d4c966b43c650ab82ef93861ae41e9da194797db5adefb50ef15bacce8b24dd36e76f1b3df1e9c3d
║  374e2ae2b7d56d9263b1d15dbeafc6e85befcbabe36236eb4395679cb5c0d763f04d52c335528452cb77683b5f3c565d0ab5df9a1a72e13458d1095822997ec6
║  6ac1a15b94201f17e138badc2c856bcee989509990b2a2f94236109ac87ecbd669e41ae2b87ef6280c7a54d6ea7f4d4ac67ce78b818b0e35dd15f28c5315ae0a
║  d125e95b2a931910df06879fe7f4115622254d6a0e5acf91e20fa6537c4139e1f769e90378bcaa520e5ee7194e6bf5d0c2860787f57aa477a5500037629d6b0d
║  b922397c1ae75e18182a7be2336615a3f2e322357cd0303720e7596ff25c5bd010432265fbeda07990de7d423a06ac32d224074492863035ff53f71fdd80abfe
║  380330af1877fada031bf8f309dd2e81df099579c56b7c08dfaf9bb4687664e142182aa22825e472dac911a5b27f941b3ffcb55741d23c8ea314efad40a4c37e
║  53d40f505c4c81237f66d715e4bd57c190aadcaa188f96fa7d72fe5a909880b31e32cd4aca454fdc70aae0abb421f005e8419833173a140fc2916126389103c1
║  620a0134e2bf66d3f7a82b3cb766fc8fcc6daa08961e2daab15b831c3fc8c0c28b75ab6089f7de5082d8b2577bd60c825a861c2c203f90490604fc66d2f41744
║  73e97ca69be143adf077459bd13d9e811664ace9b32540dff23b3c8df1a687268008c09c02a10e65803097f07e1a7c48bdb66133a1f19c609df790c532d3af2d
║  3aed9761e7f7f6d23065ac246fd54527396550ed898737b020f372e71db3527156d7888118aa663da9a720ca98adf5e3699bd2298fd719ff357452004a52b44a
║  91bb5fbfec39733a69377bc906a459a29cf7a5972840570608049ce470c00f7b96ce062131d978ae41ea72ab179675b61d01bc3c8215ea4f51f716c8400d6311
║  b7b45df8d3386b1cb5f0d34f866ce750ac34f5bda5213e3f69b4fad157f5e680628febf07dd9561237a4f7f45224fdbe5d060226c04d03573bf7ac80f6c2920a
║  47a53f297f86511c1067a5c858f6b0568bc33c8dc3b27b5f48c3117571da1253f08542eaa9bfb832459694e3c4602fdf8ae035cd49d07514cd3dea6b96a40aae
║  ae53efb76d18f46976180288cc020e7a09b3d7879ed3666d6576e6f31222b04aed02a579188cc15d8ba212571e2bae0417c905d31dec7b91ad66206407a0bb06
║  9d0d6d9e038cf878fb86ab8300d59a4304d57ce4ef92d91a116183c9a2c808004035d2f59bcf8de7f7d7c67b26877d0aa562b328405b9557d2d92dce2727fc57
║  613df8ac988e2e8ad46e85fcf7eea7f97c84749d39b0a94ec4119b56efb8a7b8199f0451dc2c3ce85ee7f21ac6694d6655354a26071d9c251aa444b5442a9c99
║  959a3cfe4da5fb743a82fa98b87c5e5222f0d4bd7005601c711f70d8e2077367e8f7972af4326333b23d3f3ccb151236a81e052bd9e027babf13ef8ab048c4e2
║  cd30694c8e97345d2452b210cf3e46474d284dc64927923665e7a04118a2a178986a2744f25c344e8a6ec7885e56603a8ac4c4d1897dee3bef81fc561849c245
║  38012529a0598c85718f178c10715433eff91c33c820dbe7b2bef3cfac8c9e6902e9c4c7fbd54f9a21446d3f13f7f4db9889c93f895c4bc0d00971750198e01b
║  e15780cca16dc93f60e48464db36ad8a53213424c81d9ec5428edf04578ad314e766bc1a4a6a8cf373a169899f3282f253ff37919a2477a67d30f958c72eba35
║  5d00f1b25ca52b9630ec2e0d06d6e29838cba64386ff07dc52455ba322989378065e2e72e1d5a9c9cc55b9527de029170bcee22cf12b601abe6adda7ed050b08
║  7888093f29b5a34e7f76dd88a0e0bfd54d7af53d36f9a0976355dff959a04f93a1b60cec65c052ca57e50b34214f98e4d8298c59a8c08e00d1a3fbec3f151794
║  4b72d77cde449a42e8b6a4714e0f8e1b7839dd700fab793079bfde41f3422f4ad976ca9e954918e9426380e5daa0b91dafd0c048f2d9d87882cbec0e7a8dab13
║  d9b492afd30835cf2babe9e5ac3d17bbb8d8aa7f4d50452a85ad1efdf114d379c7e44ce478e6b7cf39144ee4446084d0df4ea482811ee78553b335b817a8ed61
║  95a1583c680337f973f2ff737326eaa7d75fb4310d1bdd0f7768b0920113e64c40fc0dcbba41d6cec12eb4ef0287a6991c2b8cfb31b06a47909c0c3fd60f0c41
║  161e5d4b335aaab6548fc05d6c155c7408333e0fc4d75257d9b305db09133c4a3958c3fbbb1d6f8aaba0d2d3a2415dda0deadf7edd9f4aee0af0762b4586d676
║  76e08592ce943fa8f6448c736776ece8fb7f1fd345f194631eedb614c97433d6d217b37f9a66496edeb7f1eea940bf97cb61e5ca5c89b4662739f8baecb165c4
║  134025db11e2e1742120b6361197f16b25b33d56b930528057e6ec81553c78c45b9f766a61ed65e1b07e2ab73da2c2e7424abca6f098ef055c5af116132e4c6c
║  94f8d83964aec8b4fa2e52a15af5b95d81e710cf9068640970079531923da4de2b2fb7a29d9e2c07998278f13db1619ce11f09ae3477fc1d26dddb8c0363b82e
║  006bc871c19dabafcb1b602cbfb83abbdc9f8c0ec58a534dd3401fbb7afb955a44df7ce5d35045c7e8754e8ff943b65f8e1e04bfd4e71a0df7a50faba4b9a6f7
║  40ed7ecef1ea2e734317d082c5c55ea620d1cc9323e91b1acdbf97cf797bc33230dbf06e00602ca6c1c20d4519080109b9dbe4ee83e53c8f51df19b58316c435
║  4c56e23b91790595b52d1b44b1ff2860934cd50ee2ac4120b432ea6c08a3fdbdcbd8cb505021634e714d3d2dd1fc2ca0175d843def2996e569b518dab7bff71c
║  5122395b9a2f8274a935cf4d31ca6963909b3f0c76d7ec20c4eadf4ab9bd3bb557de4f5e21c3bcc252527d3b1ca7f91f09363ef54227a25a92065b681ea9216c
║  9980ec9851dbff42237dc28dc87dbaccd0fafa24ec98d1b1b0536a93e6e90f5282e3aa5efc157e604486d8d5b6b672ea5f84885b60a231f05585d7d7dc89d1a7
║  1f2e57ca4eb014e0f76aba15b274aec13c3bc3aa319951a533b077b5b1276bed4f06c64a9c01468cd4fc2d9121b2093e2c0f225772f66f42dc8a6ba8820394ce
║  43a085d560014c6d81c98378b67c3cb81f3f6743e336ef0dd67fd3a82cdffdad41fa528ac5b2a90e8fdfcfb5bd77916297363be2482c2116fac681d668976618
║  7e46097f638afa1afe45abde06db706fc4c1837fc53a18350a790ba06fbf3cc75ec5dcbdba01635c9d4867a477cc4adec858ba974ba85ba7fcfac685acf88a8c
║  ce89e6e9788395e9b9879151edc30780216d4a3e3603593e806dac7807494b33fd9c8add9f9ca1c587ee1f83d248cdf8ac13f53bcf6e19bdaff22aa3ffb2e296
║  a7e54baf282e1523b8862e0c768f0effb008e2d30dde0625d61a85b0faafa381e75c7d11d0f75381b3661a4920a1b2cf6f267eb6a80cb1d8b122264669cf5fa6
║  e7b59ac9a3977a4d893d573d3ac4f3e65dd76bafe5bbb1b23ceab0db568ef4e4bece7334786b530dfaa321528d512313b1cdd52c3e2c3cddc12499a1396bd417
║  90e880b1232303aac0bb5d80c04a09329a20787f13abcc19d9c798d88dc9947aae7b38919ce521bf7b742c2dc4265d473a342c973c99cdebfd3844c47f453afd
║  0c5ef1ef45417c0b46cfbb8a7d1925f15f5314f6c716e769d6e8b0b9730dd4fab0d5d14a8ac466b31d6ba392427388f1d212106c1aca3cc792103427e749f321
║  6b55dc9ef8759d1e9e7393e69755624afa353d4d6ac376fc1dd83fff7a21ad277edc0bec160d9ac5c2db5d6ef36dd2a148ea8d722f4a7c14e6c4e527cb6bd273
║  67ad467d80de1cd369caa870b35fcc8fa9ee516752cbe8ea71361d01a19cf712b7ddadb27cf1e2da837285f1cb0c53c5dd4d432a49b9ab338558468c7d0dc825
║  73b87b52763d4d182400460967ae0fb22e83870575b86c5b4827d7b3f6a554bdbdcce2fd34bf15813330e44eda4ccfd3861ec613e9368ccf6a045bb5b46968a7
║  3fcf42e50c1852588dd9c4fe43c103e30973cfc345914d2da691e9ec39bc04debbe3af8f474030637fa5025e73950f4b64376f73dc7bfc59c7be4f988969de95
║  08224d4f6c8ca5d200092530d2ec0211333556becc3389a2083f4fafbaca1b1d70e9eaed598e9ea5bacbcdfb0000000000000000000000000000000000000000
║  0000000000000000000000080e15181a1e242c
╚═══ 1 ═══╝
*)
