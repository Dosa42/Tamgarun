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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  72ba8b86945ca0a98f4e957250a0085f03623a325e2ac1804f151e0a36e9052fa8713df8e7605bb62e0d96eeeefcbb26dad2fe3a2632fdc0314c6fc4701c6f08
║
║  a4369376ae5bea9e725c80e409e9a692c718be293eaf78992ca7d24c0084f4e32d6d9d3df7a22450852e30b5a838b4fc3407cbfaaf0b7592baa0fecd13380373
║  e5a30cc924d35de0c8f21ce5d6ad548e638717c671c92e860a28c7c873875ee3572a044d43046ce4a911591635af87ee8b4a863ef4a43ab41bd94470e22a62e2
║  8eb9cc8d34a4a78d9fc2bcb500e4706272df53b0434e988af9131148c7dab5e369c90e902e7819e00c2daae49189b800306acda659bdae6266999842ced6e065
║  60f75ca4d9591821bc528f9890b82258c5908318a36e89ce1a4a62de3f5bd60756fde515aa9932ddfd83c66ce746955edf81cb5bba071e3eca8b37a6e4c5df68
║  0c7791211628de84fabe5fc24293402d3295267d155863c205495f987602a2fc4088445a098afca28e3f23e73e36ce1a3d0eb80dbb34fdacab6753a99acabdac
║  392b6bc24bfe7e1f0f99b88a64d923a557fa4e366e35024886c0a6a503b3ed1f4e96e3ca2713131308b8c5f73f5252f4c2290e204e85681485e2c99197878fca
║  03f50987c150bf7de5890261a57f4428503af5b8847f8fb9262e46e2dc1628621de08662e50b5aac0889162f0737572fd1a2ba39eb28472809bbc889a038f33e
║  93625f66056166b52b5799221ee67fd56b4e51fb791847b0757419d5025db5b8a71a3344fc6fc16522e1217048c93f757e4fd5a853f5552d3f01fb7d5f20c6a1
║  0f0bef007689030013530b49444c380aeb9ae30caedc635c14d7dbdf8f91b94decf11c725c8785a77749c5cc036c22ba93ff55f952356a625c995d67728f981a
║  6a7c7f2f153153fe02d8285e789011714c363f1c9461288d13674520a9d7bd2139e53425ebc90d3c1ca39ba848b4b1ee66982d2751befe4fff057d84590cae62
║  4a686d4a8d88b7a429eede38292600c218c24581da643de2a77d46981a6fd44887d00f5e1ba402f12e0737bbf24740b4349a8ebcaf59893c239bcbfa676353ef
║  d277517702ca6d3b0fc525d2b1520212a3550498531f04241ed11a76d275d0e0256ef26c54e97881a69382bdef062185c3155560ba9e332c302d8b6b060a5ee6
║  764a58e68fc3763e638310e8c590604d1fcc194368ba5699d5d404bfe485c706b0df7b8ba63e391b47a4b8468032d32b437cf6164e66c8f17781774b7fda0114
║  4a26ca599ef87d1419215794dfa9a256193ebb7b42f8ee5d20ef498b26f5749db9592d66a2ca1ccb42b2a61a09ad511d7e332ceac90b8f88f9801abceda74347
║  8b527264a7b2b6c86ce19d8be172656755d84e98634485532f2f5dd98bd629fb19191e27c2005d5cb9a6b437dbfb03e1f14d7c212e9d1d1472cabd7ec9c7f195
║  cb7c3db374c6736ec1b5932a3133a4012c719ecaadf069365c72c690755ec34f9708c733f87418f378e64fddc11181c0ab00f109d05052368de24b148d760e72
║  8422288ce5b332f5f6caca4cdcb9f4be7834a285a91e096781997fee651e2feceec2b7e3a47238669176047c64035f31fcd2ffb55d898dbc93255c17b313806b
║  620b7bacfca7d2ff8b970235a02825f860fa991f7d66eb20227eeb933a59fda9c979d02be30326d057b1169086c1eb7fa88eda27dcf06e7a44b07a16376263d2
║  b91ec32c44bc9c7a7f399b1f57a392b4abe5eb2e9b1c1bb62492438c942e2689b152a65b5763ccdd844e95ad1a900d210e23fc59e82b2d1c0c25238eea32b31b
║  2f9033122451bb25a3a8675bcf894f1e6bff62711fc5f87f9fb75de5674a029766ebf64ef9b5629fbb86b2273d2fd41a9c827af3ec94377ad1ad16dd5e597593
║  7d01c2f0987ef3946ea4e1a9b89c4cab6de11867b89ca143d59f84bed795c01d6fe9d4937c7d4f1b396f8d30a1623d2b373d245b43a8ec0f317bfb15486433fc
║  c411ddc144a86d4966b7a46c674ba9b10a7e82ee70d7ffa74c63f8a4666c98e595993d60b3a26e43f12c55e0540468a7f607f559487d9236b2343a1d8055f4a8
║  e73667bc368a37cb0f7de7008f7e3d834a9dca71dc0b26ca6a605107443a25bb11394b5a6325f05a3ee5403d0d35b5daff3e1a80e0b8c40e0d130262c48a9d18
║  1aa00dff6ac6b805feb398e396bde99edfc29540c8c833498878192cf751ee7c12fc610dea6a5b2f580133aaadcf12c0eb8df66eb93326038dc68c5a407d690c
║  527d424d0db26f1ad9af89d657d539dfc3197530f7ff532297f74d2e1bbfd09d2627b6c457e529001ca9e41a1438278400247b821c239996e45cb8565fb24c5c
║  0d4f852b2024c7505a7de76b5fa6cb740100923404dbbb89ee73f08773a9fd33bd8a0960ff58e70cc17ca0f693b52aa2ff593e6f81ef2054f02bf6fadeb317c8
║  d50fc561b7955b7342b283d17fea9426394c9777d993f11b8bcc002a08b87d175c904eef1ae0d89a12c748c666d45f58617a9dcad9f141f9495c1a2188d4416f
║  b178f2a2008ad094c92f99ac87b5d65c2a0884128e300b817fb7a4d490cb6d78c9151a41187100d8b744655cb9601e38c971f0d89259e5315669cb7c21d4a7d5
║  a7e2fca839d7a405c56ef4fd55a5294b65ec92756e3d424050fd5173c2937be8532fb740cdd270586e68c9898fae6cd362d934892f1654a7b5c0ff0c61c1a352
║  e03f418ce69fcb3c3a4bea4b39a47f198cb0ba13e0dd6dda45b468d3a763114940192b1841e145b740b3d3aede765988ceb3f5d2cbfa4f93cfa8fe6b7861ae93
║  a6bba1e78cbfc8284eb46f53b77fc946c47bf8d84c8a5fc1b827f751beaf4d76017ea17a0dd7ab6df1ebc26a3aafb935f30a589011f6dde73e340aed409ae173
║  aa7d65cbea49f06e5f74fefb0e61fff8bafc7db461555234aa799c62d803b4941a6eaff7d6d1baae72c27eef6b01958684b390f32a2672f4a66f2d27f1c6833c
║  d9b874982d78f878c7182eb22d3313be20be144d7f7658d5ac05c699278e94bd9536821e4fca965c49ac0028add629ea98df1aae8e56da9d382067a1a9024ae8
║  a6871b5973c4de682f3e0d272d5a6eff4870105d8ce511959bf6aaa5f209472e440c525fff34adab774b8d5ab2644723b6d210f015b35945165803d4c3c8d9d7
║  a85bc7a0262387be53f1222ef47e8dfb87036584dda831c8db86d6a6a17b0b45ab4cb86e9f2315149b518d2df840613fd8785e05015d5750405f6be3665c7da4
║  a10e6bc32be5b568202e72165524a2ccd374a595416ea6339505d78cf7875e5334d2e11037f42f54de26dfb5710ec9f19f08f6f7b5abcc6ed32e2e4686422033
║  c2b824a42dbb75932fb0fa9118553b658d5c2a1f9d6577339245bb87e051c2e9bd7bd1486933471e7992016092adaf7388fb3cae1fd67e21098277b1d84647c6
║  6c1fc644f6dfbb6200f1c8f776224a7bc4ab958ea0ebad5cc738bcb402116c019aa4d6ef13268d5a3e2da8781daadf895980155b950aefeae656b6cfabf8c5ee
║  10ce00c5f1bdb7016761e15f843c39c5e78ad072dc142f745881c279ff52e9084c604bf7e1e88ac6cdeda3bd5fd537a925893fba74efa8f26299ca893a1d4745
║  b87f347875c0294b555bca132ddaa5727d48dcac91fbbd01f1470cf8d55d42cd2b5275844d6787ec2108303a11cccbdcb708c9b3d54e1ced645e52246754bccb
║  fa31af6dd98e9846d6f2e172776c6b373c000983a3b1ffde429da4a6a67202aef91e18442ffb051710b7f8f2db7058503ab04f90af4edbbcf541c85b8dcf3323
║  921db68d795682436d359d3f6d18881f47af344533c90e08eb2b20cd04cd6bbb0ca88790b3bc62fabfebbed0aa0c74852976df14ca2e4a42f395aa866faf0ef0
║  3530eccb50f8399c9a9899e8be606fe252a5bf92a4ee9c5a0f1460f6b0be996b7687d5c2b9a3013c33cf58bb34fdb59e621e0479e94ee4077494968fc07b7793
║  a5776658aa569206eaa60686cd843bea1629349ccfc5769aea88afe416ee3d79e24426e73d6d67d72e8ed6cabb77c34418d2d76cad7b5bad4a43e541e168827d
║  fe7cf56d74ca647a5ad396ad4159d5704864a833d49990018bd65154b968d841559c7e47b4aefaa2a66e937d65dbfb51dcc7033b5be0f96ca0626e6ec98f06a7
║  789c54e4b48f2c8c7c28979ad7f26336dc51c06ed8a3b45e0c0dfacea36b25899f276965b341358da881b91c269bf44c1cadf5706dcd17297276795fb8b3ae2c
║  d6f54745e0108f8b7510f16c93562c090e1f69d9f79b2b18c487c52ce09c6c100362bd6bd6c8fabc391c7b071ea8c1146d852286ebe5106e1ba747b48a9c8fb1
║  ad2a56cc3215a14120bdec4178e0a851357f5729dfe8c88c5005be9ad4bded0c79bccf7b268573661f87f035986b38f932d4266703ba5d86b10a9fe9b3a3bce4
║  f6fe40166803bfbbf1c4d7ae3581170139a59961841fc09b0bf33f98aa7ab889cc730299349276b1de3c7233b967ee3414db5f5150edafc14a374c1f4fc854a3
║  c7f7aa6e8eac02cb7647ee9ba6b02fb8cb9762222b75fb12142bf2894dd799a8d3352779302e0099b510c255243763e8d9169cf0b6a80d6eab27132031978a5f
║  55a776c0c8c1f87ab452164c9ab85b26d6bd87dcf4c1d872ede2173c2b315c83a1921e2a898ed1eafd32873013e627613284d210b9526c02cdc3e3dedbe53b93
║  947706364cc9d51adbdabca4aca9a01c5323f1fd5eba619b41a9b1a0254ba9a8f5f84fc5c84dd56ff634fd6cbe35575f759405b4dc7c4cbce37d266822ab89d8
║  c56db279d24827405e10f4834d31d67dce351fa327dec7de3a7cbabe82d22d9c34d1da20c514a91e7bca957ec896848e9dc9c3d6963a3fe822ec404ea82b0093
║  fff2ac132bdeccc19c7224bec82ef70f44d3d86c81bdb13fc520e8046fbe39ea852af0e67c29b82dd2932c716097364d2bb79e96efe4c20411de9880216dfb69
║  a04a29bf12f6394ea24cf36a69fc0784c2d2f52e9885c4537e776f49d01302d0640706ae3d07a643cc27c24e55e2769fbc1eb6f3b2b23f175529f5ab1bfd6579
║  71b4db38d896fe8304588ae6a01c2996633ceb7bffb42aab1f600a91c49f49c9776075990b83208ead42497196ced7f0fe61187e47769b171f8557c954bc18a3
║  a9441660d5ae6eb98810a991b6ab933465d51d87f50d952fad6f7edd6c1eecef8d454517fdb2582ca4bae410e841cc0d480273f9770b420fb41d7295492e17db
║  09f77434b9e300092693a5e86a7d3457f54bed468e4671394bb76b82e8527f0f1797eae05dcc59b49533ff08b09b42d79ec46b8e526ee9435142fdb214e2e2b0
║  a01b2035716a1082b2fd473bce99f53ab2fe0648beaadee5b638e79f10978245187206b6e40b1c953a3e473d4f4ae2eb876b4c10d4d9774ffad79c611ec0f097
║  4383ba5a4fcc8721121fb4b2713a6bb7d40385a689b4bc175b2458d01c8d79a5d8b48fb6bef1a84b115e77dd7c5691d250fd4bdcb488f9f1060c4e0f8443da37
║  943ad90e96c1814465902561d52312c7305cb3797c045bb0f146c3ca92d996d5c324d113bd9ff5ee60e46739fd66947423f2c180755adbc563c591908d4bcc99
║  1249051253bbe33385f6b87b8acc9dae898cec8a8ef7f9216612e3e079d92fe9843bf6b135b147a4dab540cd4260d20fc3f3c93a9c98a6c9cc2827c3783a1992
║  f29cae2adb5050906507a6feb1f8c530dd5b3d7d2ad5d3f7e1d055ba765b95b29cd235e8523a25ae2deee3c89d52d35113d2835e467e3485af54bcd1c1798199
║  f2adaa8f99a621fc2f2a5e8e0fc617ed975c9f823baad4e830f77c0737dff2e49a32e5699632ed73caa050c210add325194d05929c0883e31e4f385e7e3f31f5
║  ff873a2072007aaebc7256d0769c83170e3f6e45b109195576b2457ba3ab5e72d6a24f0bed25530ae05311728a592c2d462895b152f55110ba7e34d2d00b29fb
║  881f6ca775124acce307ba4eb5b4558a3226a481a60b5753d9272b8a066adf602d1b798aa1f09c5a3207ae588acf5f6c998315115b3a641c01db44bb36182d6f
║  2557bbb7231ad960b91ab1d5806e1b267af716b328e9f33b9f9335cf9f4493d283d1035923a11902bf5b7d0da05bddf50301502ee1ba344e9be9e25525130476
║  a7c955088808ee02735d97cdf3b8c05f4a32e13c36b3c6453dc2f6bf872156cdbbc8b865c305feca96a880dbee3a8f9c1d3bdc0958b940a0ef49031a703899a0
║  49c8d658fdbabbfe15995c3d01bd726c3932a5d5da092326b48da289d9a05aa55ab4c0147c5dbed631fdb01ee3f635c1e9efa5e838ecba107f9f37cdbad9725e
║  e41ba99d2dc6f85a63f3f3ee01a29588d89b3ac179b31617a850dbecdf3dbdd7d320cd9b889e7afebca9c06d4fd3acef9a6d271cc95d4fa88312822159f0014b
║  034480f372246bea8eb7b54e23d97de73c1716a174515ccfd42640e84b399b5d8d87a45d55065a11361f8ccf4341a4fbd862a83aae4dc6589e89fb3764b25db8
║  0f718fe8f70b156f9a9fc4edf44b6d9eb3dd2b2d5a95cdbc09397985e862759cc3205786999ea4b3cafc00000000000000000000000000000000000000000000
║  0000000000000000000000050d1217181d212a
╚═══ 1 ═══╝
*)
