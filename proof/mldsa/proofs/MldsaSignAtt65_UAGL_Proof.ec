(*
UAGL ─ MldsaSignAtt65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* One attempt of the signing function of ML-DSA-65 as a whole.               *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaRound_UAGL_Proof MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaKeyEnc_UAGL_Proof MldsaPackHint_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof MldsaKeygenW_UAGL_Proof MldsaKeygenDbg_UAGL_Proof.
require import MldsaUniform_UAGL_Proof MldsaExpand_UAGL_Proof MldsaChallenge_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof.
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa65Sign_UAGL.
require import MldsaSignSet65_UAGL_Proof MldsaSignTry65_UAGL_Proof MldsaSignTst65_UAGL_Proof MldsaSignEnd65_UAGL_Proof.
from CryptoSpecs require import Keccak1600_Spec.


phoare setA_ph_65 (_sig _sk _rn _mu fp _sp : W64.t) (k : MLDSA65.BytesSK.t) (m0 : global_mem_t) :
  [ S65.setA :
    S65.v_sk = _sk /\ UStack.v_sp = _sp /\ fp = u_sub _sp (W64.of_int 112) /\ Glob.mem = m0 /\ UGhost.safe /\
    sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k
    ==>
    S65.v_fp = fp /\ !S65.b_done /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 30720, 17408)] /\
    vr Glob.mem (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (setA_65 _sig _sk _rn _mu fp _sp k m0).
qed.

phoare setB_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (m0 : global_mem_t) :
  [ S65.setB :
    S65.v_sk = _sk /\ UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
    sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k
    ==>
    UStack.v_sp = fp /\ UGhost.safe /\ frL m0 Glob.mem [(bA_65, 30720); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem bA_65 30 (vA_s_65 k) 0 8380416 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (setB_65 _sig _sk _rn _mu fp k m0).
qed.

phoare setC_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (m0 : global_mem_t) :
  [ S65.setC :
    S65.v_sk = _sk /\ S65.v_rnd = _rn /\ S65.v_mu = _mu /\ UStack.v_sp = fp /\ Glob.mem = m0 /\
        UGhost.safe /\
    sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
    bytes m0 (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\ bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u
    ==>
    S65.v_kappa = W64.zero /\ S65.v_accept = W64.zero /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 107584, 64); (bA_65 + 109248, 128); (bA_65 + 109376, 48);
        (to_uint fp - 1360, 1360); (bA_65 + 107520, 64)] /\
    bytes Glob.mem (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u /\
    bytes Glob.mem (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (setC_65 _sig _sk _rn _mu fp k u r m0).
qed.

phoare i1_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.i1 :
    S65.v_kappa = W64.of_int (n * 5) /\ (0 <= n /\ n * 5 + 5 <= 65536) /\ UStack.v_sp = fp /\
        Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    bytes m0 (bA_65 + 107584) 64 = MLDSA65.Bytes64.to_list (gR_65 k u r)
    ==>
    S65.v_kappa = W64.of_int (n * 5 + 5) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 48128, 5120); (bA_65 + 102400, 5120); (bA_65 + 109376, 8);
        (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i1_65 _sig _sk _rn _mu fp k u r n m0).
qed.

phoare i2_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.i2 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    vr m0 bA_65 30 (vA_s_65 k) 0 8380416 /\
    vr m0 (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB)
    ==>
    UStack.v_sp = fp /\ UGhost.safe /\ frL m0 Glob.mem [(bA_65 + 53248, 6144); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i2_65 _sig _sk _rn _mu fp k u r n m0).
qed.

phoare i3_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.i3 :
    S65.v_sig = _sig /\ UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    bytes m0 (bA_65 + 107520) 64 = MLDSA65.Bytes64.to_list u /\
    vr m0 (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416
    ==>
    S65.v_sig = _sig /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 59392, 6144); (bA_65 + 65536, 6144); (bA_65 + 107648, 768);
        (bA_65 + 108416, 832); (bA_65 + 101376, 1024);
      (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    reps (coefs_at Glob.mem (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i3_65 _sig _sk _rn _mu fp k u r n m0).
qed.

phoare i4_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.i4 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr m0 (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288
    ==>
    S65.v_norm_flag = W64.of_int (b2i (! g1_65 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 71680, 5120); (bA_65 + 109384, 8)] /\
    vr Glob.mem (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i4_65 _sig _sk _rn _mu fp k u r n m0).
qed.

phoare i5_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.i5 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr m0 (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416
    ==>
    S65.v_norm_flag = W64.of_int (b2i (! g2_65 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 76800, 6144); (bA_65 + 95232, 6144); (bA_65 + 59392, 6144);
        (bA_65 + 65536, 6144); (bA_65 + 109392, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i5_65 _sig _sk _rn _mu fp k u r n m0).
qed.

phoare i6_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.i6 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    reps (coefs_at m0 (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB)
    ==>
    S65.v_norm_flag = W64.of_int (b2i (! g3_65 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 82944, 6144); (bA_65 + 109400, 8)] /\
    vr Glob.mem (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i6_65 _sig _sk _rn _mu fp k u r n m0).
qed.

phoare i7_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.i7 :
    S65.v_accept = W64.zero /\ g3_65 k u r n /\ UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    vr m0 (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 /\
    vr m0 (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009
    ==>
    S65.v_accept = W64.of_int (b2i (g4_65 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_65 + 53248, 6144); (bA_65 + 95232, 6144); (bA_65 + 89088, 6144);
        (bA_65 + 109408, 8); (bA_65 + 109416, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i7_65 _sig _sk _rn _mu fp k u r n m0).
qed.

phoare enc_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.enc :
    S65.v_sig = _sig /\ g1_65 k u r n /\ g4_65 k u r n /\ UStack.v_sp = fp /\ Glob.mem = m0 /\
        UGhost.safe /\ sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\
    bytes m0 (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    vr m0 (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
    vr m0 (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1
    ==>
    UStack.v_sp = fp /\ UGhost.safe /\ frL m0 Glob.mem [(to_uint _sig, 3309)] /\ S65.v_ret = W64.zero /\
    bytes Glob.mem (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list (gsig_65 k u r n) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (enc_65 _sig _sk _rn _mu fp k u r n m0).
qed.

(* ------------------------------------------------------------------------- *)
(* one attempt                                                                *)

equiv body_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S65.body ~ Skip.f :
    S65.v_sig{1} = _sig /\ S65.v_kappa{1} = W64.of_int (n * 5) /\ (0 <= n /\ n * 5 + 5 <= 65536) /\
        S65.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\ cinv_65 m0 bA_65 k u r
    ==>
    S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ S65.v_accept{1} = W64.of_int (b2i (gacc_65 k u r n)) /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600); (bA_65 + 109376, 48);
        (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem{1} bA_65 k u r /\ (gacc_65 k u r n =>
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1).
proof.
case @[ambient] (0 <= n /\ n * 5 + 5 <= 65536) => [[hn0 hn1] | hn]; last by exfalso => &1 &2 /#.
case @[ambient] (sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp)) =>
    [hg | hn]; last by exfalso => &1 &2 /#.
have [g0 g1x] := sgeoP_65 _ _ _ _ _ _ hg.
proc.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ S65.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600);
    (bA_65 + 109376, 48); (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem{1} bA_65 k u r /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 48128) 5 (fun j => ntt (lv_65 (gy_65 k u r n) j)) (-(524288 + qB)) (524288 + qB)).
+ call{1} (i1_ph_65 _sig _sk _rn _mu fp k u r n m0).
  auto => &1 &2 [#] -> -> -> -> -> hs h_ci /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_65 _ _ _ _ _ h_ci.
  rewrite hs hn0 hn1 hg h_rp /=.
  move=> mem kap safe sp' [#] -> -> hs2 hf i_yb i_yh /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m0 mem _ _ (frL0 m0 _) hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_65 m0 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply i_yb.
  by apply i_yh.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ S65.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600);
    (bA_65 + 109376, 48); (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem{1} bA_65 k u r /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i2_ph_65 _sig _sk _rn _mu fp k u r n m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_ci h_yb h_yh /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_65 _ _ _ _ _ h_ci.
  rewrite hs hg h_A h_yh /=.
  move=> mem safe sp' [#] -> hs2 hf i_w /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_65 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_yb) => y hy; rewrite /outs /= /#.
  by apply i_w.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ S65.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600);
    (bA_65 + 109376, 48); (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem{1} bA_65 k u r /\
    vr Glob.mem{1} (bA_65 + 102400) 5 (lv_65 (gy_65 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i3_ph_65 _sig _sk _rn _mu fp k u r n m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_ci h_yb h_w /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_65 _ _ _ _ _ h_ci.
  rewrite hs hg h_mu h_w /=.
  move=> mem safe sp' [#] -> hs2 hf i_w i_ct i_ch /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_65 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_yb) => y hy; rewrite /outs /= /#.
  split; first by apply i_w.
  split; first by apply i_ct.
  by apply i_ch.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_norm_flag{1} = W64.of_int (b2i (!g1_65 k u r n)) /\
    S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ S65.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600); (bA_65 + 109376, 48);
    (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem{1} bA_65 k u r /\
    vr Glob.mem{1} (bA_65 + 53248) 6 (kv_65 (gw_65 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i4_ph_65 _sig _sk _rn _mu fp k u r n m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_ci h_yb h_w h_ct h_ch /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_65 _ _ _ _ _ h_ci.
  rewrite hs hg h_ch h_s1 h_yb /=.
  move=> mem flag safe [#] -> hs2 hf i_z /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_65 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_w) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
  split; first by apply (rp_outL m1 mem _ _ _ _ _ hf _ h_ch) => y hy; rewrite /outs /= /#.
  by apply i_z.
case @[ambient] (g1_65 k u r n) => hg1; last first.
+ rcondf{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgF.
  skip => &1 &2 [#] _ _ -> -> -> hs hL h_ci *; rewrite hs (_ : gacc_65 k u r n = false); first by rewrite /gacc_65 hg1.
  by rewrite /b2i /=; split; [apply hL | apply h_ci].
rcondt{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgT.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_norm_flag{1} = W64.of_int (b2i (!g2_65 k u r n)) /\
    S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ S65.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600); (bA_65 + 109376, 48);
    (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem{1} bA_65 k u r /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_65 + 101376)) (ntt (gc_65 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i5_ph_65 _sig _sk _rn _mu fp k u r n m1).
  auto => &1 &2 [#] <- -> _ -> -> -> hs hL h_ci h_w h_ct h_ch h_z /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_65 _ _ _ _ _ h_ci.
  rewrite hs hg h_ch h_s2 h_w /=.
  move=> mem flag safe sp' [#] -> -> hs2 hf i_r /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_65 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
  split; first by apply (rp_outL m1 mem _ _ _ _ _ hf _ h_ch) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_z) => y hy; rewrite /outs /= /#.
  by apply i_r.
case @[ambient] (g2_65 k u r n) => hg2; last first.
+ rcondf{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgF.
  skip => &1 &2 [#] _ _ -> -> -> hs hL h_ci *; rewrite hs (_ : gacc_65 k u r n = false); first by rewrite /gacc_65 hg2.
  by rewrite /b2i /=; split; [apply hL | apply h_ci].
rcondt{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgT.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_norm_flag{1} = W64.of_int (b2i (!g3_65 k u r n)) /\
    S65.v_kappa{1} = W64.of_int (n * 5 + 5) /\ S65.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600); (bA_65 + 109376, 48);
    (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem{1} bA_65 k u r /\
    bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem{1} (bA_65 + 95232) 6 (kv_65 (gr_65 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_65 + 82944) 6 (kv_65 (gt_65 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i6_ph_65 _sig _sk _rn _mu fp k u r n m1).
  auto => &1 &2 [#] <- -> _ -> -> -> hs hL h_ci h_ct h_ch h_z h_r /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_65 _ _ _ _ _ h_ci.
  rewrite hs hg h_ch h_t0 /=.
  move=> mem flag safe [#] -> hs2 hf i_t /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_65 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_z) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_r) => y hy; rewrite /outs /= /#.
  by apply i_t.
case @[ambient] (g3_65 k u r n) => hg3; last first.
+ rcondf{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgF.
  skip => &1 &2 [#] _ _ -> -> -> hs hL h_ci *; rewrite hs (_ : gacc_65 k u r n = false); first by rewrite /gacc_65 hg3.
  by rewrite /b2i /=; split; [apply hL | apply h_ci].
rcondt{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgT.
exists* Glob.mem{1}; elim* => m1; call{1} (i7_ph_65 _sig _sk _rn _mu fp k u r n m1).
auto => &1 &2 [#] <- _ _ -> -> -> hs hL h_ci h_ct h_z h_r h_t /=.
rewrite hs hg hg3 h_r h_t /=.
move=> mem acc safe sp' [#] -> -> hs2 hf i_h /=; rewrite hs2 /=.
have -> : gacc_65 k u r n = g4_65 k u r n by rewrite /gacc_65 hg1 hg2 hg3.
rewrite /=; split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
split; first by apply (cinv_out_65 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
move=> _; split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
by split; [by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_z) => y hy; rewrite /outs /= /# | apply i_h].
qed.

phoare body_ph_65 (_sig _sk _rn _mu fp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S65.body :
    S65.v_sig = _sig /\ S65.v_kappa = W64.of_int (n * 5) /\ (0 <= n /\ n * 5 + 5 <= 65536) /\ S65.v_accept = W64.zero /\
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_65 bA_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint fp) /\ cinv_65 m0 bA_65 k u r
    ==>
    S65.v_kappa = W64.of_int (n * 5 + 5) /\ S65.v_accept = W64.of_int (b2i (gacc_65 k u r n)) /\ UStack.v_sp = fp /\
    UGhost.safe /\ frL m0 Glob.mem [(bA_65 + 48128, 59392); (bA_65 + 107648, 1600); (bA_65 + 109376, 48);
        (to_uint _sig, 48); (to_uint fp - 1360, 1360)] /\
    cinv_65 Glob.mem bA_65 k u r /\ (gacc_65 k u r n =>
    bytes Glob.mem (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
    vr Glob.mem (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (body_65 _sig _sk _rn _mu fp k u r n m0).
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignAtt65_UAGL_Proof.ec ◇
║  kapsam ─ 24821 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5a7acabe7d9bab401716d2fcd0f874b821b7ca3ff70e2028f11d7a18740352b2cd79659b4253142a69a40206e7c3a3cd3940ee62e62ba8789c56ece5e5436c08
║
║  5b9a78bf0c162bb95fedbe6740086c9008dd7bf0cf367d604ca17c5f129dfa10235b13141198d1535f64037b86a59557818a86c2327bccf8298f872ed2a1244f
║  9340c79a340340dd3899164b730ffd9da5ea8d2b15c2c20deeaff6e8b5283cf1674e871b9a79b38764645ea040754ecbc0cc9a9df4545d2f04df2d959dc60d12
║  9324704100fb921f9616bdcdd00593e385ad1a6863aaf8227f0262529c0f17debc1b893b99153d3082005a742390035f8cd0f637282ad8c123d88ef6ec7b3af4
║  ac2af42f97d05552b3a9c51c574f900e0334d3e4a5d6587bc311cd2dd191b357b2ece6249b9b16c95fab1f50a39f64486ac1968fa3bb19fcc56f30177b360822
║  ab26a6c5b447b508cdc7e680ad3a45bb625fe3cef2e3479af48b49da9213970cc8088afc339355146ac6922e6db9664b8151dff0ba2bded0917a5fdbfbb1ac37
║  3ffb567c69f2bf11972a5247bd9f3abf0f114ae5eb0ee467d2562001f44083fef111b25070b000f6e8c2f8d624198e4b116f4b8947ff1de5aa2c78607d045be5
║  35ae14a55b1786a18defdd88f42815303472c4acf2955e7acc51b816a1cce33401ea56995432015d9d8c763df4f9270c91e394f5f89aba9b48ee1fad1a2e98b4
║  3c07f4d93c68e43f051ed157a25de630d50e74ea895561d2146fe31da1a61911c6410bb00432879f4d948f43fb46319a459a4ba655172a2ee0c58b9482794466
║  c8bb5c521e57d3a8372b043a7d4f4d9a4b1fe7277c75db817d3e7e667bb5c10913eabb1b9310b2b9e32a0b01fec15b14123227b5e86cac835626ecec574f9675
║  d95082b1f19581b742a9b30fd735d0d179a25bc361f37845cc30d79295de939a930eca683a50244abc3d9af0628de7b773c7191e7fd17fad19b5d1bae69834d6
║  1348f6354f7438c012456e1590037b1b03dfcb0963c23f36d7cdc76901ca7f422f39a24d9b7aa3d1cf394fa1133667b61f670674d7c3f4656cbb890ea3c14cd7
║  44bf122e1ddfd95c493d3d6028fa0d12d6aa8aed5f7ea63bfb080cebce8a4f58c2dd31d79b5b500cd9898bb8ed6850b6f65df443184fd9a37ab690ed9b2d5068
║  301effbb1809f92bdf83e79b81d7b14f0bd8e59e726891f2e2729ac33ed6f85abaf2ae1911b3da62ba5eb7dc2d06641617e2e51e0111ced7ac3f0b72d0999a98
║  ae93aa0940e36a3e6bd2473457100e812c1dd239f2252e68180bd0dab82ebabc97ff70b6fff07c268e09d61674779fe06a990a872275f915c51e15c0b84e5b5e
║  4d47475a8a015fc13f1d76d2dfe1c5b9e8d184bd60f0a403d160dfe6e2cb5de2d573afa4c3c08bcfe996de5484397fb38dba05923beb88dc334466a90731934c
║  3c6e3641491cdce32ef01183dd20386b57a6ef7f1412afbe1bb0251a3a0280d47d11b52330d9bc6f634ebddbeefde77d1eb60fcae0c887dd3a4dedd3b7d5902b
║  9fe8db4d3b71460d9e572de93600203340a68be5f6b0906b8684a7ff51766a91a1b0e18e9d471971b3bedd26aa342c99f8f9efd961bde669b2b77645477ba3cb
║  fc5a1c4aca9afa2e536b509d92f73df86782fe9288b3dcad680981d65e4c3c9326840163c92b74ca022163d0503a39c68f47bb2bcf002f8acebeec4968d1bc8e
║  80e55381912a5fa4749a02422aa51a57ac64e0e62e086f3c7c8bc1544060b74a1fbbc119260c23d5fd0b46f30dea7ac2b850a2b278e02aadcf82529c68e24092
║  e016af18f707bde7bbbc27cfe7018cde4793719dfe5d07976f1d98c74fea7b78a5005ccdcc5509391279aa9f238813629dd76b305092efa7cfa98d755709e606
║  8d6d9f734779cc5df0789b803f534e0735ffe70d286bb8017746205d5442e2928a4f6b9415415ae1aa7eaa01c1f1a2bba098f36721a22f5af20df7af3adbceb8
║  4009960b38e9c63000011bda11b250716ce96454eb1e47dc01af94ac1053eda2763655c7a1cdcf79a9a6353338b73dacc868f05dd9ccc64ceda8a76613a2ad40
║  e93705b4d8e2f5c90b8c84f8b39b28ae337e86e93c3a1c5646290676be544ae7666d2436f14f9abf304368fcc54f9d270cd1284775bc5dc5525588947fb65206
║  5d6bbcd2a3f50ffd8b5b9efb046a2909cd644ad83373870b9415ac9f5e482af8acc8cb78678d35e1f0de3d8c1b1666e126cc915018651354116ecd44a7671a37
║  07f82b75aab9fbac4a94de55759dcf3c6d66039fa92a9c45c830f886c001f02363e505c5320fb812aab548f96a2f83bdbb9b67f33a583bff67b77e12b917868d
║  82cfbdec67ea3d7582b3be3005cf3a6e4593bf3aa24b4cf76b1e31ae560913fd47e2d81bd7d5bdfde611a905eaec5ca908a1f9e6a28b1b64e072da721d696e46
║  2a50ccacf3f1a0f648c540e30951ca4c6a5b6d211f05064fa3714915fe031408839e5baa57eb35e9621a5fdec11354246ab88795dc2d41c07373262d4d85dcbe
║  4ef1df0e9e3e728d64a9854f7cc400e8006e0471c33452ff1451f4433086c17b2fc267c2c2ed0b2eb9110d0d7a7790b557d036ccf06b167118e7b5bf2e9f9793
║  087b8dca366f8d7a847740976f8c07545d95f773a682f81bd64cea44eb92b00d125af79ccf5a5d222271801ab280bf4603b080fc09e9d112b651bc9b11ec32fa
║  cf0ca7b394bcea05e62d586e50120a377fcc36ae41852b09391449945e1ad2775e9ae466bc7c999e8841da0b9b4002e962841129774cb2c844375dca7068d9c8
║  0d0429c551ed3520c2e39f9d7e4b0e179a5e943f3bec8a8c9338e02d79f927aaafe908eb576de48cc3f2b97bc5b804d0e2bfe51c959b59be9d92937709517de7
║  7d5d85b87f60e67483d62531746fb29cacc844132b71413cbe0aa3db4fcd895bbe1a37f90b833a22e62de32448f5cc601435ce76761da8537e09be1fec3dc94e
║  3f924d709729920da1bde699f15b34761d9556f8308f6c5003e66a008dfe0c949c6366d9ec38a9eb932027b8de419aeaaee6c3f4c21c9adeb9335f1e0fd0173d
║  5e9cdbf5f028e79accdfcef0adf4caec1e1d9e38ccec8c92e1e33175646a7872632a48c8e9763c3d79eb77f25112fcefb396e68d06b1ebcce78f9d59e6f096bc
║  6281e0864f23d48fe0887c6200882f34c1ad0407e1f7ebf02d9638b679f195773cfb45c65efe10c339f1fa0ebd497bfd13649416c69dba5edcb4c02267d2b83f
║  3136f0b0215bde12028a0eb153989d72c873846a7f245d3cde8ce47238dd122b1d0dd066d05bf036aa3c9c5a0eaaaebba006da0ed24640aedf908123ce11e1e4
║  1591d83deadb0a1147afb37404e0466ec82f30431564814c19b2da4d9330fd865602301928297affe881ab34a91313e600d42aa38b1f630e477fde8075fdd76a
║  f4c08cf84600a6310403285802335ad66b8313201ba3868b38cbaeddd09731ac62d7eebe6355f3488d9664def4e4a4c1c62dc7b8db2fae7b76349ed6a32aec19
║  f2066cbed7c6b31628feebc3c41f2de411664c384a2ee6695eaf34076f2751c635912c4fb5641afa414831b3c41914c7cf4812e90fa08a67086285815315d687
║  5e600f1144344926db8140ba6c10cb7f6025ec3d2648af971f056accd2b5a734faad4bd456d83fe4b8111998c25c94e5c4eeca3431f3a36ec1c2f0e29b28bcaa
║  972a3cca6b05f09f410cbb2a73952d7e7d9356b7149991ee09dc7080fef8c3721c6ce6d2258b81cd2f5870f318d7e9db9bf31350944692f565ab097b7f04e2e4
║  7498ef8bd22335612ecc2048695be27cb348017cf03c4466cb219e791eeba8b99052fbff609b0efaf2ae01d8bd8c1372b6747e59f34001647d5da6e296d45364
║  e5049cb5620e784c6eba96f5a4ec5b9364b0b4129125e1a47c44fcfccec3eb8df7bcf3890a0c8ce4145dfd7357e4869bc4fab8025782847f28a3da5edab36a6b
║  5e39e3f5a31744c41b7f3cd8862385134aaeb56d47984f05d9329741c9ad4cd04f218057d18abb41a58fe205032f88d1d2d392f096a76dd0852032df84bcfd50
║  289b64bc5d8405b1369b7cd08be37e348782d861fce772d5eedea17807abf58609aa60a694cbdd35b417d54e7af1bd9978a097c23d79fc9f26c8f0293137492d
║  8b6d4d293fac25ffb79250fce035b9d5a63f647d8467a000cd71c14050cf2966de98f1cf58fab1d1747db8ad933e550b84c97fe621c0a47e60f33f7f91aa5071
║  5ffd8cfe95f4fc89c5cc719065642d43705a5bf6282ff5771f6f48b41ceb04782720a404ed42536844629bdf5f22fa4204e8c7507d4734955c817c3a01e37065
║  0fc8dabf39e9ee841f8fd49a5943181762c3380e3c8e441f78aba0c060ea500d0f9c5681be6ced14ecac249170e0f9a008d5cea1798df9c09464390325fdb628
║  5ae183551c42a9ec6205fea83264f22e309958d7f20cd923417c98afa8396d744deb4d357208e7cf4da2e8d53a173a157d6a2c4127738895d99a95b587044a76
║  6114e43adbe2e4a96774ac11595a8529c651f73b92fdc8c69a7fb543e055c44f58a75d08eda6c736dc838a75e3a35b73372f3750754f1c6db0ee85220ad0f277
║  1b7bf786b53d9bab7f59b1923c3334fc6ca4490b68c356f1fd359f655fa833083e4125e11518732c0e1a7d5e85d71a0f1cb79344df7b5ac180b373ac45e5ffb4
║  9aed527ddab30ae6d6857ef2374c227a587a30f7c64d0b8d8c0342b3d460bd86ab694e010b7095a44d3fb97d045e7db31c9d9e18e1bdff4d1fcd26d657035130
║  7e2db7fe90841069b6bd3c4a29991e7f0b973ec581217ba8fd9799492cf713230bdb49498ef2419f3e379799b748f64508eb911f40ac16883bfa4157c15a6a70
║  6475df087c084d059969f3f1f5bd283d7dfbeb6154cec137d5afe245311032b952a0652ba77d9486fd16d17ff24c3e6eb99dd218520179cee0025451a28c0888
║  f699b08e6f35fdc87940d47206bd599c4f77507009c2fcb35c5882cc7abbc8d68f53cba5dba2e550bcb5b915ed6431296c3897f03d79646ed8e8f6e0f5dd2598
║  5a795d3e95f7c984d46032f5ce582e3767cce84f5e973ccb839cb90eca9c89fae6e2f908240a373547a7fe552ffef0ba9a5617d57f802a1c015e41edbf0baf4a
║  9c7b2709b311687e23654785253fd44ead2191d0f025ac805f370fe15d89b9df875fcb0e865784f410333c04b5c381937af328c9186d20c56b58d4265a78d1fa
║  98de48ab9f24e0837577e6414fde6f3bec2e6a0e1f49bcd54264aaafdcbed910051e8f8874beacc12e86424a2ddcbf60186ad7bf7f1add87714f8da7e7104cb8
║  62a888939a33745b4d580483b151f50f17376f7a12764ca0400990215897459a069e01bcbd91b9485ac66ed0ab8403b32544296e646bd8c5f5e1067d9cf72ef9
║  f09778996881b4fbe492e95e2a00f4689ebfe26e305686d3b9253810a630c94afbbb54afde99ce656dcdb1e7783ea11268d74e65046c40481fb8802f916c6d28
║  b2f47f59faea3e590d5f0e4ef0a3a6dac50cc345b62e0b471edc26151e374e5d2c1cbecf1e5d5bc21198b4689d17d6becf28000de5a2db5726bb102b07d39aac
║  6e1e0aa0ef7f336180a9d41fe54c35b7e0260a7e9b4f12907ecd3b2efef10d37aa4cd650dcada0aa49651814b74fbd6e3e8133ee79f609d32dbf1322026a5f75
║  b719d8e9174386115204d74960f8a8ccdd7f326671bad24abfeea7635704e889dcf8e951a03177dd97a0585e44f5e250521d06df023a30bdf4d4cfb6258f4505
║  81208d959211ebde224b0b30773eb36c2a8ccab2d36a41210f866971a427a3a638d7d3e93202ea2cabfeeece72e409973200c0a426b31708a0f7975b1ca97b38
║  dea1632fc65c9b132682a509f2e13b9a6e3f96c14e233f01560f5f98c3fdeb44770a099b137fa66aed2530d0253d83eecb563efdc053596d9ec0ae846343cfcc
║  7dd692df5edd447d4cf9beaa03f1d5ce7ef64300b44961b43ac3feabce18def604ea08c957eac7e27f49dd24ad3642c2e9571c482641bb534d364072adab8d20
║  a5c985faa7d364d141edd94650228a2e78ab7eeb968f519e740ed93562b35e9b3d82bb50cacb1bab942a62db930843bb1017f145241c2585fc47a0d2afe1dc9d
║  edf6d0e55cfcfa33ba9aa304eb4762dc2d7e706f711534584825a2a3e45eeafdf9c24efc1db63841846419c51bcb2267d23b40af48fb3bf1c0460882d86f8b17
║  1af58738d57c99a78b057033cb1b16d348336fe2e245b8e325f0601ddb63c91b451f5931c9b1fd8d4d3df536dc9efcbb3074963abd7fc7193dac7be85037e77b
║  860f6d8542f75beb97b9e307cc7240d0dea4c175c64ab03723ded5cbc71cd78bc33f2cca100600ecc6eaaec7e7572d14baba502a0b8654605c9dd6884a5e2d21
║  3f86146d8132f6b139ca98f12c8ac4270bc866a96c9d2f960bf1211b49d4e838358435c74f5b8a4cc18af4cfe28ba3638826c6471011c1dd82cf82d974e9108e
║  565fb2bed2e211444a4f77a6c4dbf62388eef2ff49515f92e0e2fd238eacd2e1f7042f3949595cbabc33486293e0fa96b4b80000000000000000000000000000
║  0000000000000000000000060f141b21292f32
╚═══ 1 ═══╝
*)
