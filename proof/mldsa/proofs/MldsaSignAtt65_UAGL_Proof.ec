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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4b1c73ecb3e84089bad248458e5859baff64b8041b1419c152fa911408ab01fc8f993ddef85899bcaa113a03b9c9693c0b145f8e509eef8f8a2e54152243c003
║
║  0c24baafa0a4d1457bfd053579aca1b9143a4f2bac586b6c335a75e5908a1b832ea21b0a696c41ec46fc0862cf308f69aef70d4386d2d7f83789dafe3d8ebd75
║  13ba6112f557dc4bb9c1289bdeebd2d9bd9fba9fd4713a1a14648423009c9ff7d7a1d201ed55defc0fbdb3609339229e4a7157a492d15bdd8d337db0f9f977eb
║  c0e981a82e5ad0e2802444b49811b9cd4c02d79a627916561fdd25a34dff82626c852e7b9b5dfa4d807dc13d9fe5d74c3a7a307f82eab9de4b258be512d4ab07
║  f987c915972816fc9265e8b23dc1bac9016c3209e80db945a5fceb7db793130d7af7dc1fb0774ecdb48b97edb7c60118a74eb94d72cb37e056eeeeb5adee1457
║  92018f607caa6d1fdd8e1558441d2814eb46a248a6593b38dfee51bb5cf92352ad3c5c9fba7102975f5187eeaf48f5926e8988612ce3e04a6eaaefc99fd9bf13
║  a9907f7b4cc77571ed464f066de7f57adc0d113e21d1ef4e1d9b0faf197b668ea3239923067bca7efc077bd1a61340da67f3bf4dde27cb14186432f9eacc579a
║  4245549da8929a5cc9308be9195bdaee45bdc3399e3c2d39a63c928708e9c9849ad7187d5549c476fc0575d4a21a36bb93323043204482d8c752ee35081af18b
║  5286309bcdb68156d74674763961cc5db905b0cb066d9bf5ec7bd7222fa7473bfb00569ba65a4f1e1970be08550a366d4f3e5b2aa8d52a97eebf8801ffcd07fd
║  4df35c3042146ebd5255b33f641049873e8ae35cbd286080675b2e6602bbe1f6d34bf796db3830d6de57b1698b0a2378d2a2bc171964cf70ed14c96d98cd2224
║  6b83ac36ed6e861eee9c92124793f2a76aade9a9a31913f2f65e53130709d03398ba943817450662216d76829b81dca7dae0426346814cf9b761bae4b3a97248
║  49cfab79d30268a24702263247e1d13afb5f6aa30d060091bbce48b7c8421e387b8e60b9abeb5014a2f47d33b22c948e5bd72ea1ae831ac06d55431a74fb99d6
║  4c02967ffd7835edaf92b823f6e0785045649885e3edbb321d6a876de09b2992d62a4ba0e3ab7d2bb58e7f6e8ba74420ddfaa3a8711f19859207af9fbe5ce839
║  3c477345a74b09dc627c57ab52c1c432cda35bbd9ef4c2d40f4a13d47684b9fb4a12733373a2fa75690ab9b835be8f17d44c69934ddabaac2da9f04162296d4a
║  b5807ba36d877cf63147d7c5328093dd103e6eab8e6b69fcae10e4b2200be2024868e872b54f0cb4cda82f82c51d597bc19a9c6d701c9b66c303c784b787fc0d
║  4c464d39fdc720e3795787ba42cd9321fb19013615e36d85f8ff6de16e42bddb8b7c2b6189ad7456c6cf8105eb390a2d9d4f59fc0a36e23669d476fa1f90a64d
║  4c6748b17b043be1059991617d6efe34b2e60d5b44202a63bfab36ccce8be290910228ae3ea176f00db6b9ab7537209e632814a71b88ac3cc67a9a9de41bfeb1
║  e3352dfe017589940b71d8097803583b1c1e7d5bf547ffb28f73dbcf227669c16be38dd24fe6cd29ce6eeca0bc4bb3e0f66fd280d0199bbdb455acb6e03e8890
║  0553936c5440ffa557770daf747fa1e18eff3a403c212d98492a55a3ee6fe34e7f33d1eec1ac44e15adc99e138999c4c8632aae92291f9ad1feff837160a9472
║  4d7bd69c55f222fc841b4fbc79752899f8c1de47364cc7bb4d53d0aa6a79d8eea1a20640f3d4f446cd7456bd70f027adfc7a1671ddd6423bec29a0010058ddaa
║  0bb3475558fcbd0e0bb4e971a5731dcebc061628fbc98d3492db95cfa36ae3c8f7ac233262905650459798f571ed5ab0cdee9c6e45557e0d628d6603499f1da4
║  e886858d9e9edca33ef45b94386cc48fb94ef63d7a15c4055e1b9a0fe9627bdb4468c6bdb96dfe0b33605191fba412ad5ae9fd8f477ea5bd741898735350786b
║  5845f57fc7383303cd8ade23b75258ea8809b920586345b1a85fac0c9b42d7ee42bb9bca2f87a7e6ccd633c622725d91c0ea42f6b45093592c2f9a93bd3ab950
║  4ef0669c8ae182ba2095778c81e74bd4940f61c39464ba1601f77bb1b9d726fe3df4a808eeb3c734b613dc36535fed749b2b43a231a4432d1e204d570f13f720
║  8e73f699f5f2977ee2805d17acc66c7769cf9daf240a2ffbe9e8eee2d6321c2fceaf7fa1fa13756ecb1cdd0f29c5b1d7ead89597edb7e98fbcc82cb334c7742d
║  2dc7c437d6ebf46db4d8b927fad1372ce45bfe83abb12e864fc18a4e13c2e329c280f62591374175a543ff255500eddeb6785bbe785803e5078764af138fee35
║  e715a3a7d6558e12083be54c5e3f99e014aff748c82ae70a687587704db566e3484eab1b485cc77420929816479f2691ed760e02da58514d6962beb652cbc160
║  e8895300e9b33fd94ffc82b1ad99be0791305ded72c36199e578e3d3d3cf511427519c84fc0c1c9e978610aeb5bc0337dd414d3a5a3c4d42f46e0088cd6284b6
║  fed9df04a784d233da30f90fdebecec30cd5930af87a97b10051dedc39792d442e7d842fbf35708a994d2c707bd5ce77e82f79366591cb591403265920e19d48
║  4b14ac9d23c2f926a550c85f3988c57e6c6e08e417d598f3cadc6b0971974a5df922922e587df7507bbe4de1e930cbc1ee04872e2f498f9e4413f2ecbcfd6432
║  2b84aa86cc631e8706a800f0cd82110d78d17da3f1891acfce28e94ed1af885cc82147ff99e78bad8bb472940cbc2e6d0881d9259d59a2eae427faba4877332c
║  ca85d51541ff4748a545a7e6e51ac45a8267a2a9441af687b44bee89737186ed2e3bf7a20cfa663b02c6dd872ffcc4a06352b9d72a50be10d698f7364eed71f7
║  61ff47039971bd12d67683a5170ae1af5e312f02dd9d5870f9bc61ada8685fdfa2479e91ef0d9e15304c583019db048c79987b39543e109864790e5866944aeb
║  2f36e9b8d858721fde3622d492894394bdcef38dc9adfcad8802c1e1febdaed52cbed7d9a79a341638cbe70d31cd94185475e0c0cd1768ac476c054fbb0c6e24
║  6b038c6ec36094ea5aa769723a9da1965fedb2c66f55d17ed4e5b91c2b23c75aff622ab14165cfb03a196e3c6bd76a455e52467382ec6e0e076a97822504de92
║  57c04eabc01b5883a249ff8724d7c54230ec8d9f371356d0687c45f529deceb364ab116751d9b5cc0cf270a2fde12d41679add21e788eaf7a5e0b128f5efdb5d
║  97adcd4867a786b1f4a6e8948432f8e57410648a960f6b169660aafcc56a9c5f4d01e8d9e2fc46b6729198efe91332244d42cdeed518416c53d9906fc0dea49f
║  779af64ed18c0bc0735e462987b0c505b39a7d6d92a234cf132196882469dd125f2b154782ab95fb9d3c171b6f8fa828a39c94fcddf98a5558ffb34a9e899f02
║  0cb45e16f55dbac00001eb38b4b096743497fadbcd8b48f7fa7efcebdef2163a8d152c6ee306c4235e954c5261420e61842f0bb8430f622d9d39272e0dff770b
║  a518d8b554e13d0026b4e3e183fbf781ee2027141ffdbe5c17740b588354e2c581a0479465f71ca7566d271ecb666d3ad51471e89913011f8d469cb82af25ca7
║  553cfcc7cffbb77895067e4418fb296d414ba89836bfcfabe63fc2504d0c18632d95b750b2198a48ee2e753f291f5b0e825bf95a807fae3a7c15467cf0905654
║  16e524a2688ee4c1081016e03d03fd11915e7b1b467f41bbf9766b60203a8ee3de2ee7c6e36c879b24d167872912247eb059276c2d3b2832996717e58414a59d
║  c54d3cfe1154135411e45f51d908119dadfe0a8bd64390cf7d61ea23ef6bef390024cc19a43ae507b8e3f1c290e5f1980a948c95a2ecb43d723769b9c700f8fa
║  85c1daced77b355968b68aa53bfdfd2f5fc85ebc96486e12adf1e72a2663fe469297ec5d3ab9182d081cb1e459b643bb61193d49969c94f71fd3ffd3ef172917
║  7f21dc58ae8f5002a58330134cc853102de4c8fb0b8a7fae5db65ce32038a7ba55f075731eba34427fa8e905e90aea7e8543d19db6b841d69e80068a5f7dc737
║  0b31c43f1ca8179ea46cf4fb7cf1a64a3605a18534a41d98d8bfd024e0bc2ee0a27399b642db8a7bfc6577870a7b90f3e97866b1de00d44cdde38729b80ac07d
║  fd5f7f83979ca2d8b997af096feec32c79e01b31323120e08b318fdf4ab070b339986927e33a4f9eeb52ed923f36fd423b8783c7749fc16a0958e11090d42218
║  0dabb7c4037bcdca008deaea798d75e85e44ab235e5041c9bdb52fd9782897c5d94f7e212e4fb1728446bee15a64de7cb9ddc8192b146208a906c5e8f45c7397
║  1f8637244794587816c05612032bcbdbd5bc1263a750ef0983619705e19147791c58d59c9f98246a3e3a10bf922048e3310a8f93f0b9308cc0122cc64c9444c5
║  2bd83f67ae9eeceac27a31bcccaeb02282cc3a3c52424ae108479bc5f46258d7bb77bfd4c605e42160da580288d6cf539181d53846734b79f4198e70799491a9
║  27f15df0b77102b6d892cfeba0d0aa6302d80bf7f75a2fb5138daeb0bdcbf5653d3efb102b18ee1157a785a294907e6ed09b8e1d9cc80d96cca430f15236027e
║  abf9ffaf8752c90dc365c84297824b92e7d517eb82503a9173cce0f260917c7b83db7c76d5c87c03215e058172eb4c544225b73a9e81d5ca5e1bde0135349466
║  ec50410060ed504bef36501e1d511e6b019818f0500b6f34a505f8c24113f6ed427c7fe3f0888a896d5a725a23edb38ea49c34cb75e0abeeaba608b60cd1c8ab
║  be176c715bd5611580e248a825ce66ae60602b0dca648265ea9ebf8e3ba901ead2089e3386221b97c8271f3c8956b2d6ff06ef85af5736c12dd11b23145873ec
║  17a7880aa4a6df9442b0952ce678101f6a91a22bc098f8b70d386f38e0032e716c2b207e65f85644f7a842b44c56f79a3686e25ba97d3dac16e7c4e784ce7ee3
║  93f3af14f6834d3aa01a6a26d0303c6223186e88aab2ecee8f8e1fbc3e47adf79da85804c1bf676160523f13d08c0c222f1d688569c7543d9b0447247763b731
║  744c7696197e7214714b793a8549eb053f6cd6c76d766fe9671a3a358c9461f5ba64966df519ba0703aa8f3f3df2aaa6a39c58c14f193d34070800dc4e8e1916
║  aafff4aed54052e2d94fdab2e5626093a249f2269c947e2334deae2b38341cc2fb381ca2f85735d7e01f8a1d9a8e7a16f52a725324a659a925aef2ba6db45592
║  35a3f2d65ce7cd58b8620bcc23c070058644881de9834c40b073cdbbc2fb61dc66cec72010853195e5c8bc32585d14eecdb69f1033c37721466c922d913ad9ac
║  95d7b1be77a4971e37476e648a2223d27f92fbe8630c6b32cb498a9fdf59bfaa5ce536bb143455641948cc73646c3a7e9378344e8ef8c6ce599a4a6ce508a774
║  c48468e795aaf8b24f6b02b9a50a2fd131eb346c37180bd3d53f8419e4621871712be0b39e46abb4190124864e1b686b56b56d8ca36d0d13ba36f7022e52b539
║  e839ff60995198cbafb17f1380d3896ee75b92fdc5583d9b26c9194fd89f870987ffb9a894b887ec96ea90189c1cc18bdb71f79e9614c2988939d9a687ee38aa
║  93e3c5f3506f1030fbb19e6127ad88e1b07ac90bc9b4780d7d01842ec4fa231d5a93c8bdc5b7d37fbefdb1b925a242a8310be3de5d7c65b0250418d992b52689
║  a90caaec96f6db73d621caf170870e0769ad08dc2d91d6711d896cc8d34cc5f0edc1f9523fe87cab4859abf9bf3f071fd16ed29ee4ed62c36d204778f505aed3
║  55cd7064a991601f27b4fe33309eb65b536a9a260830205f54b1ff7dfff93f590f2d24c6dfb32489341cf0d25890ae53469dce2c91b13328bb967fcc3913b361
║  03e6961587e2b51bf5458af7239567af01fd455fa257931d9216d1551b7c5c7719855214a2600517fcb71b1ba9fb391abffa2649ead703b46e07367b99d6c074
║  06c95cadc302794b0e05058e9bda5d51bedfa74f62757485eded4d9fecf266d29f67af50f4de2b82a8135b52f0e8f2945f14301f3e1fec99931ae6820681eaac
║  93f6a3b597c6a036d1c47b9b7ccc89bf7d20b5dee61b5b61e4d6cacde9dc2b6938e9572a2a01dd62a403803792c1bc0c2f59e273ec6df9e83061a4af9717de79
║  19116bab4f36dc44fc6c63fe035c98cfeb2997387b1e5027f1a6ecae4651bb8f0318e354663e373bb224224af447af1136ef0a62b7e521f6c9b5b4a7a323ebd3
║  ad00beeb95239aebda96f745d634b8984763f43fed82a8ecdf4ae4171a8a695eb047e01ad0204916785b0a883306019a3cbdf5bb5a08b514a593045382024232
║  576b7360bd5d8efde19c7e5323083ad06075cdec4319d862ccab1791cb757e40eb193d612335ab60bb7be20a837936fd59b7a8c052212c1df33bbc4dccd7e750
║  1a6523addce60bb4115c365b04e7e35c903d7e53e3c8eb36ebac86eb0dcd7198b1b6b1f62ca3262f8b01e8d3c37029c97b0c4793b31ac8679097b3bcfdc77845
║  1d3de5ee1c2939435b5e8ec4fc121d202d384380c9edf2106c6eacb2fb47c0cdf7ff131b374dbdbfcddae93759627791a6d0e6f11e223a566d9cd3d700000000
║  0000000000000000000000040d171d222b343c
╚═══ 1 ═══╝
*)
