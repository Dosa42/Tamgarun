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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  10dcc98d04c2f65dd13f1fe0bbd7c0f32272b7684c03c90a2d5768f5c8bb37f0e45ba5b0f3e0ec2c9d66529e208731552154b38043d60050a77bb90b55a37e0f
║
║  361470e0cc144cd92e991b62912399b57a2d4de3404b00a9952c0e671a421628c93513a8d997ca428b8aad1e8a8603f90d8086c8821df62d9550093e54f3327c
║  5460d978148bd181e9299c737f41fa11d010143cf8d2f1ae88581a1897a60e6708c48792937256e84c19cf5001d283fc126f285e71b3512e87206038677103b3
║  35b584227b48f4460f708e803797be764323e5ed5b21ae76d49b4e89abb85b1edcbcae3523bd34eddf4c5ea030af12303cdc7eae390cedaac6adca1782685f88
║  16dfcc2bb1ab1f0a15fb6a8f7bd5ddf2cda11126e8e4f12ee4725b45e02abe53b91ac9624eea57e5b9e646c27851eb28261ec85706fa59a0b6ee863787b518bf
║  7070c7d11f715e3a982d021bde5e0f168dc3598c4057595c4ffa3c0dd0672480f6c453e47e5aaaafaaf429166ee6723f7fcc34553bd094c521b3ecedbcf0e9e7
║  73f77602a17d68ddbdcd4b51d225b25346bac04b3a24eb29c409a8c0741c12fc3933deff4b8f8daa428e58d7612632dda37cfac28acd2febde0af4cd8b51b660
║  035ed03e7e200f2100d1f97ac9f26adfc1d45bd4ec03afe04d8bb6d8fc0dee8837a6dc79369544a796df9c1fada75bc2493270b89c55e651e81741c83a95c24d
║  007b704c17e3e6107c0f3c3c9fc3498b658e4aadba48751e9b74956e8dbe2c15726bfa99ede2bca344e6102b8b7381ac20ec48c367f8927b0cf90273d97eff19
║  262b2a4ea05d24ab1d04afc55fdae51dac831d714e1bc73072ed2a8fdb6bebfb8bd8f5a8619b6b410c754ed08d11457f677522bd5f82a068ba2080d2e4a1c8af
║  87a965031c14d2d1a80a4d4261ad557df8d47748f120edaf77b86b6ae8cd7c5292cb14f94a3bca780ba2618290dbcc6eba7ef08005be7d69e5dd19940617cf49
║  a44e87c5145e406ec64ecc57dcefacc80c2a7320c761f4c55d39edf4f02107f25307b01b141afe096404343c14023e8c02d117727ea3ee4e7db9f265d6b6abf6
║  1b23e32ec9b50d15432da7eefee99da5c3a6d71e631c8fb5897662fafbfcc85109ef6beb65299fd4cc0b6d88b45d99554c0d3e56298089f900bd89c91c1adb93
║  8cbbb10c354aae1a56de66ff0179906321a85f421acb69e7c5c38ff7592b115fc7d1d23d029b2d89ce2bf23260a1c57ae7b77d0ab286213e3fd27ba86f520318
║  26f273cb02cef774c410c74617415d26559786ce84d4da9ad616dd8bbf7d8198c2cbb28207a6068eb16c204c636ea0b09ce73afe21a9ee3426a7c25a0f2881da
║  f198e4ce844ad628593bfd55e191e4dcc6c1fb77c67af7df8e823dfcbd9671e962e7c261849c3f1fd64e9d7da2c0334ba0045958a58b1be89a4d3c2433ece1cb
║  9ed085321ff36b2d274cf68ff3c36b1f2ec52b2116fbe26ea8b5087cf052b3ed6c7a558a1c103791cca137c0665497cb832b0569e12708884f96a25f16b52303
║  1be6bd3c185e77a7373977209ad625dd5ca166e8193c2d9e8cee49a5dd1c68ddb2a774b997efd1478607dc9f8d0bf78920cc5bbba9ca76da88afc58b5649a467
║  a1d86297aab91a367aa7ba0c47601a7efaeac40ac4c5cbbbd5f487bd34db3480fa8a3071a4880ac4fb0e5e51a007fd3f04b98527911206ff3057cae341488519
║  49c1f27f9e52dc33a2f0e3c9381be045ba199cea6473afea86c92ae77f431caaa4f58c255368b1575896258a9d0aa7ac94c6322a6da06d4d557e8eeb026ddd9f
║  a34317b6833537e3355545d8ce5b400c6e5b69a2684a76e9f36f9ee07b3539c701637f2a446fdc83a8f96aaa1240038944c29e3b3434cdf237d49600d4ed1ca0
║  5114c7a8a56ceb357f0609e37055a0d99cc674a9af636d653007dc51008407c8864aee322b7756691ff2a60921280c00dabac2ab695e56a888c744ce2da655cb
║  9b7d87339dd2a94ecd46df8aea97856bcbc5555b988b43cc20297b2860124a2060d67c20830c0c54fe91fae327686c257d237698f5315fcf5e71d73804c6917b
║  ad7cb0c7c667e7f91252729a968a9bda4f5b2caadc1a17774f745bbfd84794d064f1b3f965c25747f0bb50e652ad08695493dfe912b3d7a5480e5560b78d9691
║  b8af77fe245561d90d2ebc6b6e92cce3f7e86b52edb9605ea6399c1df1698a521349b728a4a5f47d053d64d3fa36ea9c460f6ca5e6013e20e1699cc055c43635
║  f15f569a88ba83623aaac4e5722e77d989febc96676b591c565c5f4e721f36774ed7794c511ae95728040f016e96249117be136ce7282c6c4ea528f53a191820
║  d242a792f75f554365713041275fcef5ac767a80d5a8ee225107fbc01d3614c918e3663a2bfef94f8aee2002a60975c11ce7df204ffca2719a03f6e9af350ef0
║  bc4f7b468f3c496714f8da8f0927b6fee1dbbf3767f08401270c6d1a2cab43fc3cb88f6dd1bbbbded05ad565366f29bdd468834cc24c3b1e4334dfe0cfa958dd
║  2617144357285269e9ce76f04c7ccd27ed39e9ca979dff96bbee5f13aee6c49565a689c7d4d110664ed745c23b9e46f1bed4b51e44ea56eb441a80e423178157
║  ba33969a6de7e08e5fad62d70d899606310f472b016b61313a22d2014ab2e071abdbdc1f8add4ea7339e491e3f63abc7c972bfe8d01e71786ecee848ebc4fa7c
║  eaef86b5f8436206519843e6ed5121869662543b6dd6b762fdd0259651bc5ec3e1894c8cf9dea10d9fa1d073bacbe55d835f542fbbec9570fd31c1ace8aa0f1a
║  08062bfb2f8eca41136a1c666ef670a1889a49eeec82d88d1e5788487449f59a4383f98037e6d296ebc2434a41d846d89bcfe4b92bbf686793a21f6049b33c73
║  a88264ee01c87f6d845ecee481fb72d262afca86f1dee8749b546e5595a4d09be016141d5f4de51167a276b49479b4a7d5da174b0abe68c5cc059bd3576475cf
║  23fe16b5a0316c80f77c16f3a081c9e4803e2e1d1010824e79b79f42b680cd9114342de4da08a4254bcd13579492db310b2367f8dec40f84efee8065d710567e
║  c464afb03bc37cf7edaeeb42932d41991aec34b9fa2d445ffa486d15ea1d4a9fbd145374046cb4b8eb02c53dc4db022a9b303e2ceabdd9ad4924abf08d027421
║  2c4c6d98701254a3ebc809bfc0a4f96bd055eaf2a698e0df1a1332c6131d3942d07b58691e307184e85ab9d6d017a91a993a4bcf4cf2ba3f14500e5fe9f30736
║  d09ec3bef5edc2b0b4806845151b33a12a26d17ac26bbc99c6391e968516156d40ff8fd7c8775e9b091bbb807c2c04b285983bb1c50cc8fe9c3811466f28b0bd
║  f25f12890f8c8190b7a049e96976ddffe0eb670dcebeb2ec0540ff2688437430e44df448fddaeb48ca9c86b5a10487ba50fd4299ec69292e67600b5a8f3836e6
║  05c00e12d1a1e9d58f233ebc718833b0d539c1c39bc228673fcdfe19db1cc38d6216e001ed4737979f9e5db7fb345e739c754c42e3d1048e51338c25afb2efc1
║  c67fe1ad71fb1ad1252f897486526d25f006eeff6c49af1fbc067cfa7c9688fb6e9a03f684ca75374c053578d249cf63e39c69a2c1e376818a24f2bf7e889076
║  4328650fa2bed78c094123ee82a8c16ebddf1f3992dc6af3022c6629e15816068d10bbf31c82ca44762ed302e705b7282796466c02408ebe5b1da0b30871a137
║  d2dfb9a4e2e13057012a8af0ae110c5689af3c36bae5b16c2ea008064273c75737fded99eb843ff32b051543b2c4ba65a2e10611b6cfcc0f501c47cc8bba35d7
║  4ba46da436d87e05f4102bf8ed758057419318ab03c70ede0e1310c74c68c508b4207fa854907af06469e391b8855f50e3744efcd655fe346e6aa3f6356e1895
║  fa011ff80381bf2f060555197ee6fb960bbad992313e231c3c0fd3a79b8dd5562044f084bd6651c67cea3870c8557d30af16086a2e975427db34687064437a12
║  e0d7c9fa715d609561e62170d81420d2c92190c238b1141e1c0130b16d68a8be80329ed6b1b382e0b467048bc9edd34cf9b322b2299fc805abd2feb76f716fe3
║  1a8f74f13af2b9defbad3db201263748890095314456fc2c886a783569aba4b1e037cc8d0336d1428e81e5ee171aec0b8e2e51abce1ee398a6b2bb083de9c710
║  861d107e5c5fb30a202d89aed710fcefca9acf147977c517d51a26fb99922d468fd822e734bd5e8c1d58cf72712eec75996922d56ea1b8b8d67e192065687419
║  e4d1685419746f32b7c6c9fb4a93493cc5c0f1e7fa3d9d1cefeb483568d49c6cebc40727358bc351fb28cac7d43ac772703bde46c8f201e4d24fecb246af9643
║  32763aba6283366f9da9f61ea218ba444ecaaf6087eb17cd2388d7da2896563634fa9c522635e35c42f0b3409582cf2219d1938817ea84e4463b6f9f7c8731b3
║  9e8de840b765c72ef58238c5400ab7a44b69440b2f18737f07dc23b801cf16900419f9ebfb19af6a05e83a164bb55221d3cc5f98d611aba18f5c50e774139047
║  52ec15e501c83fc0b2533dce4a11bb596dff48089f5969cc112f42fbbd646fc68867f3212e4759f34a88066e6b76b04befc0acba66ed6caa886edb6810eec3db
║  bbe001eb33d80cf1ab4a895c608f5bcff26da22c29de62ac5c615588dc5869fe1257d880dbb0fb551aacb2f518caa20b00a011601b33bd7322679c63e6355747
║  4fa4b347e09a42f82a99b814fa86f489a9d1b7529d83aef16f557205ffc65caa3798188009ad35c2b7e80de6fc7e73b018d530e470285868d5d33a28a7c963ad
║  65f46c31e875c21ba9db3ba490b15c527837d01eda45108e6cf66a915d8e7e30b6134f5b161d171b0230a69519407001472bcd882cbbeff943a85bebaeaea973
║  7be642ffe432d5b5d7cef084b4294e8ecc546558ef5b0ec50b0c750073a4b01c87aa5a3e7c1d3b626f8048d969550fca4cca872de257d56b21a6a9b9db519e83
║  6c268fec592651ccb104ea44db8831e1efe8d12fafe01db9494176ca8513cf627b776b2c25b690fca52d6f38a746975f90f5f829bf039f3154f88923abb0c7bd
║  d1648e2e4d3295ed5840d27cbb9d7ff8f0d7120dd396e33f6264ca932092486e3564a3527c9cfbd27d7e66870685303fd974036ac645a1850362625eb8ecf02b
║  a7403f5e4e4e3eb32319a2d82a80dcf30b5421b982873e47c704bf247763a4775d79c9369223c93fa97a9365655d6331aa920c9062a3de5d06b9ff699d48492e
║  7aa71a705771b7a0c32f6fb7ade144bec3ace4de8cdba2b3b88bde37a51c61cb31fc6264ee91936e6d68580583dfb9ac5699c79a5fde34ac96b113da5a58ec06
║  108cd7ff643edb304f59333f0db40de53a77a2c74c8ebdf32717921a4e5db89aa77c040884a1ab6543a6b0ec228686a77a8552adb5a84d919ce66e8a42cfac0e
║  f47414372ceb8eabf20e72a8dc1434f8135a44d3ab2e53056e82b3730971b74faf86e858af6caece50540c883877e558a324dacca4704d87163ebf060cc0e72d
║  6992a58fa6c1548ddfda977491c58876b9c784b04e96bbc97eb12bfe0db3a67d78906f3f877b69de6da51628b18db0d11cdefde63368900e57f41f9dafc3e5ff
║  7f3e22eef79f08d98b65472389c44f194b00c819390458d1f5df1a01903471888cf7da11e58f0f01a02624f8a832a1abd7ef7876fbfba17391860be050c9f38c
║  9db9dd9a55ae77f05d1b65d447643256e9e49d99cc4a88509269bc2d96ec238bfc38ac8eaded7b7b8fbe15a864cb270543bfe6a1a9d047be807b0474f717c2d6
║  33dbf997a0bb014b97f2f4a85e84e7ae8a3d3bfb5f506e90da76421a0d3b2e3166db3be9926ab444f4e18ed14febbd0f5de300261744defe897dda84c0d17163
║  05f2ee978796249be4f15dbfbac6347e2c5e750335834c2b0ccec02f5af536ce0864d56eb047b1b1498cef1e2d9823ad82b1bcc1f465cebf1db2d280ed0365d9
║  b9e6964ca9d4dcc12910f83d0f1d6b000b0fab6d52d6275fdfc50fcb94efe26dfde9ff7171b0a8b2774b7d3c04c582b2021dd8441442a31d90468ffccdda79ee
║  ca08d2bd835b5968156b5d6d1b93b0a2de22f6e57b093e48e34f3dab4e622c8dddd0a9ed6aff57da2cf490c23977d19e660fbb03a15b06ae213563d47165a04b
║  74dee3373bff662b9fc91d54e3713d1e793411dc54fa42e787d36e0ef57b3efbf23ce9d050eb6dae895e6e3c7e32843cfa54a8c92013057ebfb4f051fbc7152c
║  b7a2f2c3bf8c0936d40842b107e002c478e51b6069143ca353bb0e9afefeddd1fa66d4cfd39dfeed017b545c4da085aa656e425338f4ffeb75cf09a7b9aa287b
║  e5b6b0831ce55e2135ae93e1fd652989b292dc12d329de306d00d7b32f5c7d71e0bd4eb08f633be195ba1e711839b48a6fe416a8026ee918afd4a6bd556fc4dc
║  c2c2b289c94034a65af4259b100eb9c53ffc8fcb95690dac8725eb7f592311d9b8e77e9094de02c09b9f7084a542bdcd5cfc2909452218d965632d95ceee6a1f
║  727eaab7d637398589c2cb021232d8e8090e182b474f58c117495fd2e80c164a8a9b9d02354e538ec9cfe1eaee375a609abbc4d0f3fdfe000000000000000000
║  0000000000000000000000050b10181d232d37
╚═══ 1 ═══╝
*)
