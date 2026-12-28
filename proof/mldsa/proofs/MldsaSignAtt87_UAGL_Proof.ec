(*
UAGL ─ MldsaSignAtt87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* One attempt of the signing function of ML-DSA-87 as a whole.               *)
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa87Sign_UAGL.
require import MldsaSignSet87_UAGL_Proof MldsaSignTry87_UAGL_Proof MldsaSignTst87_UAGL_Proof MldsaSignEnd87_UAGL_Proof.
from CryptoSpecs require import Keccak1600_Spec.


phoare setA_ph_87 (_sig _sk _rn fp _sp : W64.t) (k : MLDSA87.BytesSK.t) (m0 : global_mem_t) :
  [ S87.setA :
    S87.v_sk = _sk /\ UStack.v_sp = _sp /\ fp = u_sub _sp (W64.of_int 96) /\ Glob.mem = m0 /\ UGhost.safe /\
    sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k
    ==>
    S87.v_fp = fp /\ UStack.v_sp = fp /\ UGhost.safe /\ frL m0 Glob.mem [(bA_87 + 57344, 23552)] /\
    vr Glob.mem (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (setA_87 _sig _sk _rn fp _sp k m0).
qed.

phoare setB_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (m0 : global_mem_t) :
  [ S87.setB :
    S87.v_sk = _sk /\ UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
    sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k
    ==>
    UStack.v_sp = fp /\ UGhost.safe /\ frL m0 Glob.mem [(bA_87, 57344); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem bA_87 56 (vA_s_87 k) 0 8380416 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (setB_87 _sig _sk _rn fp k m0).
qed.

phoare setC_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  [ S87.setC :
    S87.v_sk = _sk /\ S87.v_rnd = _rn /\ UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
    sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
        bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
    bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\ bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u
    ==>
    S87.v_kappa = W64.zero /\ S87.v_accept = W64.zero /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_87 + 160832, 64); (bA_87 + 163008, 128); (bA_87 + 163840, 48);
        (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    bytes Glob.mem (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (setC_87 _sig _sk _rn fp k u r m0).
qed.

phoare i1_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.i1 :
    S87.v_kappa = W64.of_int (n * 7) /\ (0 <= n /\ n * 7 + 7 <= 65536) /\ UStack.v_sp = fp /\
        Glob.mem = m0 /\ UGhost.safe /\ sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    bytes m0 (bA_87 + 160832) 64 = MLDSA87.Bytes64.to_list (gR_87 k u r)
    ==>
    S87.v_kappa = W64.of_int (n * 7 + 7) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_87 + 80896, 7168); (bA_87 + 153600, 7168); (bA_87 + 163840, 8);
        (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i1_87 _sig _sk _rn fp k u r n m0).
qed.

phoare i2_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.i2 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    vr m0 bA_87 56 (vA_s_87 k) 0 8380416 /\
    vr m0 (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB)
    ==>
    UStack.v_sp = fp /\ UGhost.safe /\ frL m0 Glob.mem [(bA_87 + 88064, 8192); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i2_87 _sig _sk _rn fp k u r n m0).
qed.

phoare i3_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.i3 :
    S87.v_sig = _sig /\ UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    vr m0 (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416
    ==>
    S87.v_sig = _sig /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_87 + 96256, 8192); (bA_87 + 104448, 8192); (bA_87 + 160896, 1024);
        (bA_87 + 161920, 1088); (bA_87 + 152576, 1024);
      (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    reps (coefs_at Glob.mem (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i3_87 _sig _sk _rn fp k u r n m0).
qed.

phoare i4_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.i4 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    reps (coefs_at m0 (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr m0 (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288
    ==>
    S87.v_norm_flag = W64.of_int (b2i (! g1_87 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_87 + 112640, 7168); (bA_87 + 163848, 8)] /\
    vr Glob.mem (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i4_87 _sig _sk _rn fp k u r n m0).
qed.

phoare i5_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.i5 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    reps (coefs_at m0 (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr m0 (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416
    ==>
    S87.v_norm_flag = W64.of_int (b2i (! g2_87 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_87 + 119808, 8192); (bA_87 + 144384, 8192); (bA_87 + 96256, 8192);
        (bA_87 + 104448, 8192); (bA_87 + 163856, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i5_87 _sig _sk _rn fp k u r n m0).
qed.

phoare i6_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.i6 :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    reps (coefs_at m0 (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr m0 (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB)
    ==>
    S87.v_norm_flag = W64.of_int (b2i (! g3_87 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_87 + 128000, 8192); (bA_87 + 163864, 8)] /\
    vr Glob.mem (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-6283009) 6283009 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i6_87 _sig _sk _rn fp k u r n m0).
qed.

phoare i7_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.i7 :
    S87.v_accept = W64.zero /\ g3_87 k u r n /\ UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    vr m0 (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416 /\
    vr m0 (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-6283009) 6283009
    ==>
    S87.v_accept = W64.of_int (b2i (g4_87 k u r n)) /\ UStack.v_sp = fp /\ UGhost.safe /\
        frL m0 Glob.mem [(bA_87 + 88064, 8192); (bA_87 + 144384, 8192); (bA_87 + 136192, 8192);
        (bA_87 + 163872, 8); (bA_87 + 163880, 8); (to_uint fp - 1360, 1360)] /\
    vr Glob.mem (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1 ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (i7_87 _sig _sk _rn fp k u r n m0).
qed.

phoare enc_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.enc :
    S87.v_sig = _sig /\ g1_87 k u r n /\ g4_87 k u r n /\ UStack.v_sp = fp /\ Glob.mem = m0 /\
        UGhost.safe /\ sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\
    bytes m0 (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    vr m0 (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009 /\
    vr m0 (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1
    ==>
    UStack.v_sp = fp /\ UGhost.safe /\ frL m0 Glob.mem [(to_uint _sig, 4627)] /\
    bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list (gsig_87 k u r n) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (enc_87 _sig _sk _rn fp k u r n m0).
qed.

phoare wipe_ph_87 (_sig _sk _rn fp : W64.t) (m0 : global_mem_t) :
  [ S87.wipe :
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)
    ==>
    UStack.v_sp = fp /\ UGhost.safe /\ forall x, Glob.mem.[x] = if wreg bA_87 x then W8.zero else m0.[x] ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (wipe_87 _sig _sk _rn fp m0).
qed.

(* ------------------------------------------------------------------------- *)
(* one attempt                                                                *)

equiv body_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  S87.body ~ Skip.f :
    S87.v_sig{1} = _sig /\ S87.v_kappa{1} = W64.of_int (n * 7) /\ (0 <= n /\ n * 7 + 7 <= 65536) /\
        S87.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\ cinv_87 m0 bA_87 k u r
    ==>
    S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ S87.v_accept{1} = W64.of_int (b2i (gacc_87 k u r n)) /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112); (bA_87 + 163840, 48);
        (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem{1} bA_87 k u r /\ (gacc_87 k u r n =>
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1).
proof.
case @[ambient] (0 <= n /\ n * 7 + 7 <= 65536) => [[hn0 hn1] | hn]; last by exfalso => &1 &2 /#.
case @[ambient] (sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp)) =>
    [hg | hn]; last by exfalso => &1 &2 /#.
have [g0 g1x] := sgeoP_87 _ _ _ _ _ hg.
proc.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ S87.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112);
    (bA_87 + 163840, 48); (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem{1} bA_87 k u r /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_87 + 80896) 7 (fun j => ntt (lv_87 (gy_87 k u r n) j)) (-(524288 + qB)) (524288 + qB)).
+ call{1} (i1_ph_87 _sig _sk _rn fp k u r n m0).
  auto => &1 &2 [#] -> -> -> -> -> hs h_ci /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_87 _ _ _ _ _ h_ci.
  rewrite hs hn0 hn1 hg h_rp /=.
  move=> mem kap safe sp' [#] -> -> hs2 hf i_yb i_yh /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m0 mem _ _ (frL0 m0 _) hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_87 m0 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply i_yb.
  by apply i_yh.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ S87.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112);
    (bA_87 + 163840, 48); (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem{1} bA_87 k u r /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i2_ph_87 _sig _sk _rn fp k u r n m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_ci h_yb h_yh /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_87 _ _ _ _ _ h_ci.
  rewrite hs hg h_A h_yh /=.
  move=> mem safe sp' [#] -> hs2 hf i_w /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_87 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_yb) => y hy; rewrite /outs /= /#.
  by apply i_w.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ S87.v_accept{1} = W64.zero /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112);
    (bA_87 + 163840, 48); (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem{1} bA_87 k u r /\
    vr Glob.mem{1} (bA_87 + 153600) 7 (lv_87 (gy_87 k u r n)) (-524288) 524288 /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i3_ph_87 _sig _sk _rn fp k u r n m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_ci h_yb h_w /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_87 _ _ _ _ _ h_ci.
  rewrite hs hg h_mu h_w /=.
  move=> mem safe sp' [#] -> hs2 hf i_w i_ct i_ch /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_87 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_yb) => y hy; rewrite /outs /= /#.
  split; first by apply i_w.
  split; first by apply i_ct.
  by apply i_ch.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_norm_flag{1} = W64.of_int (b2i (!g1_87 k u r n)) /\
    S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ S87.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112); (bA_87 + 163840, 48);
    (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem{1} bA_87 k u r /\
    vr Glob.mem{1} (bA_87 + 88064) 8 (kv_87 (gw_87 k u r n)) 0 8380416 /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i4_ph_87 _sig _sk _rn fp k u r n m1).
  auto => &1 &2 [#] <- -> -> -> -> hs hL h_ci h_yb h_w h_ct h_ch /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_87 _ _ _ _ _ h_ci.
  rewrite hs hg h_ch h_s1 h_yb /=.
  move=> mem flag safe [#] -> hs2 hf i_z /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_87 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_w) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
  split; first by apply (rp_outL m1 mem _ _ _ _ _ hf _ h_ch) => y hy; rewrite /outs /= /#.
  by apply i_z.
case @[ambient] (g1_87 k u r n) => hg1; last first.
+ rcondf{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgF.
  skip => &1 &2 [#] _ _ -> -> -> hs hL h_ci *; rewrite hs (_ : gacc_87 k u r n = false); first by rewrite /gacc_87 hg1.
  by rewrite /b2i /=; split; [apply hL | apply h_ci].
rcondt{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgT.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_norm_flag{1} = W64.of_int (b2i (!g2_87 k u r n)) /\
    S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ S87.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112); (bA_87 + 163840, 48);
    (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem{1} bA_87 k u r /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    reps (coefs_at Glob.mem{1} (bA_87 + 152576)) (ntt (gc_87 k u r n)) (-(1 + qB)) (1 + qB) /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i5_ph_87 _sig _sk _rn fp k u r n m1).
  auto => &1 &2 [#] <- -> _ -> -> -> hs hL h_ci h_w h_ct h_ch h_z /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_87 _ _ _ _ _ h_ci.
  rewrite hs hg h_ch h_s2 h_w /=.
  move=> mem flag safe sp' [#] -> -> hs2 hf i_r /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_87 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
  split; first by apply (rp_outL m1 mem _ _ _ _ _ hf _ h_ch) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_z) => y hy; rewrite /outs /= /#.
  by apply i_r.
case @[ambient] (g2_87 k u r n) => hg2; last first.
+ rcondf{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgF.
  skip => &1 &2 [#] _ _ -> -> -> hs hL h_ci *; rewrite hs (_ : gacc_87 k u r n = false); first by rewrite /gacc_87 hg2.
  by rewrite /b2i /=; split; [apply hL | apply h_ci].
rcondt{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgT.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_norm_flag{1} = W64.of_int (b2i (!g3_87 k u r n)) /\
    S87.v_kappa{1} = W64.of_int (n * 7 + 7) /\ S87.v_accept{1} = W64.zero /\ UStack.v_sp{1} = fp /\
    UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112); (bA_87 + 163840, 48);
    (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem{1} bA_87 k u r /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem{1} (bA_87 + 144384) 8 (kv_87 (gr_87 k u r n)) 0 8380416 /\
    vr Glob.mem{1} (bA_87 + 128000) 8 (kv_87 (gt_87 k u r n)) (-6283009) 6283009).
+ exists* Glob.mem{1}; elim* => m1; call{1} (i6_ph_87 _sig _sk _rn fp k u r n m1).
  auto => &1 &2 [#] <- -> _ -> -> -> hs hL h_ci h_ct h_ch h_z h_r /=.
  have [h_A [h_s1 [h_s2 [h_t0 [h_mu h_rp]]]]] := cinvP_87 _ _ _ _ _ h_ci.
  rewrite hs hg h_ch h_t0 /=.
  move=> mem flag safe [#] -> hs2 hf i_t /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (cinv_out_87 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_z) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_r) => y hy; rewrite /outs /= /#.
  by apply i_t.
case @[ambient] (g3_87 k u r n) => hg3; last first.
+ rcondf{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgF.
  skip => &1 &2 [#] _ _ -> -> -> hs hL h_ci *; rewrite hs (_ : gacc_87 k u r n = false); first by rewrite /gacc_87 hg3.
  by rewrite /b2i /=; split; [apply hL | apply h_ci].
rcondt{1} 1; first by move=> &m0; auto => &hr [#] _ -> *; apply flgT.
exists* Glob.mem{1}; elim* => m1; call{1} (i7_ph_87 _sig _sk _rn fp k u r n m1).
auto => &1 &2 [#] <- _ _ -> -> -> hs hL h_ci h_ct h_z h_r h_t /=.
rewrite hs hg hg3 h_r h_t /=.
move=> mem acc safe sp' [#] -> -> hs2 hf i_h /=; rewrite hs2 /=.
have -> : gacc_87 k u r n = g4_87 k u r n by rewrite /gacc_87 hg1 hg2 hg3.
rewrite /=; split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
split; first by apply (cinv_out_87 m1 mem _ _ _ _ _ h_ci hf) => y hy; rewrite /outs /= /#.
move=> _; split; first by apply (by_outL m1 mem _ _ _ _ hf _ h_ct) => y hy; rewrite /outs /= /#.
by split; [by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h_z) => y hy; rewrite /outs /= /# | apply i_h].
qed.

phoare body_ph_87 (_sig _sk _rn fp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (n : int) (m0 : global_mem_t) :
  [ S87.body :
    S87.v_sig = _sig /\ S87.v_kappa = W64.of_int (n * 7) /\ (0 <= n /\ n * 7 + 7 <= 65536) /\ S87.v_accept = W64.zero /\
    UStack.v_sp = fp /\ Glob.mem = m0 /\ UGhost.safe /\
        sgeo_87 bA_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint fp) /\ cinv_87 m0 bA_87 k u r
    ==>
    S87.v_kappa = W64.of_int (n * 7 + 7) /\ S87.v_accept = W64.of_int (b2i (gacc_87 k u r n)) /\ UStack.v_sp = fp /\
    UGhost.safe /\ frL m0 Glob.mem [(bA_87 + 80896, 79872); (bA_87 + 160896, 2112); (bA_87 + 163840, 48);
        (to_uint _sig, 64); (to_uint fp - 1360, 1360)] /\
    cinv_87 Glob.mem bA_87 k u r /\ (gacc_87 k u r n =>
    bytes Glob.mem (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r n) /\
    vr Glob.mem (bA_87 + 112640) 7 (lv_87 (gz_87 k u r n)) (-6283009) 6283009 /\
    vr Glob.mem (bA_87 + 136192) 8 (kv_87 (gh_87 k u r n)) 0 1) ] = 1%r.
proof.
bypr => &m0 h; have <- : Pr[Skip.f() @ &m0 : true] = 1%r by byphoare => //; proc; auto.
by byequiv (body_87 _sig _sk _rn fp k u r n m0).
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignAtt87_UAGL_Proof.ec ◇
║  kapsam ─ 24893 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  46330c5eb8cb1f4fec3f8eb2fa8b3ee5ff0e8a0d590476be8dbe9c7b5be30a0132e40d96b90645b9333c652dce188dbfbed7572d8d227d98bf870bfd911dd003
║
║  a40f6735612465a26223a7b564d58f92d9c2f3f9ea6a35ceab580ac22ac9063afa88d0cbaf515ef8e9011bcf16209329ec457716d38dbe5e130450027b3db11d
║  895b1d6a0e91c3b056617c07edc94bc630f7ec613d795393a7a21afaa7a1cce3334039ae91e5a3638210452e215edf13f9fbd2f5866916a81ea5ee9f35bd5c49
║  28d828ef30182749f9484c3feb0fc94df6d82109b260128089419643b1e8bb9c208d7e673991a7a93f12ffc0d8b79821df50be18cf1c584fe61c2cade6e8e848
║  630529daff4b5c7c02548d00e99c24b60cd045c7310718d8fb376643ad53676550fe2501f073b9b4df1dd68c5551614a70a33c4a0a7ab658205d89fb9f6a7d9e
║  4fe60cc0d6e4ed57f3cedef5b003339320790d3c9a4c6181376bd9b1b463c692453e76068dcbd9c3087fbf30686053942ed24a477de90ad8c5b55c6f142e6f7c
║  9639e2a69d8bb7d4145c321cc85c879d250b52a281fb6db2ddb38c7b921ce69147d03e3141e1a8592e762504d4739c7f6edfbf792f6c55c4fcf0fe2261eed867
║  5cdd9b836f3d3a779f94609e7d7387db83030d5196e799d7a2b6cd58b92a49decbbaf1798b596b73cd8e0d1c41f45b4df1a3d48f6d835efbba859603d0c081e9
║  3ce5bb40d3decd170c4f8ce06fcd19c0255c5149f15ebf08cc96869f48f622f650c017a361fd816db2b42bdb937382f9723c3b80bc6e43f83448d49feaed317c
║  df426cea18916638e849ca4bb0398e50a12fdcfc1089853f5acadf9555d1d7bec609b34bbdd541208a4ba16e16964026da4a422fe6c002578c2d8f038f920b57
║  7579092223ddd370e29827b609906ecccda875eb3d9bdb0a2d8851a2bdc0bfa632c1b23e16927f7890965c7fdb2b1425f2ecc899e742630ad169cb1300397018
║  a2f2da30686af8126d133f785abf32e16de7629000ad0ffe823ab5dbebd4cbe2c3ee5102421496cee73554b06064c0a3bfc2c268179662c1da5bc1a554c38b1e
║  41e12005ef244423f6094b2674c32ae3251bc1406bdb3888994b71cb3cac5b7f6b7186fb3f4adce9d0ce1be7178eda9c15e7c334d99bf56c15ab2e8a82cc142c
║  1038efcb1c179ecacda0cd983728eb8916ca0bb879418efb88f48ce21ff9beb05f72ca0581b225ea03553885077a7235a398dfad4a5ed528cd8a14af8d97a0a5
║  fd9e232810b1dd14c58084722aface920df95908362a2c7a40f14fb3f54826893226bccfe101120d7310b1a6b459e839e40abbce8fc241ac5ed0ba43b6300444
║  e055e4437719ffd782a0457fd8d922a78ec5f42b0e0b85d51def3f7844cfd00663b3c402fdb37bcceec1713b34683cb3950fcdefeb3a2b1881a9c4ee7ab0792c
║  1c24e9e9ff58125daedbd015f236431bd5175f8a1e668c2f81bf24ed3a98ff146fc7e49b253e34e217a959326ca6259b92efd0978b0b19771a33e19b167ae0a9
║  13b4246744c794f484c4a59ba693cbed3540be580eb889450ecef4ce9ccbd01d23493f5ae6254ec26164b6d25922121c69202c7483578322c33e87fa7c930ecf
║  ef8451b426cf339ee19762598bc0f193e59165b36835ce5fcca7d78b2bfe6c6981f8abfb4cdf03fd7dddfcc7de36fe1bcaceae9cdc6ad40b7db8ea6a45fb66c8
║  7ff704133997ab195dee49695fc652d200c1641cf72500150ea9a1c6f97c29169e3c6a613ac5a647aa1bd1cb6bb5ebce63b8aa9062a482df59e61b91f54c8a55
║  a89b710596cc0fe2926e8e55bd2a5a529b29ef2de26ed34f4239c59095bf8520658bfbeae8ce9e836bd94302ae18ffd2a4103e8dd98c81b36314218e3f417515
║  e1fc9039533cacd5e199676da8ce21cec1c070b25e5f44729178982548817c3b34289e3aa21f20c4dfb7f9b8029de39a70c79cf62430b5ffe0f5058634090113
║  8e9a23ce38d5eaed95e67e4974b50637f8e7d0aa3acd753fceeb402c4f1c55fa1c20e747ac065019e2ab3753f4a3518ba64f4599fcce70953b3132bd636d02ff
║  8661cc718f8c667c7d9ca9099d2a335bfd92f12fe7a2348eab82be4ca5d288de8e982d8aa1429df29ff2aa36a67a5564dea25329926028e2730c7a6908bf716b
║  23e3b44c8aee7d37c00e3150c066bcb045f0f713e41d59f25508859782d39a164938869385cfbb49869d614e90151f6f69b5f53663ed276ea16be29ba8454f13
║  e95e31d18cd497f9550eac477dd2f7c7069ab5644db881b1559b56ec40bb3cfbbc694fa92d66c366fc4fa901aa3941299067324724163d0255dea91fe95ca4e5
║  f6f373940b933f8862ed832acb5d6895ecbbfcead761792cee75c8f2b4b7f7bea927979677adbf220ec4a8733a013cb501f9301be9f027625b70492eb3cc76cb
║  653486c360121944809b81b419598d1db40b582e43642f32d31f1baf32642fe5aac94d162207abe2fc1adc65855f609e6b418a1a92314046f7dd6f65a7394acb
║  46d34c21546ea43b08f0b429c95c135efe8089c7b8dabae29e6be54b7d7f7084e87211bad08fd988ca617df1af9068051c2c8e4b3ffd27e12a5d6d3f97b97eed
║  eb6780cd5fbc489989a7a8ca799eedaa5f72e6dd659129195b71410379d06a1d7b4a5995e998765b04503990f2ebc652292db62cc7a5a1f320cbba9f873b5fef
║  bcf1516dc277e9471742b20204e49ebd850ae3b641546b6ab80af53ff697985dcb84535d2684c1d93eca36e8fc50eb078818f52f7d7c1c9378d798ce63008c04
║  c98c7b9893a5b35b1830171459ba941174235e0bb92831478a64807770d148c82fa701f1244d411f97167004160d2059b7ae62f3656c698360e3c88563a72f07
║  ee716e5bcae9c8510e9e5764baea664763d183e7d0ad114c6d1406c2cd9954d579e71d5cab13c851eaeba1b67f169fb85304a055872960a499017a45c94f87a5
║  5fcbc4ea67d750eaef01aa6399075e6c6a47f47147dce5240ae0170d2722a59cbe5326a47a63502c33d24dd4606806263879212430da8260a2ee43b50cd9e71b
║  6d5240fbc1f8a5f3877174a11359991da5a552dbf8d466dff74ca3ebd17b72de5c8b6b45dd06bb0bda0252b781bab3661fa42b781fa0429372ae6fcb8eae7b78
║  3f2a5dca6f2ed5e2c4e077bc49838101133416bf8b6179d5ec3c8ee4d023d331deddd5c345064c9d4c7a16cec35b8dac95ee1220a853e2b07886115fa9d384b5
║  0db4e2f42685ff92131f4dde920c506cbd0c932d921335fc377c8abff8b2be00b5a53fddeee0d4e4ced8c41711db70091c6ab234db56ed5dedfcafbabc3bc0af
║  7f9e014b966784932378e4e43812fe41dcc269bc35b6e184717d04ffc375dbd68c3adabf30757442c943625ab8932e682d750413400067afd12bf56bd1bb9f13
║  6959b47743b0701e0b90465c3cdde37feccc52410d1894db3b0ee7d98c6e0a5e70bba4b3fdcb8da01eaf3d92bd5649467d6c7eaaa790c57c6c96fe115a5a2995
║  47efe1f0a1d6ffe7b9b65d481261a98e94c6caa5bc7414b513019dbcf13c5b58c2e0bf488f66d1ccbf236d87aacf6c4cbd29bd8dd011864c9a07a3f557e0139e
║  fa3e4e9b71b4146f82e8bc9954f970dc44fb6720790e1a98c9e30aa31cedba126aa2197df6c14fa4ce5b50be8536d94d7a56bec46a954e2a49967b79e7f7c1b4
║  a29f7747281240e7349f2dddfe24a54d25a7ee34e3dda3f8c3ae12aaa0b90ed2ad079fa9c5301674c5bf0057c85f0f2a195f9ff0794517b1286cea7289990763
║  c9268481c141b4588fa4554004a2f1a821c3eb0b76b4f84f4b44c9bf2288078adad383726b76ea88a197b811fe8290c7a0a9a51069015a9afaf5ea0c67707063
║  9c81e4b82057cd63ac3d74e5951130dfb9e1caab9427932bbef6c1d9dff92236810430081786ecbedcfc931ad6075095c8be6451497f5182acb0fae436d282d3
║  48a5cf5610a7faf70b705669b6c471b688a1705d39e40a3d237a8adb6efd97f3ce1a749e3af4c9df2a91d31f6f2d6a62f1aada4d79dc2cdd516cd97fe27c11c1
║  987e881a481bcab0bc1665ea905a239fad8b51da6f5316480e1c4ad518f35d28fb41ff5d5c8f74e4190c65a4f781038a36027bea7169479333acb188d9a0e95f
║  deac859b4dbd9aa0028fad372e4a99f6feee2b4181a17631b858f5699ca2f277e706f49b4df82b9b9908c490b016d5364f391556777e7dcb46d37593abd2cd07
║  d99c2f5824a87f55b0c5899c5be35e5a93f86586ccecf20cdebd1a4b35bde19b63f129276b6c77b75b19ff9bcffe1b685646837c7ee28cbd0188e31ece36417d
║  b80986cbd872c39f99a0e67d93efe51b784e2c2577436d68872f09a8fed7c79f7f733c0d92fdaa9c0c1f3b55a2bca144689a4f42220bf7fbaf8557fd15cb9b56
║  0859ade8a41ce24c7d3dd2781f83ad473068cd8672cbd1bf68edc5698627de096c58c7c81e0db28f5971ad54f30a06a143e8d45730937b363536740a8a2cc4cc
║  e0ec2070c62f17a6f78941c416002a90569aa7d7ed80ec794856565d89c5d185a7fc2e6d1b804c90f5f54df93514c586cf8a7c2828952a814e97a025a9a59579
║  731b0ac76b7c70e92988096edf7f31eb5b8e70e8a0b582999bf27ecadf09ac55dfaf494c1d2a14c3f79cfec462c142c9db0dce2ef2e6209bb0dff3974d145a53
║  fd747cb6def1bf7176ba12d8313f57c652c40c6c34fd55383c3bf77eb89c6dc2e29dd8d417a385950691c7ca78ccd31ab7ea39a4505b4956ba8647563dd80a39
║  ba23702d08990a30c7dad945d1162227025406543473dda5dd62a911521462f48a99d4a3a52dbde51274647644d9e04bb6e44eed33049e59b27ff205c7288e15
║  dda73b5ebc2690608f9384f0c229e93e6118f75bdbfe4982cb0ad5c4bde407f6d74fa7da74c7169e008187fea4183491780f0b8fcc57055a4fc5dc507daa58ad
║  9f0ab2a080284776b4c1ee57387876d902dd735cb40125f0cb3aba019649e6387072f70da4666dac2fbf3e8f2425f13f0860dd67644ca72de69e8ca5d9014a02
║  65d92732bcc2e02b08a47431c20322edce392b7e20e38fcbd3736d3afa5c0ded1814c21b4ac5005522653942382b5ac0af1949ab0de318e50124e68077c3b862
║  ec72d8bb2a011764896cc1a5af3579a495218b77fb1fa5a6916e7b5499223063840f0075598e700952b6a127b7510193a7566d195b110a34e9973ed5b8ee7fe3
║  fbb7e51f9cc269ca132b589b17a37b92edab2ae937da2034b2258e1999779642b1cfa3295d7f67f0df3e8e1d36ee12f12435b7485aa572d2fcd4f77038df39a0
║  28c833623274e33b19014428a80e4b90b145992cf071c1b1d6f1e02932f3c0ff30d043e234055be8c608eaa447726ec9958cfff90ee2b54cf2eb4647f2840efb
║  6ae367b7516da38ff7093e90af06e62bd96c6c63718c58939b603ed339d0e9a5ca99182d2b8d99b53370f0d7143afc20a6b2f6409f0bd3c4b2e15f9ef716661f
║  19f2383ae5c7d3b95239586e13f9a62b8c5b9c3064d6c2d48be0efdbffdbade7b3fbc95e9978c141c97a6c51c8e10e91a3177378654933be570275b3cf2fbabb
║  a65e7346edbcdc12a738ab70e1f15df285a852953b093421850de8f1617413e3a4373a07ede148eebf77cf45aec3e65a9c8c1a198152c205e14a38fe34f9de71
║  f6891e234fdf2efa1a2e99ec7a7888985e9daeee84ea21611afc80c0ac44444a8c095ac90d0cb09d5e271bc80323d843398214236fb18eeaaf246bdb67c67af6
║  641c00a32d8e18a510f8861cf0e36b945e3a6016fa3b0272c4df75d65163f0e929c87811e2ee1ebc22297528a4c1f62b8ef71fb2bff78465527af9cae2f088a4
║  17266726fbe3ef15d6b93f3b071988fdb3e318edabf89e6c132142c0887405dc6d93fd68fc10703d7908850bca9f273556a4e82df6e2ba49df1c6ddc54641063
║  8b43db9439e653582efa7689a700a0e077fab5405b0f677d301681e13788c328dfa4e5b559f793c16d96407bf439b4b903a13b7776226e24239361e6a8ad3111
║  7bab1e6ebe4acd52ec62753f853829918ffa87776701dcb3aa52d0b150e220b347b7fff18da38d50d8d601d5e0ae47e63199e382d2992c25434aa36c7dcf7ab3
║  c684a8889a78e8e945907f36322a87d484327f31782b0f610274e6cc039f8961cd4241df0a408d1a855963a0c5d495b691f0448fef407c538f656d84867f4e92
║  3b5f4fbd70fb577f9d422eb58e3eae6a28ae8eb538b31452cba3577d0103d219de77d4fcdaa4f6111f773259e45594020d544d7da1ff2549a4977a49854497de
║  a8ef27beb0c2aea839d39aa36ea1ec9e1cf09b0a4d603fea8cd5111c88935559200d3b1bd96cf5e6497ef81e62b7c4a49fb1ad223c84e080fe9d69ba0a4a3b8a
║  2a32b812b415cdfd22c344d3b0dbcc2a1ba80f50659e36b3917c34daf06483071ec8c83a08ec0e925053c2fcac57899a493c710d1be21f1c251afddff0414875
║  012127356875838ea1e46385c6f722708d999eabd1de05143a425b62eceff20a2133667ef10a617eb0d4011e3c4057b7d3e72229518da9000000000000000000
║  00000000000000000000000a0e161f252a3237
╚═══ 1 ═══╝
*)
