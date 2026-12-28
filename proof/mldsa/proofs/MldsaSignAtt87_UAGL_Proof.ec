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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fbdaf5d84d1c4c352469080be7cb0673a0e0804a491980a7963ef70fed4cac08a362da3575b25ebead2aa1ca6276856a8052fdd63c4e8d3fa9559f19c2712505
║
║  9f84ba2747d3be75aa782814b74ef95c13a216ab8b7ba555ae1754edf46728c42b6f6268e79ee07394f50560c6a7c9ef4b3cf0b8187e7e42dff6b1a19dda3bd6
║  1dedb49bd967b3d2dd972557d75839b9ccc773ff0c6be1f5687072b54d9ddf9da5913862d9015c8e19c49d2a42ec871606c5abc93fb4283dec7de0df9b820c57
║  ec52cc39d221e6862af35f04a40453f0505d5aacd07368a718fb7a6ca02897f947da879cac1700c8d308f96aa5c5ad4977a272fdf34d38db16273043ce213f85
║  05d5de858100a56ede1c5a4cec969ab660079f9bc641eb49ca7b8ecc700c3b611d5d2e3eec83ee6a229f043357b81fa279a75c47e9daffd36b097a8f5cb6ddf5
║  37798b26ba3786fe49044372401800e9d523fa1b3b4824f982ef2f929568d8136a24758c4ac8e5fb30615593a8f969aa408abb9be60e2ffd93a42366a015f882
║  f3effaf8ef6bb8c0c3ae1885e45c1375a34b2d0d70dfcad39ec7296a6d0f25d4d12b32cb4b4d4feb362d5bed6e47fbaf24838fc2158dd95fd620feab3ef93db1
║  580b2cbda66d17fb7b8a50308d28edc9e3836aa6e090b1a0a4cdd5da1ff6e3711956f8bed81bfc368bd85b84c3057a05a398e9336a540682e22d88ef29b52a88
║  e7e0d284b0f44733a0b15ca2c6040a514dfc87c9b4ddd61ab95bb020f38674435392e8171d9f8d1fcc72972cdb53c6955017c1d11e2b28ca56821e3779977b9c
║  6b57795a3a6ca33515a96112a42c1c941091e615fee705ddf1bab09eea8d77ccaa182fc265f02e694dd1f93615df8c41d58f0376091baa96b5f9b7c4ae9e9e2f
║  8fdd63834e785b0af577dd84be688b95fe7cc5bfe2f554661d110e1d68fe56a7f1651f05864901f69df6dd3bfb1f314222448eef19d02fca58ae1fdd568c4889
║  ac980d8a82a35aa4e447a3448fc8c3cdb38be88498e196b8b60a5cce5c0b875530e9bbeddd927baa875f474d7e089f603f3883d35f7f503ab9d57e99167e0b15
║  2d58681e2c85b4625a0f2af13b88ae1827e1293c4112f7bc3f3d746239c02e588ee05edce0ed2cc0a2d6858f29452d02dfe52030dd37a774d2b02fd2b05b7b65
║  eb1461fdde8945922f37b99874020e7e2c32a571af12d3f26fa7c143c9ea6616de3ade7eea6e4665ee31bb29b23b73167a31508c85f2824136aa4da4cc3278c3
║  b101c096df8cae3d4b022eea12e9194394634925d06c916bc4536165f43f4fd31dea976ee6f0f2eaf4268132d24ffce7d7054efa7cf8f333199aab528593811a
║  681f8767fead0284f73e83580759c28fdfa25bdca0f95852c74555a5d40e7b368081a8368efbbf930651d8cea40f17acb3b9a349055c6929aa207a2e6b7c4253
║  c91fb5169f130dd4219686cf52ca473ee580f413535027275b0cbd6c127ed8a161e3351dce0c8b870d07095ed8264afed96177f8a57b7c733db5b456670acf9a
║  296f9c2666dd0aa045d6fc3ab746ba3d52d78bdd2e4d99fd182d87953bc00ee2f61f0d4602b06952583ae0dc11d0f727a705e161a39d2daf43b8c61102c2c299
║  9bef9cc58acadc93524cddd9bdbeed94d95b1ca5c47b0cd6aff7e469f70246f4c9f41806dc0a103ec7179099de325082768086e9d6a15d5a973898c14765f64e
║  5588535822238edd61b6304ea0650fcea4511f64c1dc3e5843bf65e39acfe1abb808a8feb52082731fb593250f15828dff2c91549dcc0ba0785f77c0417383cf
║  5ef2c6a8ac229e47817653866bc26c30079195d5625ff5d230146708f03257281b3427d5bbc1d69ed235c8790f829f8d290aafdd9edab1d7fbfeb2f70b358ba3
║  7f5b5826a5d927da7597788173dd630bb73329fe03258c5a6730a888febe7536e56b8cc3987e05f0237cee4e4515b01ba8181914792e2c87ddb8af922d603b9d
║  e05b691101a931889a901021d8806ae51fcf12fb0dfa72ce69cc7bf4e1e1784fe730a548d7da26be2c4d95e6d2ef3d2802ea2c87010566e6da4e9eee7ae04474
║  7ddbc22e0beef475f0c2602d533f41d30433d6201a0a94fc3f70420a9e38c71141211b05f82289057e016132e2515acb3909abeebd14ad603b169bfc1c4811a9
║  de7767311073b13fd6ae9bffee99337ccb33efe681412be976f9d8295fe51ae6c76b6dde70e0b8a991f30ffed91804508e533134143ae34f6a36160e36158203
║  fced00b7f1536ae380712c76a8c9d521adab88cfafcd66a966d4d27a405400c57ee9ffd59646ef0a01940ce2fed062a8aea7a61334c23cc9ffd9b3fc123e33eb
║  c986462d2f63aed44567161377a2f087987826bf526aebb3b95e242f11c21769fd484780a298940615423b5562bac2e9b8622a6d0324bd62559caf4277bf847c
║  b989cf1c7cf313ce59d7ab6ce314d4babe1fee74ed189eae8d49bbcb5d8131a546e08d918181a68b19beb623c06454eb513f441a6b1b723dd362df5250d7902f
║  0178135768224f87e21dc98ec2a8fed9c9291c31c88d4ce2d117939492c3049572307db8c17876efdcd905084225350f35f6e68609d479c30ab0aeb34bd9fe0e
║  b5a614ace99e73fe83d7d033859fadcaaaf5fdf289a23b5fcefd2844a18f589f02ed54c493557120c54307959e4d00c492cb1bb49083392f9bf7fe46c616b496
║  45b05b6dd866dd7241d59032b875dc6c0f50de8ff00356640c96a8ed3b9885bc06576c14de72488f06304c98fe3b2a31d607a0cb8b3852fcae8a8bc078edcec4
║  f00c2df5e710cf1e6d1854c855754881fe731ce7b029ff0cc08b09f94e976e476e4a99e23a6d5231103b572b5a2c2e02d67d96b8c42ebd9b29704e4e6d924644
║  a2ae9c2153468d87887b29fa9082e242cf5d7d88c5a3b44a7bcf705523350d04c2c59e0710c51d216caa1c99f41eddb926295f6fe06d132596842d63740866bd
║  cf33aa52239cbfc98c21d9fb8b88e6f006dfdace904f0da4a4c5b9aedbd75eec81fb2fd310b177a8153189b126635e16e9f0d5c305fbd7c30ec8c55e2ea4a677
║  452913cb8e0887de7a5de2e099a9907b7d4c0fada499564c9b83a412d7c5ceef4f04325fd8d8e169024a1625a8bd1c81dc36de88339b63f0fd8ea83e13e44129
║  b1ac67a8c7d0923bec334d6931d74331856d741b3efeee3f920a3a379c9e918b70bd18a5c01ad2cb0b2fbba76dd6a91e132b6c2561e82cf734b16e5c44b9186f
║  b4369f137526e27aca2d3505991f5f281412baf54d8f2af4219f3ccf50257f0b37f076df0b464e84d26b3df74e928d0ed1b9372d85173027d4360e505d05210c
║  d8e6560209fb5d96b7185564b77afc7dfe4b70008e3608481af6967b3b903981413ee555090e152edc8ec0890ddf18a228b0ab72f3550fddfa3aeecae8c62774
║  9c7120ac14bcfb2ac4a8330b28bd2c1f5d314349803ea6bd66c0891c385e7ea6b445ba2abb4c929c94edd728b8043bb5bdc380cb91189c62027d31ba0c7b0967
║  28f74b246e0f88c94ac4b39c505a0efe5fab286477f4ae12f184f03774d8dff6956ba74dad8d7f9df87156084c321ee8f1dcdede48dc2f14981850f6346a4daa
║  6f6601540bcc31649cc6e216e772a46d235659a9ead7758ea976eeead8fcfe33b4e5cf903d499938ff0c17ab1f117fd8314351ecac190706e4565ec4a3164311
║  d4923057b9b4454e9a52b7079ed22470eb81c94c6ba7a8eb812685e754994dba88b66deba0b327c0ffd40d0db0942fd889fbb1d0b27d80406ce5ea69a2dfba98
║  171edb45f77b408f99c06d5f6a0b94f354c32463c25ba0c7b934bbf3cc537b90529aa78610303ba8bffb6e19e48eb78be1fba199972b82031af805dfe85f15e4
║  b3654f07736faec31796198dbea94a531516348f2636ded91f56fa03dee3164f2b1148f78fedce35bddaf8ecd2ccf8a85ef5f9d0943cd03e5741d3585c989331
║  6894aca89bd18ae0b2b81a4b98cba88961ad8dda8c1889f8ca0afc83e98df753d638c82a3c009e63d36a7e65bbfff18fb38816e182bd31adac623d2be1711fa2
║  a4497bdc65d5876ea6918a8d40518dfef7485ec9cc58d49ebd6dfdca7fb8d878839c8536669f0c42ca055896f8ce39b13b8f098736badded8981fef58d823a6a
║  724b3b7381b5d6c127dedef4b1564befa66275f75e753e5be688b44d2c29ffddc2f7afedf1acae2ea58702cb7cd52ab76f1d2c50bfb8c66a47881b0825502174
║  42ae78aa024b3120cbdcc811b23ad580f0e164f6fdf26aac2bf12ab40898b131d8d638074b060738c4d32fc81b49c412ae0bc2614a8b13bd8c449ab46484adf1
║  8e443344e4994221deafbf6b7d71a6e5c92cc991eb06fcb2bafba8ed31a66ec8bc2006c817a71219f96e32082c2bcd5cf41728ed9a6f2300b8e7dd78dee24578
║  efb3acd2e6f9ef0347a62f97d8aa4e54f9ec2f797e66e30ae11fd7bcf8494dcdbf4d6d1d1bf84ca85af5c29aa82e627f62d46f428aee8ebbbb93febf647405da
║  640686c78ae4c3369b9c6f4dd1bd20ba7212ef5633b15c6a42e899380d854d34c91d72fccea42537e1a445d2bbc8111740e0ef7fd5e29bc751f61a9156b5fa33
║  6eff447519467cbffeb9410d58d09444a11801c9cc44dbb9284f8f93b618f54d0eefea5c8ddc1cb5f6211e60d53bac2fb940fab7d71ea03d74a06d3cd7fdfa32
║  6318cfedeecfa45cceefe3f6e0457bbb194607cc71ac34dad923fcdaf417bd7cacf856b78c380783407ee4ab5abdab7a094c25f0d2f7065882dce776823ae63d
║  8b1b2a416eee6630897054044a420b621d212dc8665472f833f91e1d1aebb747952ef527cbbb6eb6ed89e5c6bf3034a0101b5defbede9dc42cfc6dfdce644127
║  e31b8abe43e0d2f820840ac4ee77a1ce76596249d82571b7442906f730b6a0adfc4588e2d3e348c3b2a4e5997de407e4f896dba023c85e78a81c68b003e63b8b
║  9a44fcaecb3ff9df0a22b1e7ae9ed2a1a08eaf989b02edf5d9449de974cfa0d12b935095eba4a26544c1408be1e76b095c0e4192e5b549ccb88c13862a1a592a
║  921a3238ee1b99feea329c12d442082c7dac31ff64b64d0d05ec986e4604c18961c036d1d39c595c825adbf543f6c1a3b903d2963d5622dafb9e2d42ba741b71
║  1957c71de17386cc52afaa3bda2d4c82f190fbeb485478bdb0da705d4f6622018e87795da7bd02fe7e1812cbd86c9f831f1bbce845282925b008cbf6dde77ce8
║  031d863ace1f5a31c49a757b69769a350545de903b8cd82b90d1892d15ba662cd8fe826ba4cfebca5a67bb1639c050609d2745156902be3fbd97bac739688d61
║  a1f329cd6970163920660409e1cb997aadf6d745fddf9ec2413f51c2a6e89e9bea61f8823b7a64f19ca167a018df0f1531eacdf84f8b7ea81099acea4114cfb0
║  ef6a14c0999a723fdb9813ad8aadbabc0ccfbe77d7d6c02b45221ab2d051c5f37d8e6b751149f77a854062d961bb28d6cddf63b858116bc1ee5ad065370ee993
║  7815318d07e2239659189ce49a8290cde09f5dc39f42fd0fe9e543c1b6593852b5b0f77054b9bd89dcb43d671606e5ecb1e6c2935b6c679518ee7cceaf3afbe4
║  35c0fdd49bce3b62cd3267fb0797662f66e2fe0c7392e8ec4d454386ac776fe3a85da726f1ef3b44a15cb18694839909ee18dce57bd96f6a9d5b313af6b13ab7
║  c1c2b65c95f3b73a98c038bd3668d06142dd9acb7207366acb8123ee56aca8474944991d1305e1df6e55865e0be15f302084a384d5f127f2290589d566c4b88d
║  f0f363b360524ddc661e9c6ebc3517c75caa9e480d6a9244a641222bfa5a024bc2dbf5c87d45a6a1e208be4bbc344c6d095eadf43eb98b1c67effe0fe1186aca
║  0ec2c97a523175ac05922da41cf15d93b29ee720360acbfdceb702fafe6162b307c32846cbabc98f206dc1297815b0353b939169785868f6e60bcc0e10d6f2c2
║  a5db0a7aff7ce6705e4eff2b7b92a22d983463426ee4ea7cad7de44edad26fb4a19399621cdba129beb02b748990db7d5c868a307522f56b2b79ca88b53c1f27
║  978b37b0db0d0bda4ba5c2b4c4bb4e2618d93cdfdccb5165f9fd88c8fbfe0cf77046aea240eaeea795818c76aa1a1e6ee7d10846307e5b5be1f71cf1ca0facbd
║  60fd1c31d6952792bdbea5efee74168b7d6b21296f7a8a470fa62f8195fd1cf1879d5f2d68f53c2ef4f656c6faed0d45bb76620bafcdf03c49e2986400b5a6e4
║  8f5554237f4eb7ca0febe3d4a5548f937f56d75e0935899cbffbf201c1d663214c218ab08a2ee7208a2232ed69e1ecff4e8af7d8c145bb23309c547580178648
║  bd784f00708e9d78423f5b6c93ce9e3519bf2de7eb5c507e7a20d3afd95a353755804deb065487d6096eb71ab499115f4da09179edfa2c1c22f130778d7d66ef
║  60e6bb251ca50769e1b680e4776eac5e5285f2054499c7d0896befe0fa60dfb6f39e0c72b2f90f435ef291315e0b9e7edda18a68dd22b330f00f71f7a432f119
║  4c596f727b87080e2c3145b2bbe0f0314b849bcee5e80c111cabd4eb111d4d6d79e9fe096d8eafd6ef0c1d87adb2c1d2dee5e8ee01162e465158599dd7000000
║  0000000000000000000000060f161c2329343d
╚═══ 1 ═══╝
*)
