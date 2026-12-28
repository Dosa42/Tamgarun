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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fb7a7743f96c181820d9e171828cc6c098021b8609c255f1e981dcf8417df885ce1971484721650efbc0ecf2ae11e9400cdda17fb88efe6f205855d70fdddc02
║
║  d7985cb2c3e5388f6e893f9290c0f1e7deb4dec7b989f5c9f6956ca62986a87d2def20d3629c7a922584ec4111d82dbb5121b3c45105f86973e654afbee1aabd
║  35bddc8cf9ac7c658b0deaf9a86fb9c332ba597d8426da06955d3e2ce69475946b2bf6fcb9edca78b7eeb0513a06e3b39563d6bafbdc09d62a4014e6f1aedc43
║  6c36e01affd700a605a54fbd62187501cf0bb5a310841bbf663d33ddb990117c6cea68ddbebb18be8b0ad05d58b6e1f44b76d4b8988ebd53f2c2adf79433441c
║  ea3c6eda686eb5b31e1d487e223d34d78afc4740591a17a39db471d656e86e0feec599cf7d5b4bfc9649f2b3a9d80cf7c0a6be08a03cd1fc99e025656ada386f
║  482ce02c2c430d655da50debc6a8cd62358611bea3f602d4e577797792543367f7d6af3644c1991a668917a8793c761b5ea3c1bebe462843a02b9724f538ec08
║  7808ea7d8601f76eed4f797ad6cd80843bca8647edd645fed826452014100f3adfdc74b1d36e8985b5423e9778af07af0784f170501eef3bbb04ab08552f4cab
║  a9a4600dbe322b17b2520556cd0c8c4adbffc0f61d7187133ba6b327bfaa9dfe193602af211ab50edf651c8553ea0b7a67066593b82994b32243c5f241cb3d3a
║  7287ee3a3f42083d24a27c7820b596eb1766059f15628a66c9bfed7c7acdd0238a8967ed567fd51580b37e2b5afdb4399989c14e1a5c9949bd1dd9b14fb570fc
║  bd23364590f30e85a854794166a9d04398cc2fa59f1812a9f2a410fe890121bf519180a34548480c068c332de4a3d9177ef5ef2f0279ebd17b7c7e534df6098b
║  1999bf0afe4579054cf6d27061dffc632eca95289ef5dac9eda6c8d7c5360ba453ffac31369223dcef00176e0b189c5596943965868cc90a3cecf517560e3b83
║  4afb3512f12c8a7b8182afc8d0cbfd6d6ff06c756b9fbc22243f434c89767a42476edc243ae9d552a794f555dbf476709d4b089c683880a13970c0b054dcdf5c
║  23accaa636787d203fee9857bcd1396807a7c175291d61c2321341d63493b0be2dd460bb0b87c9c900902922ed05287466d042fc0dbd39fd608d89c0240522a0
║  650dba0c0419b6ca2e92d0bace82812a7f481faca61453339c6a525422eb4b693c62c3c47ea4b89c2f77ba561d65daa65094ad902c43c0b1ba4184098404e45b
║  30cd8c7653ead8f13ea8d157edf3622258edd8db05c5458af339f9f5f200080bb380935fe1ef21b4c7cae9fc0187140dfab1f59bd80a0a0d4dc7d169a2ddf4d2
║  a0fdeaa56624a932890cd94c6795b58b46886a6ea69ecb9d9f9dd85ef3395616d26d592d02a0e0b9dd0e751e3137f9ddf5b0457fcb5e8735b5bedc0d665b1e5b
║  ae5eef226a0c4fb417de472c4d3831e30298a45482612c9c6b60bbc532cbeaaedb4570674462662ba2ef2f5f9b2716d15ded36bc5cb9a03ec8ae92fbf05ca556
║  c8281384ced8569b8569845e0ee7fa5ab9d85c0f3eb39334ba9d3017f4025e47d1a68006809b0ae0bc01675aff45f356da658b8b169a9fcfd1bf6d9d9aabc990
║  761ee1b882d6014401806d19dddadd0291720a7289594620198b17bc5c9a083d6cd59556a50ccc9807f156e7c2318dc44558f20c59f830ba96b6a28c32857fe8
║  220e7e02af0d66d934532e43f2c4033d813fd62188277a7fd07d0bea004d0ad44884961f33b4e0cb34e9f545657a916b6666b11c46d34c513562388628fc3e2f
║  da93a52dc3bb27171492af8bc9ca3a0d6354f6637786637bb2d69f4ad4e8168507832d21d3cd3a137ceaf076e5da71ef7d5bb9c59d2c991dd2417b649c44551d
║  40dc0f40160d12b250a50b4e37d13db412b99d99e91131693983f08eaf1b212df393149a5dd27eef80127ee9cac16d6dc40bf7963c0b08c4b40ea6a1556c6e54
║  b2e4e22069576876e79e1d6d02e87dea5b89d0f8abe5c1ab7efe1975a65e753bcf2c6b449df8cef5a1cbebda18021b20d35ab0631067ef17f16c9c178340343e
║  20414aab49458bcbc9e7ff57d6e3dd0e32e5b8e6d786a6d24fa571ff49ec3521fb9cc9daca665aa4822d80a9764250c870d167f91c559e06c9c5907aef6c5a01
║  a3d841fbbd7121f043f1481576142ef7f30790d0262dc46c042da5b62e4792eb19385086730590447456922b5bd332061ea5b33e9a444c502f517b54f36445e6
║  ea46c268bc83c9c1f6125e8c0d213deec76af3b0fb2172dd43921650b59703605d51920bd3b905bc01cc40dc5993d441752e811fd8a5e0b5ca6480581d1cd3ed
║  cb81ee774102387d1d658eae25b9af6168f5ad36a22e9ec952938f357c80a43d92aef25fe4a268f7ec2c05b740253ed2ea814d9feba67d6b5516028aaba5c030
║  6c2e7749a4286344ccc11d7ce25bfa5ce183ac7bd5117959960daaef907681088ddf9d691a2fe81a112b99a0de03007e4a08d587a7bc303da7cf677eb5e60188
║  d45620aef06908a3324ee7f5edc1dbfd5468196cb0506914e4acce60e91b6277e981e5eca49c6cb2e8846f21f4b668de4bdc628fa7fde713612e9840d884b7d4
║  8ed9df865bad9a7ffbb14bf8f03c7bcebae3bdfd841e9062df41709246750317c76f96737cf885877757a6750124c0cc03a136314bae8f59b544d08104ca8267
║  f4ce9ca5e33a926114d444ffbf6483b4788dd78a2f6d7da93cd9f1ffb6c1cfcee052f0d4d9ef8ddb7fc8c8b9a494afb96075194f432ba02f361fc33021e262a8
║  df77c32d0cd4ee8e14b1e483b9112fc315a5255e640896d26fb3a7bca1ed32795d679b3b352f41f7211780cbfe5f5f94f9f7ea20d8d28779f6f1b4a03aac818d
║  54aafbfa13f0253e0e40a646a0b497c123de0f416b504eca49eab96c06f1e21e386d56d4ca86aed2a0796bfb564c80e6bbd76cfddc6b5d6e35964af191ed76ad
║  b10624c82de865bc46644aeedda3f020266f5daa7ee7ea653cc397bc1b581792096bb04d7201d9caa0130327264dd7a7fb196c33a06b9bf1efefb031159a858b
║  b28e5b62879ff4c99d2f525f569c0b511ae4650dafc99e120c8ee8c75b6dba02102b63a868c938e6f08da66233411387b7da7fa4e1066bb9e1fed3ee15902e03
║  bf8686917e1fd3cc1bbaeefcab98421b53387417453802ab4a92f6f45c602ea0d8eca5cf3c4b6cc1a21bb58ef1301ab2337e7baf565192f77e44eb94e4c0d128
║  559fc59a44a113b13d9e985069e1693e4271216c4c7919e5fad7427594896055ad28b160174af483f14c0a141633d31d2118aca99743a29c6b996f4f9679f92d
║  d56e62571b642c7215b7ebc5185f459fa18137cc943828b86afefd61e18b2cf6c82ac7f7053f4567cff477564e2ea78210902e31f8785c983f0bfe570c259d46
║  d2026e2f87de1262089636c7bd3c6cb91989780305215518225d6bff213cb3d76ae49be102dc3b7e6384ce7a6ba5215c4871321cbe6fded4737218854b2501d1
║  4cd5a8ae5887a76b5ccee4557dced8851aefe79a4bdb83b267ff5ba1b5d48d23424d6b510f88ccbcbf6c385d5ae5e68496d5f30166363617aebf402e0de669ee
║  b3e62dbd8ed2974472baa6c1bca7f3808d1a0453d63d25622f2e9fc6aacd529b116de5e7d31364052ed188df46588f712cd5a3575827b0cf0b938e8c3844b5be
║  4ff69e069311d36796bf75590eca455f2cdf94a5a04ea80ed5e4eeb5e33626b57bee62ecb836a54110e17a82774477915a3f1e649d94757aeec7b328a3b43fef
║  08511313a39f633a52d40d797256839093b8c06cb866a8dcf9c7c0cf5c65a5432d6b04faa1083a7b4e5506c1ce2a03b4adb9d0d8ccb6d35d19908359dbef5e68
║  abd070f22bc9554204f0e8317b008ad36a7b50dff73959e4ddeb94db720bd3652b9c203ef32721f7783f90d741338918d625fbd9a563f382c18847d636137918
║  c5f966e7579efc8f5d9b18f6fb701ce01609d170184d867598361e37bd36b79311e756f4bbf057c1913182f158ac869bf20b1555cba1ac4cad2cee936fa5babf
║  bbff712f8f39216cb0c2d9715b795371e678d45aadbf0e787c46c6aad6cb13fc212bee48aa16cbb15091e186ef4753e5fd8c6bd6ace59abec445a5aebdb9f51c
║  03dc28548cdca68477b41c73be40a82936965e6becae6ac63e76b5f9a575ddf046acc767e4acc396e16152d976fb6d7bc3a92fe9e6e6dfd674a3c334ce19b755
║  9a688277810f38be78db1d3b0a865bcd2fb80788e93b845dd3ce269bacb6363fe4f16a4332ebf3f612aee5f8c65617f4e196abf57e7cd9fdc2fbf141516dbc19
║  d3728eccbc9dc72efefbec376e20635cad1392d22fc1fa15dec430c8eaebc236352d6cc77957cc512826d7e2b357cc7fb231c1a078f0ad3f5424d77fb404774d
║  42d941f511c599449aada5c9368cc53e371325d2c8ca290f028308cc21900164a4cf1b9f7173a870364b7382b7a614d9fc2b993ba944d5a8d213a75f66ce7914
║  a09913807c443ec5f12cb35334a60bd034eb89e24e8a26a6620ee463a10ed7f7cc666dac608c90b2e6e82864a62201afd7b1d04a5954b9cce211a92f752955b9
║  4b9ec4d85840fd2a6e1a036b5aea6d6761dc4b317c0474d3ffa7eea4265ed54efd5d6a52c861a6a35b36b10e8f2535a2492b27e457f84328ce3fc7b35ee13f31
║  5895fcedd53d9a9516b62729901332471391b1f2ec5a2a215e81eb2c27c46fad424cd32c0909fe02bd5d0e0e07734acc0ee9bfc912ece92f5d879b89eaf937d0
║  e8be152ac29b22be53c337358bf5745176992dd146f4fad075f284c97abc7d0c70a2e4518b0fcee6420618df7b7b2fb6ee370cee181c18d12b4b82ae4734fe21
║  d3b7818745a016f7d1f33aa1442604074d4927e2580b0d010b11322469b8fba26d7bd52c4968484953a4d11230d74079c3fb8fb46f03cdba68eddf5a095b6df7
║  55efbe1f9d2cd49730da35e786dfb3a33d00d957b11cc32035dde29751d0626bb12ddcdeb7a1d9df104a57f0f94e170302f2d02aa6ab76bf4aeb3367eff9b91f
║  0cdefed0b8cc18e42f1c319723c23b90466b60cc3de6ddd7aa4754a2052baf1f5dff71950f0b78b64dd55b7e85de1bbab2f1cedf15b4245e55f378248ee07a82
║  e97ec958f567df30a9774bac6c51bf69756649ca5b7ab173132b9053e49342bfeaf56b9f57cddfa00b3cccd03cded8435aad100dfa26b403db7100842117bd89
║  7508335dcce1207db8155ae7f53cc6930f47c0fb15d653483f39864ecf70e3fdb6a571396c8a967e2b282f541726f5b49a9ed1f390731f40ca5e9e8dc3451a28
║  87e6a302777bac2f2724b81df3ab8955a7e82a2a18d645e8a94ef730768aa1e57732a2e75f318a06d96db9b62e38d7a54fdcee44de8a814cb04f23fd667b4c97
║  72ae277eb65730933f44225b5e1367301d4b07e526b7886a5835b5f499f2431fb247d7057249ad1fd85e54b7bd02cd070ffdcc9f292571f39a1b4120b85f0d21
║  c7795ff804235ae8c3716c3d27f6f0dfb793f7c28d8fbb26529284d2a0c98133e9f623868490a44711ef78a491d4b3c929d478085686094947691edd35ce29b5
║  0c401aa18cf04af036ef3fc54bbc7c0b848fd658ee0d5292974e1be8f71244d5adf43570518dec6a24506cd1e1cc84c2b7179ac75afcec51ba0001883d31f92d
║  41ebacccc2070475ae8e9921c1e850542ffbb1a04bf7e74952364d2d504ef41a80fdbf20c058ab5bef8c039f86841c6a11b3d5dc2aefe0f8b827395336dc705a
║  b4216409ddbdafd3c3a3ce856de7b5fac56e2ad67876c266f15a15eb9319e6df9a286b3f2f61703b3ac74581eb93e7abe3e25490b4e1d0f3fa25dc4013f2f384
║  6f55f80bf9026ad51f41f52ac56b4a608da30a2f705edc5be53b94b2184a72975c714f79c0825d90853a5b3bf8b07243e40aaedd1c815eba850361b0b031834e
║  b3454d2f182990303b66c6c8a16e78cd58804c522a06c74f8d0144bf4bc73ccc834d0ce562892332b268fe126b710289a8a2234df7bcadeb058c41f4fe507b83
║  ea539eed20307363473ed9dbb09658ec5d98c2fcc3e78cb1acf327fe20f110e64286baf94b1dad37eb9a34bb2bd3d20c1d96c374c55bebff19ca75bef5c3dab5
║  e954d5bab8f9cb9ba65246d4f973d0e482d7b10f585d665057d1b43736a9575b61243386d8c6e80c7edc4a90a3afcf44e6b30cf431d63a993c531d6e4d73360b
║  62f0843385ac12575f785c585a8296e2c2390f34aa17b3bfc91f43cc63a352d252de1eae9728b046dcc33019c077efe8fc64463441e30d21caa4446018c612bc
║  a4107bd3e224ecdd6b83e80bc9eb76d171c3fc2752ec1184acfd2b334a36e6a90a8987fba4068c33ed17e087fc2156b5c76c46af075adb017e6206e34989bc8f
║  10213787f2ddaca1b3a11bb733b3b99e4102d2e358c3abeaad4725b08bd604b5fe23757f6ca22785ab2d9967e92877bd306fc764a1ab3e56978a25b44df4f1d0
║  1430368589989be9f7112a39475e72b6b7d322343d90aec946686a9dc3c9d1deec03205c5d64a0afb9edee042a626b87a17ac7cacef3191c24434f8ea2000000
║  0000000000000000000000091218212b31363d
╚═══ 1 ═══╝
*)
