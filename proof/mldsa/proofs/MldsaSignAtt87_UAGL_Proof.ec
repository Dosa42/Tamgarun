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
