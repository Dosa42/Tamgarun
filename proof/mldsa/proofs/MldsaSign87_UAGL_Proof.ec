(* _mldsa87_sign_core against ML-DSA.Sign_internal (FIPS 204, Algorithm 7) of ML-DSA-87.

   k secret key, u the 64 bytes mu, r the 32 bytes rnd, gacc_87 k u r n: attempt
   n passes the four tests. 9362 attempts keep kappa + l - 1 below 2^16, the
   range in which FIPS 204 encodes kappa + r in two bytes.                    *)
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
require import MldsaSignSet87_UAGL_Proof MldsaSignTry87_UAGL_Proof MldsaSignTst87_UAGL_Proof MldsaSignEnd87_UAGL_Proof MldsaSignAtt87_UAGL_Proof.
from CryptoSpecs require import Keccak1600_Spec.

(* the arrays, the global objects and 1456 bytes of stack: the arrays may
   overlap each other, not the global objects and not the stack               *)
op sggeo_87 (sig sk rn s : int) = 1456 <= s /\ sgeo_87 bA_87 sig sk rn (s - 96).

(* the first accepted attempt is attempt N                                    *)
equiv sg_87 (_sig _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (N : int) (m0 : global_mem_t) :
  S87.main ~ Skip.f :
    p_sig{1} = _sig /\ p_sk{1} = _sk /\ p_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sggeo_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    (gfst_87 k u r N /\ N < 9362)
    ==>
    res{1} = W64.zero /\ bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list (gsig_87 k u r N) /\
    (forall x, wreg bA_87 x => Glob.mem{1}.[x] = W8.zero) /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627);
        (to_uint _sp - 1456, 1456)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (sggeo_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp)) =>
    [hg0 | hn]; last by exfalso => &1 &2 /#.
have [hsp hg] := hg0; have [fp dfp] : exists fp, fp = u_sub _sp (W64.of_int 96) by exists (u_sub _sp (W64.of_int 96)).
have efp : to_uint fp = to_uint _sp - 96 by rewrite dfp sub_at /#.
move: hg; rewrite -efp => hg.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [d1 [d2 [d3 [d4 [d5 [d6 d7]]]]]]]]]]]]]]]] := sgeoP_87 _ _ _ _ _ hg.
case @[ambient] (gfst_87 k u r N /\ N < 9362) => [[hF hN] | hn]; last by exfalso => &1 &2 /#.
have [hN0 [hNf hNa]] := hF; have [ha1 [ha2 [ha3 ha4]]] := hNa.
proc.
seq 3 0 : (S87.v_sig{1} = _sig /\ S87.v_sk{1} = _sk /\ S87.v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\
    Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u).
+ by auto => &1 &2 [#] *; do ! split.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_sk{1} = _sk /\ S87.v_rnd{1} = _rn /\ S87.v_fp{1} = fp /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48);
    (to_uint _sig, 4627); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
        bytes Glob.mem{1} (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes Glob.mem{1} (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB)).
+ call{1} (setA_ph_87 _sig _sk _rn fp _sp k m0).
  auto => &1 &2 [#] -> -> -> -> -> hs hk hr hu /=.
  rewrite hs hg hk dfp /=; move=> mem safe sp' vfp [#] -> -> hs2 hf h1 h2 h3 /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m0 mem _ _ (frL0 m0 _) hf) => y; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ hk) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ hr) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ hu) => y hy; rewrite /outs /= /#.
  by split; [apply h1 | split; [apply h2 | apply h3]].
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_sk{1} = _sk /\ S87.v_rnd{1} = _rn /\ S87.v_fp{1} = fp /\
    UStack.v_sp{1} = fp /\ UGhost.safe{1} /\ frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48);
    (to_uint _sig, 4627); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\
        bytes Glob.mem{1} (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes Glob.mem{1} (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_87 + 57344) 7 (fun j => ntt (lv_87 (gS1_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 64512) 8 (fun j => ntt (kv_87 (gS2_87 k) j)) (-(5 + qB)) (5 + qB) /\
    vr Glob.mem{1} (bA_87 + 72704) 8 (fun j => ntt (kv_87 (gT0_87 k) j)) (-(4096 + qB)) (4096 + qB) /\
        vr Glob.mem{1} bA_87 56 (vA_s_87 k) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (setB_ph_87 _sig _sk _rn fp k m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL hk hr hu h1 h2 h3 /=.
  rewrite hs hg hk /=; move=> mem safe sp' [#] -> hs2 hf h4 /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ hk) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ hr) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ hu) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h1) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h2) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h3) => y hy; rewrite /outs /= /#.
  by apply h4.
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627); (to_uint fp - 1360, 1360)] /\
    S87.v_kappa{1} = W64.zero /\ S87.v_accept{1} = W64.zero /\ cinv_87 Glob.mem{1} bA_87 k u r).
+ exists* Glob.mem{1}; elim* => m1; call{1} (setC_ph_87 _sig _sk _rn fp k u r m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hs hL hk hr hu h1 h2 h3 h4 /=.
  rewrite hs hg hk hr hu /=; move=> mem acc kap safe sp' [#] -> -> -> hs2 hf h5 h6 /=; rewrite hs2 /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  rewrite /cinv_87; split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h4) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h1) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h2) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h3) => y hy; rewrite /outs /= /#.
  by split; [apply h5 | apply h6].
seq 1 0 : (S87.v_sig{1} = _sig /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r N) /\
      vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r N)) (-6283009) 6283009 /\
          vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r N)) 0 1).
+ while{1} (S87.v_sig{1} = _sig /\ S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627); (to_uint fp - 1360, 1360)] /\
      cinv_87 Glob.mem{1} bA_87 k u r /\
      ((S87.v_accept{1} = W64.zero /\ exists n, 0 <= n <= N /\ S87.v_kappa{1} = W64.of_int (n * 7)) \/
       (S87.v_accept{1} = W64.one /\
        bytes Glob.mem{1} (to_uint _sig) 64 = MLDSA87.BytesCT.to_list (gct_87 k u r N) /\
      vr Glob.mem{1} (bA_87 + 112640) 7 (lv_87 (gz_87 k u r N)) (-6283009) 6283009 /\
          vr Glob.mem{1} (bA_87 + 136192) 8 (kv_87 (gh_87 k u r N)) 0 1)))
      (if S87.v_accept{1} = W64.one then 0 else (N + 1) * 7 - to_uint S87.v_kappa{1}); last first.
  + auto => &1 &2 [#] -> -> -> hs hL -> -> hc /=; rewrite hs /=.
    split; first by split; [apply hL | split; [apply hc | left; exists 0; smt()]].
    move=> mem acc kap safe sp'; split.
    + move=> [#] _ _ _ _ hi; case: hi => [[-> [n [hn ->]]] | [-> _]]; last by move=> _; apply flgA1.
      by rewrite w01 /= to_uint_small //=; smt().
    move=> hh [#] -> hs2 gL _ hi; rewrite hs2 gL /=; case: hi => [[ea _] | [_ h]]; last by apply h.
    by move: hh; rewrite ea /=; have := flgA0.
  move=> _ z; exists* S87.v_kappa, Glob.mem; elim* => kk m1 n.
  call (body_ph_87 _sig _sk _rn fp k u r n m1).
  auto => &hr [#] _ <- -> -> -> hs hL hc hi hlt hz /=.
  case: hi => [[ea [hn ek]] | [ea _]]; last by move: hlt; rewrite ea flgA1N.
  have hkk : to_uint S87.v_kappa{hr} = n * 7 by rewrite ek to_uint_small //= /#.
  rewrite ek ea hs hg hc /=; split; first by smt().
  move=> _ mem acc kap safe sp' [#] -> -> -> hs2 hf hc2 h2 /=; rewrite hs2 /=.
  have hv : z = (N + 1) * 7 - n * 7 by rewrite -hz ea w01 /= hkk.
  split.
  + split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
    split; first by apply hc2.
    case: (n = N) => hnN.
    + by right; move: h2; rewrite hnN hNa /b2i /=.
    left; have hna : !gacc_87 k u r n by apply hNf; smt().
    by rewrite hna /b2i /=; exists (n + 1); smt().
  case: (gacc_87 k u r n) => ha; first by rewrite /b2i /=; smt().
  by rewrite /b2i /= w01 /= to_uint_small //=; smt().
seq 1 0 : (S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list (gsig_87 k u r N)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (enc_ph_87 _sig _sk _rn fp k u r N m1).
  auto => &1 &2 [#] <- -> -> -> hs hL h1 h2 h3 /=.
  rewrite hs hg h1 h2 h3 ha1 ha4 /=; move=> mem safe [#] hs2 hf h4 /=; rewrite hs2 /=.
  by split; [apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /# | apply h4].
seq 1 0 : (S87.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list (gsig_87 k u r N) /\
    (forall x, wreg bA_87 x => Glob.mem{1}.[x] = W8.zero)).
+ exists* Glob.mem{1}; elim* => m1; call{1} (wipe_ph_87 _sig _sk _rn fp m1).
  auto => &1 &2 [#] <- -> -> hs hL h1 /=.
  rewrite hs hg /=; move=> mem safe [#] hs2 hw /=; rewrite hs2 /=.
  split; first by move=> y hy; rewrite hw ifF; [move: hy; rewrite /outs /wreg /=; smt() | apply hL].
  split; last by move=> x hx; rewrite hw hx.
  rewrite -h1; apply eq_in_mkseq => i hi /=; rewrite /bat /loadW8 hw ifF // /wreg; smt().
auto => &1 &2 [#] -> _ hs hL h1 h2 /=; rewrite hs h1 dfp add_sub /=.
split; first by apply h2.
by move=> y hy; apply hL; move: hy; rewrite /outs /= efp; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* the extracted program                                                      *)

phoare mldsa87_sign_core (_sig _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (m0 : global_mem_t) :
  [ UMldsa87Sign.f__mldsa87_sign_core :
    v_sig = _sig /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    sggeo_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list u /\
    gres_87 k u r 9362 = Some s
    ==>
    res = W64.zero /\ bytes Glob.mem (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    (forall x, wreg bA_87 x => Glob.mem.[x] = W8.zero) /\
    frL m0 Glob.mem [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627); (to_uint _sp - 1456, 1456)] /\
        UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
bypr => &m hp; move: hp => /= [#] a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hr.
have [N [hN [hF hs]]] := gres_ex_87 k u r 9362 s _ hr; first by done.
have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
byequiv (: v_sig{1} = _sig /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\
    UGhost.safe{1} ==>
    res{1} = W64.zero /\ bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    (forall x, wreg bA_87 x => Glob.mem{1}.[x] = W8.zero) /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627);
        (to_uint _sp - 1456, 1456)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}) => //.
transitivity S87.main (={arg, Glob.mem, UGhost.safe, UStack.v_sp} ==> ={res, Glob.mem, UGhost.safe, UStack.v_sp})
  (p_sig{1} = _sig /\ p_sk{1} = _sk /\ p_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} ==>
    res{1} = W64.zero /\ bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    (forall x, wreg bA_87 x => Glob.mem{1}.[x] = W8.zero) /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627);
        (to_uint _sp - 1456, 1456)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}) => //.
+ by move=> &1 &2 [#] *; exists Glob.mem{1} UGhost.safe{1} UStack.v_sp{1} arg{1}; smt().
+ by apply sign_split_87.
rewrite hs; conseq (sg_87 _sig _sk _rn _sp k u r N m0) => // &1 &2 [#] *; do ! split => //.
qed.

(* ------------------------------------------------------------------------- *)
(* equality with the specification                                            *)

lemma gres_mono_87 k u r N M s : 0 <= N <= M => gres_87 k u r N = Some s => gres_87 k u r M = Some s.
proof.
move=> hN h; have [n [h1 [h2 ->]]] := gres_ex_87 k u r N s _ h; first by smt().
by apply gres_some_87 => //; smt().
qed.

lemma kmax_87 : 0 <= Params87.kappa_max <= 9362.
proof. by have := Params87.kappa_max_bnd; rewrite /Params87.lvec; smt(). qed.

(* the specification returns a signature within its kappa_max attempts: the program returns the same *)
equiv mldsa87_sign_core_eq (_sig _sk _rn _sp : W64.t) (k : MLDSA87.BytesSK.t) (msg : W8.t list) (r : MLDSA87.Bytes32.t) (m0 : global_mem_t) :
  UMldsa87Sign.f__mldsa87_sign_core ~ MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, MLDSA87.MLDSA_XOF_SIB, MLDSA87.SIB_RO).sign_derand :
    v_sig{1} = _sig /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sggeo_87 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _sp) /\ arg{2} = (k, msg, r) /\
    bytes m0 (to_uint _sk) 4896 = MLDSA87.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA87.Bytes32.to_list r /\
    bytes m0 (bA_87 + 160768) 64 = MLDSA87.Bytes64.to_list (MLDSA87.H_mu (skD_87 k).`3 msg) /\
    gres_87 k (MLDSA87.H_mu (skD_87 k).`3 msg) r Params87.kappa_max <> None
    ==>
    (forall s, res{2}.`1 = Some s => res{1} = W64.zero /\
       bytes Glob.mem{1} (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s) /\ res{2}.`1 <> None /\
    (forall x, wreg bA_87 x => Glob.mem{1}.[x] = W8.zero) /\
    frL m0 Glob.mem{1} [(bA_87, 163136); (bA_87 + 163840, 48); (to_uint _sig, 4627);
        (to_uint _sp - 1456, 1456)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
have hk := kmax_87.
have [hn | [s0 hs0]] : gres_87 k (MLDSA87.H_mu (skD_87 k).`3 msg) r Params87.kappa_max =
    None \/ exists s0, gres_87 k (MLDSA87.H_mu (skD_87 k).`3 msg) r Params87.kappa_max = Some s0.
+ by case: (gres_87 k (MLDSA87.H_mu (skD_87 k).`3 msg) r Params87.kappa_max) => [| s0]; [left | right; exists s0].
+ by exfalso => &1 &2; rewrite hn.
proc *; call{2} (sign_derand_87 k msg r).
call{1} (mldsa87_sign_core _sig _sk _rn _sp k (MLDSA87.H_mu (skD_87 k).`3 msg) r s0 m0).
auto => &1 &2 [#] -> -> -> -> -> hs hg -> -> -> h1 h2 h3 h4 /=; rewrite hs hg h1 h2 h3 /=.
have h5 := gres_mono_87 k (MLDSA87.H_mu (skD_87 k).`3 msg) r Params87.kappa_max 9362 s0 hk hs0.
rewrite h5 hs0 /=; move=> rr mem safe sp' [#] -> h6 h7 hf -> hs2 [r1 r2] /= ->; rewrite hs2 h6 /=.
split; first by move=> s ->.
by split; [apply h7 | apply hf].
qed.
