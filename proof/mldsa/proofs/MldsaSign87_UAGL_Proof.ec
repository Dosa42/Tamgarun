(*
UAGL ─ MldsaSign87_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSign87_UAGL_Proof.ec ◇
║  kapsam ─ 17663 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  301b38d98f7698764f1e8fa222649b35c1b4365f00c3cb01bfff282462245d66b28a6afa584eb200886fe398fff9a7e300a94ef57a7f37d59aa01a565720d200
║
║  c0e6b5f62b7184fe82ac64ee6268e86d266c88f49bbbc88992086e71bbb5ea2637bfc2a9926c51f0cc30ea9e8a3f7960112aeab7b76dc2d68ff0a9c8bf4f1cb1
║  7b4900f88013079aa6eed0eb18a01bd24be6a6da0b539cce4bae40d4c211e9698775d568beb39dcc40552f66910949dee1d2701420fa42180cb5b317dbc55b33
║  a063d7f568186a4c5b0ec0cc36e4fcd791b85cd552705916482556715fa00794f93a213d966d93fbeffb462822d7347247300fa162db390420e50589912df3df
║  8cdac595a57aef5ff1152b571da63cd25bba8c7c68d46dbd073de985f99df617716228f6f8f0a2ea2fa18cddc6a31e9f911134ae37543ce5b8ef2c390b4002c8
║  5b1a1a34ba463c83bc3ae4bd7116c10d1d0d06139a3694e51acb383a9e0a20fed1da16b6e7e7e3c6286463fad90240c5634bf08c95eb766918094666ef0cad4b
║  2953d02fb257868bb8956010e52a3da2310201b96e8c03b384d7fea43222ddccd4f7bc749be883dde80a65d3070f3ddc4373d55e3b0ebd53e5239dcc60cdca31
║  a1d473fb34b74cd2fc698a497bb5a14c82ae6c7ad66b52cf9171c6d40e8257af7f8ea66577016f998ddb6c27f22ad194d681ca92d5526be4f86e593a4377f180
║  692436653fc53d6ac20b079d88653277cf68a9e57f08814122e95239188c111d2d70388e3c5613933e130449567609c54d5efa8fbab750f32363359bcd0f1c3b
║  e89f1106e60a0197eba0ee9f4c099d0afb69caf77a90ad917b3b87da9f48e4f20d83357afa9f97e82185f0ed99102962a2af37f2a8faad701d6e3d3278ec70b7
║  94102bd52073808469d96328482f58d378cc24705bc801fcafec5cc320c0c7aa0f2929108545bf460a6846aa3eaaeb63f5ed0906be46908f74a8a5037212d6ae
║  63cdb5fd0828d4a54c935cbf10b86994f3f5b9b53f1efc91497ab6b4b3d99ef7ee106b4dd856ebc4c1e5c64d5a830a4a30252e20903ca534ba4c937b31061316
║  c18e4d5c8119b72cf76c57c9bcda4d6a239fcdc19736ba74b4f9b070793ad7a0ce6bf766254569c446335bf05f897865974fadb6c9bfd2a9f9d7e673c4bbae4e
║  cf912dcdd759e28c14652bd6cc26e0e5fc065a0f0f40dffac9725be6f549ad49155aa86f2168fd3a60a950fa99e08497552176b0eaf3ab8d049bd4fd0c9c768e
║  8d186c16a3614e5c3aced726998aa99ce4611ae57e7dd19014935c62520842544425230f5263dfd357cbda3aacee48478906c1ffb49d7c21c4ac165a31e84f39
║  239623e8fdcd57de184e5d00cd1062b1a8a69d6288c8643cadce6a3917070a38440ba104d6fcdd18a71efc25e42ed93f5ad392f80b890c5497f3dab6441c1ded
║  db77fe413fa55333a76e61dcce1ce201132c67d4efb76eaf4f4c22ab9069be0fa0ed152bb5080781d95a3daab4ed2f019420cb06eee828dbc8a66872f1d38647
║  1d9c52d5f40b5fd0c02a7d7a1d392f4898be7e023ecc6258a3e4062410115d82b0c2142fad7a4d5a74079f3ef79eae37788caab6aa0b8347dd73cbf3c68501f2
║  b088fbcf9b8ac81a8da1bba62394ba5539aeb13e2da42822e72c47b9b85313c62649594c85791ae815cdb5e9327e1048f302953872c8ff2bf53e421f35c4139a
║  eb712e486b028f4d8fefe0bc82144bd4085f621e20438a592a24c50fa5eee0e84eb75872f62f10d62621a93abd8a0809c1001830d1511f46245d4ed2316083c1
║  ecfc8531b1adc1dcc5dce862cc7be54e9124372e3bf8f61fd4a7842bb7d901e7161b49fff557b2b6012a7b26211e0a0d9de53bae0fe2692fce7f6f5ab12b049a
║  59bf442aee4db6bd52d3a77fe3012ea3016c21765d6bb63b6b028dfad40fcbbd1b62fd49526aaaa53dbabc8a8effc910750c17f385a08033c958f85e17fdb0cd
║  c07c49862df30a9dcfe1be23d138faf19502f54b8a5621a0660ca7cb4295f3385f798a5938a6af359897da85da87ef65ee3c22963c5a6151a4083c0a69261787
║  41450e5053a0d5d37038ae80af010a9a1e827ab23837415965a6fbf7b342a0b8297e6ebf4395292f6be1f04bef87d8407fa9ee4e183ee67f9e4051bcdabcf46b
║  82084acbbbfe0d951c2d283c3d1398d69887c8ce959ea201430e2f6faa754ca33303908d2d70a0ce0398665b9ce67f0076507735dee02245ae02711a94485423
║  1b057ed7311289d62e28ff9da9c8a21853748286ad58d4e3115366dce97f64e2cd831066d8fd0baf1c9ba0060edfd33f4a6d9345048e76318496b8f642bcb56c
║  5c4275af0fc3e6b404c13eef7df081a02a3d1d07f7c0bfa6ad7b309bf48e4847fbb01e4c51d937e315437be07def917f078338cca661207a432a9d4e25070634
║  b5d93c39da68f4b432037eedff8b7ec24ab57e92b4c2ffc6d8799c540ed9ee5062439f7ee184d8058114c24fec28d22c2dae6cabe1b9afda4687bf84b6a97300
║  8d67846d336b38f6bab661dbb84ed84230d02567af34f70b0c807fbcef2ca44e6a113630c717d78058056be7bdfd77ea85ff483864e441887003d2840bd0fdc7
║  5e832d7ca9fc7ca324121b186627ba34f69030fe7107a3a064d5844311cc93c2658822fd969038758def3a4ad41b8ff5dca95dd42c45dd4e0378ce795e4583de
║  bee2b2a3614d46e6512519fdce69ec52e2c905656325e9c327a5ad101935b673789df2e03b8c7dc571ef3667e90d4a33da350a6f6725f14efd9c53871fa6adb2
║  b124818d486ab2fdacfc98da17f1300bb5fd1c4720d288ed29d3f5d87701b3f860cd1b999e62dc39b521120328fdfcafa3f0061bd123a1a8de0021a81bb1259a
║  e8f51f77a85c38855907bc67774e4b7a2c9a05bd8ed0d1ae65ca7fb732241d9436942b447bdeaca46f0f2006670923f6d4e112dd7cc8d7478d542a549dedb459
║  8250f9e6c6f44180124a0b6060a76e91f6595143285eaaef60c56f03493e911ebd8cf288dc49313b12a5ad8af337bfca7a806f2f9dcd9d110e14673fca89afd2
║  7dbff14bf57348826f0469e532f2a07e5a75eade922bfa5ea9b3facce3cd97cc775cc1e30986696cf68912630f1ef6d2fdba6018f9c472e2de2ff2f55ba162e9
║  debe123e945b251762ba89af59ae9bb9c4507b2056d7d065e4b8bc15491eccb296364948f5ece8bcee14cb659cb25ec1ffafefc2dd1d4a1b68f135d4f5f456f9
║  2ce21ecfc5221651d3ca81fc2fb6afdba9c008ae63f2cfa5508a40398a8598b9ce7f788ca4b8374490f754c8a2c2e6a1298f1f5bb6604f11b0f4907f25205535
║  4910cee80fcb12cefb0ed0ad36c53e200a731ceb54c50a5ddc91b5454afcbec12d6e29170c0a3b487cccaafdabce1e1b5568bb9f8410b5e1867e4cef62f16a8e
║  8b6013f9d70dd8faf325267ebc043d28a764a19b9705279a563a64fbd174fe31e5ec194c647377ac481a77760fd1b03999f11a208a98ee4b2df4b93c1d47fe4a
║  f20a7cd268aedd2864630986c02ae2844d003f0d63b060efe478528945eac09631a032ca7a179296473ddbec836f3404df05ae16f007a4a983c3b9a8e17855de
║  e1ac7db376b36d9c68345186257865eb204ba279ee40949ffb7633f0f5c2aa20d8cedbe9a596d0a39d164e16e712d98651b7e52dc04e58e0ee31d74b0d88bbe6
║  2b56facb826d9dc7d8ffb96e1377dbce6d9dd91cd6438fbedc371c8ae62cca5790d7439b6467340e25927396d5effaa83dd11cfe45bda08f3e653b7b9b9b84e7
║  146347319a3aedc641f5044bb9631189e0c6c508c5b66960be98131c37d54e619d62cd492e8e57f0711aea58d7f9df6f63102ffd18aa1093e79bdc929224cf5a
║  337212326b84a94e4623864cc525b370208b3fb61c0dcbf0484d1ddf3820fea1a3c73176c5d65bab0f339a66890d65c33e542ee01c8c8c0462ac0162d54badbe
║  e63121e7a0b1ad5bb85f556ac9e017b1598a6b3c1da3f648045a6530d2a883ad2f672d50370371cc4281efa1c25a600e96bc604b727b7acaef740c6750daa6a9
║  a926973dbeede47d6656c1789f83c1ce10a002af825d96a733a250f97197884c8debeea0675b54365b78ab45bbc83fea09c5af539460f4db17e8266195a9cc9a
║  7d49b43226da762a3303ca90908fb693a6c42bdd21dbca76e5e41f1dc60957f16dd656f6ee57e1c8352f76d357c62666e8bd7a3da08029dd79ba151dda50411f
║  24c3be95dff4bd7ff4d69e8a99f711801cf88ef06f5423831f7d44aed41b7613338443925b809d0fc353431e034e82d2224c5cd5f1836d52111b2b1825e3205d
║  a648d781c89bd92799a6d27908e8cdf4c6e793b5488eaeca1a04a78ffaf101626b8afde30186f146b851f92d980a0d063c2f2822f51b8aebe7d9f3593267432f
║  13c48d8b99b65713ec6d5dc3eadfd50144944e59117cf1bc6929df4c69a1c84194e3ea0d58a80ba51c459fbf8ac7f4ef0e1f92376c24eea5eda533cc971650e7
║  22b6c9183a133122dda489719e4ee8237e3e3c9115f3497e57d83697ab734fcbe994cab90e541f54b00a07931515dbf8025ff2111a647dcb3436f704794d0022
║  9bf6038ebd03d8d6078f2a2951c3e4bcb57d89e0e6599c60ff67cfca9ae3f9489c45bee652450e7fd25e4265a55a6c77b6438c586a0da7601270d70848abebeb
║  494574515b9b4f326580a0cdab5e1ad6ddd9ed55ddc373858fa1075b183987eb630df86af42a94a8ff1694f6aa24cb4259ef8146f40345315b3e00706a17988d
║  46cd0ac9400ccc29a97b68b1fda8a4941eb0bd1a71ec54f89777f334494b57202062d450b3bb1b04b2477cc2c348ef47a5b712bab6e01e0505f51964a4232228
║  bd3fcc8b91177cf00be7cd68a748f66dfd358269758a349ecce366e870bfe5748a928e6a58e73772736a2aa8f1758ff0457fd00212526e529b889f2ef7afa979
║  ce4db10130b96f009735ca8af3b636428535d84f0b3d6b2d71b5f664d7b249165db23671ef1da9ee8ec20bace2d162ce05ae5446b522d1dafdc0b68546aaf5c5
║  ace60a1011d7b5f8f6d3058e5d289ab9e8d5ef7f26e6e13e4ce3e19eb1e53c6c53da7b47eddb78856ed09883968b58d97c6c3801725e07997b346b7887b9e4fe
║  c7faa7579b9599f1db72137bc002b9717235076d453a6c54f9be9bfbe4e7695c8658b6d84460647cf5452204997bd597600f00051beb30acc83a1890909990af
║  34b5c978a94dd9de6b13f7c824251ff303cf9c6ee6b8bde53db3e782bf145b64facc797921891d3d79fd3673256360359902e19b0b5785474a09e36fea2854ba
║  213b3b49b06d6a044dc283b44478bb99ac2ad247baa8a02287cf01b3aedcccebe64b4f7379d01a99aa3c9b3cd5597bb172daf7d1570c0fc64e007911b6fa6414
║  1da11a608b8adea8a438b3380040c6249a4d466936b2ca3c1d5c6a99888dfead94b6bf5951bc286b2c227eb9f09d69a9f3cb3bf66f6fb53ef88f04d4ecad409d
║  0ed708ebad0c16e5876b1a5ecb70fcc765768e7aa81ab59eb0d4d9be4c3dceffb52bbb50fcdf21bd3aaa219dbdc2a335d135de60e157c133b40225ebc0f9ed4a
║  11ed7409e04f8834256988e1d86ac727d86912a47baa10fc0a8c06f4904d6206ec7c5ec64a9913d621e2cd36842546fdb52c2baf69e34b2ea2cf40f58aaca789
║  ae891ac12f522393d673f4598dedea0fc75ca8b3fe3c9876aaaa3515a8686c3a49d3d1ff3aaaeae22ee4d4ff0930329f1a0a1d1fb7668773c3687da754b18bc5
║  9237df8e00d61c2a7c11a573c70a0983eca5772db53e6a5e46879318eb3a98f79346dd364cd4adb9a57176d5233ac20a13f008176f9c647ed4230b90202ae6f8
║  536632e77e76658b6648da0f455807489503d4425d3ad68a6a4af8a0744c902b675f1212a95fd0958d7e8ce9c70005d6ff80104594b4c6d1f5fef975cc3a610f
║  5118d2b3bdf05c2a99e48d1eee13044e9006e82df3bd0dfb0ebd507baf07702964556150e729a1008d99a09de55ea37b29656e2846de725d6f8db9d650d217c2
║  076d4403ed9727444ed977c7f20f416f564ee99fe06101e6363160e9d601aa64b71483c072fd22a25ad27871745d8f422dabd10b483c0796a2c62f5e97432f6d
║  88e9a628343be4070601be9db7c14c629485c10d23374ff3e0a0d6e64198bdaaf650bc7587740701e327f3b393d208b82d2f27c8b88f1bca25192ece2058140a
║  af22d09e7d85014282e8e5cbf0151dd23d7cd777e968e7a9d426e8469e2488b06e72785757e284ff3dfad9773248cf29e0793e582131ca78c59c7d8c540acd55
║  606243e5079f5480ab5417805692470a26e44805657b01429b0118d59bb5ffcfe62b88fcaf377838eaf18f0d49d865dfeac5ef6525570e89608dfd4ffebf98b3
║  3905c0ba78a29699cbbb14d6c9b357b2b19d3d95fae3949297471865d2b84f9848d393c24fcf31cc94a20fdf42c56669af50c71c2be7eb9faad6d7dc8b8cd05f
║  0e1e31404e6d75a4afcbd7dafb0422ca0a3e5277898c8fadf60b2e839aa5a91556849fc6dae0299ab0c4e60d33535f629ccccff2459fa5c4e200000000000000
║  00000000000000000000000d10191f262b3439
╚═══ 1 ═══╝
*)
