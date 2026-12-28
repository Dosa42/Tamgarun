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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ff427932457e3064b6d010f3e745874e34615c79dae89cb0771e7fceadd9acd6f6e221958ccbe07f4f73681e0c43915443477b0b9afb9a0f772bcf3b3d6d3002
║
║  875152d53d7e2df9146af1211218ad621506a9c052ba98084fc5059c4e63f3e6a07e363e8b17f7ff734a41d8ec19f1160c465539a4193ce8623129fbc65fe635
║  38b24380e92141b7f00b4bd32463c5688d1d6b6c0c6721cca3f1d66d9e3fe71c0c172eea89980a12975e559596b603e1c5317323c480f1558ce4d36bdbb35801
║  dfc4474bf17308e2b347053ab2c2b4290b7fec32f728a70ad34f633014322971bcc814c051499dd9a0cfc061120e490fad37edb1ac0da55b5a420ebfea8fd591
║  f7c85e13d617e26cb691b1d86945d033cb3acb710b1448dcc26ac6d1508a08db36e9b154a6348e927dd2a08747fb6bedaab48d66d4665fc5d2c61be895be765e
║  b8a40931ded295b76862a8389bec7fa91c49f100b593f9f8fb48e60957c87808b760c794785ee7ae6b2525a678a382cb0c81b22de65e7d583e67220403b889b5
║  69a56202bc5e81601aa9085ab42d6953ba1b6cca8ecf0b2892eeb2c687132a86c95e52f1be3637643dbc5e26169e2c43552f5609f9f681bdfd5f7a1e84d2e6b2
║  352ab66d03df57badcb02df148c661b929bb01c369375b90758d40b51861b1f3a7ea08d33209417df9d3e4e8d84b689e4ad7142189631115568da245298f27ca
║  a7dc2721e1c158b4a8f04277b2ca88e00665c224e02df3f5b811b9460e0024ddf988fd1881565f8c65464addf31d6a421f835e144aa9b0a170c9ada4da1656e8
║  b7520b081e81cd1f56c5e74019b2e1a2c58eb83b8f7d2e1fcf3a4d8577de7b8a5844a9e8f466b60f9dbe0ba9d904ea32419ceee0cf218a161b12e0d07fafd31a
║  5becef615796b027025f422bdaafa70f55848b4bdd168d73adaa69128ba154fc785b97cfb285780934d3f0f45b7bedd8b11fcacae710331a3a287163e6d86809
║  eb1bbad18b98f8ac7670e10e0ccbda1cffc46390cdca4391894e91312cd6db4f99526aa09df02ae772b269d0c2d8af8573e8a62b12f3e06d6640493763b79ada
║  df0ed73d62a3e045081dcd1c6b1eb12808195052d1ee357896527764dbd46a6c3daf502bd440bc7fbc0eaad7ffca3bbdda1c0ab3f2c63cad71b9d32876631b93
║  c8b447faf8defded2b951d854134a105b5417df829bea0eae17c2ff3d6b607e738bad55e5e3266bc79410c3136ddda207a2d598b2dedef0ebeb89b41c32992be
║  9554dda072bc0e43794779da3447dcc3551f8701617eca90d9ec1717d257b958a4613281a71bf0c32c92c8700ab58f96594c756d60202a84f13dd4def1067a90
║  4f0f3b6a54968ff36cd973e9a77c89e252970b11bf305b6165e3eb018a3850fadb6ab99308bdbd20b40cd5b04128e3b99b9e1087daf4bb212567d656d3592892
║  932619741b38e5da8cdb3d6b2d636a6d3da066c85ace248b00ab68fbb1b4a21602aa6f7b197498cb5a2b4d8913e996b8d7467813357df3b9fe1b01dc74489c2c
║  814a9706dde50b67d08b36ce90e3c2643d40664e9c8049f586027249f54989da7136b07b4eafc6e1e64182394ae811323a8ad60cfb6d4e9708443e35d929f57a
║  83d31a0af387944977e8307538015a8c1276e0634d7c18289b4ad0602653222f45da6e6d9ab7b90d64e450c191bef0b9f5783fff1deecf5046ee8733fcffc83b
║  3f4b7f0726569d4d8f78530baecd5b638d0c5d4c1856bea4caa417c95f55fe33e31ad4b35cc487fc26b6f7b615d3631fe222ddad958dffb7abaf7111447b1d10
║  fc65faaf54d0b18cbcfeb285f3d94f21202ff98adc848b7882a6115832d91f33ebba01a6756099787bd05e85087705be9a99d39c270af3f5c1e61728290ef88a
║  4cf68e275ec4ecbe7642a69be60a0756536994a45e76269c2cabadf5fb115fbbed7713a11af0fc55cbe58aa310c2a09f5e91d5dff0a2ab4bbcf3df4136dc68c9
║  47e21683cd81e6f68db4182b69d9a1ed944eb556be5bf49fc8e50dca1b4d5d072e29d4134da66c5dbe87e8331d31aa1ed25997407a60fabb4069649bbf8b9078
║  2688ff62e4b99e57a24227a2704b0f1998f872bddb3f56f90c6767732303c357f8ca4994af792f7a6d621ded4555643c65d264c2d84b9bda2cfe1b5890582f23
║  3a0d3540dd1530eb8a607a79285239c316bc26638564200b8593541c436157c73e2eaec28cdf31bd1dd73e3525b5256b173052f55845df8edbcb7a81e53b018b
║  caad2f84db467def71b3b626989d3b1984ebdbd0d8b059ec16431cf4a45b9026e2fb54984f9fabf6b95f15e79c189d0eed7b58df1e340ae3c846d59f15b04474
║  b8ffc87dd06298081639297f2530ba23dd9cfda31424f9dba0b2504c074207b8e3704d008ec7e72067d25caf64c198b9e0947e36d18775b9aad14354e8dab466
║  7977900df06e89b7b2e4db1d444b077583d839028ab982e82a1f8f9b8c1f79db2d216970dbb090981883c0d5875597dc8b385e6f8b2229a013318cb937e4bde8
║  c2173f3048bee175d23cb8e396b2ddea2ca905672eb7e86540dba90b6af5e250373cbe0abf0f745a5b85db0bd4e991d36724a4c1963069607e7fc9dd4a4ddf87
║  9fde66a57fdb8a89cf2f3020069145cdbff59ad821daf4bb51680ceb3d8ab6924db7c859a60d55e1596146ceb1bcd55fc54f2e746f345bb91b1f625e6c3ec223
║  3f8ac77f3aedc84d0f65e4e6146d058768206197b12acabaa181c75d1a8e97b26c349b21f7f2b4ac05cd9e50e9ff5e2ae79884c99bcf380cecf63bd8bf9d5ed6
║  9b125a53594602fe573bfbb17ebb019ab9e7dcb6e2bc34039395308cde2295fe44b20b7004a375eed043926a2e1eea5ab8b216a5c4de820538be17f9eec20e2b
║  c6c27a2dd9ea7fbe44a043e7833700e78e673404b3ee5a4059cb32e5fdcec8fb15bb69fb5c063e9639a5d7ddfe1128f1dd1a80b1bbe78f7860ec4bf64a1f8e99
║  3810403d460b5b53152695cd5dc0c3a570e57baa4c1f2c00766f051c9ab7aef370ca46cf95577a4e75c6d899363d32a27d342baba42f6ff3362f3ac9b8944c9d
║  48312d1921cbc4c792bce870f8067b9cddc05c518107150d69a31a7792a1304dd442fa173189d61677784c9a68258607a14b9862e2b4d193126362e98245ad85
║  99955765c9fded955c4618d165c20c4a5c33ad7fa7a78eaedcc4f011009e4ccabc0a2282510145b463db6509a5882518aaad1dd19c43a762713f78489a58a9c7
║  cf1edc783c9ba6c281240e5e9cccb08290f1133ab12c42959844435ca7aac7f0622f1992b948b4e0f2e52020f1b07099790c7cfa792f332ca5b0015f624782d9
║  d252764945028b38a19dd05ce596f7ce13cc85504e8accc6aa9e53ccc7c4d23c685295f650712843b94af4585e812fd5b127a51707266ef1c4f33fe5c7916fac
║  512a0d15f6b3398968203286c75881712fa0018e9ccd147a954afc957b0d85ffad9200451ca47c2fc45ac3c2e4157b06317918784731b50930045ff91e3eae24
║  1eb52e98b61d50eec6214c7a5d5daaadf8c80a120df0af98e2fb8c606e0730de3ca02a8433ec5a4818ea7246214387f1f62214fbd8582f3196a8d6eaea9de988
║  6d37730204b57e30fffa7393aedc83a7ce1fff01863cf64f937c9c0392cfdd8b17ea98554175b93a5913a223d71f395b4ad521c0042fb21750f88bb45b18bde1
║  4999bac8b6306b4101a88aab0ad07ace3f763e3ff6ebb22b925d6cb148aab80ffd479b68d17ac4b0baf61349aaa134970c7594e6df6f11ee513056325f660724
║  9f72340bd80e74479f786595784e95d2050cd979c83e06e5cdf7d387ead5f1cee03ba8b74eeeee76784afe7d74edff0079c4f2fe221387c95c10477eb35e5e93
║  6efc1af462c66ca84182a7afcca30312309761b7e66c31051791c00fa8fbe837dac4c0a41987bdd364ba85540987a269cd78535a07be4de0c3bd32a64ecfb75f
║  9e017c366b559ab87d707cafeffa86c6c642f8e7605c14d31badc69057c598541bdbbf33ff1071d3028141c55ae98e8cc3f20ecb2a9c59b8755adff3f5f661e1
║  29aac8e07247ffba94190daed8d679300fa652c9d61ce1ad3932f73f415ad32329cb36f29dab63aa04174b66739586ad5884c7eebf4525c173017cd16423d88b
║  0f88d1c963ed3dfdad0fb8dab4e2d16c7aa61e4be811f399d233930842ab022205c50541e2d485d9a8e581411b17ce43fefcb45c424ff4ac682a905a6f6ca75f
║  e39a38c8837c71419cf5a295d99e03503502661e4fc4039ae1df684a58f9d79ead1a487654ca4d03f32db90e1031152a55a21f70367a3bd819faa8957cfc9895
║  466deffc2bca2a68925226bff5df81969dd9e6fe17b820104f5a34f33d605b5968e1a6f06a0a37855c728c1e73efe356f818ee19228e49ed908b454c2d634006
║  fabf3577176c77d5b8da4f7b3042a4dfa2fd8553c2efc14f645235dc97e295c607c775806c31cad219f1c4645743b1ee43c0dd8fbb1d75c5c7ba55d873904afa
║  18aa8211bc340c02b05312cd4f6193b5160915ad90fffdaf1c5227b66d693006cf3078df7dc11d2968bf68efcab019fc998c6df28fb3bf59edddb1b7e303a702
║  ac5c6cbb485b7e47b0291a1304573913a37eb6bf5c04f9357211d587d92f9deb1a69abc5377e708c62f51b9798eb5c8834598a26cd9240a7157491a510dde2bc
║  9cde4d1bfb62bae149bcdbb7159b83a080ec92018ad196a2ae25e2d3adb8fd8a03e455c2e8d1aecb0f65f5f1e9c0775873cd578c2330e9f9f92d171d26ce753a
║  d8d4fe1bbc529452b7b791c8312c92a812539a0efa31346f2810f8c7613589ab6591a6c58d547341e9063e197e6c88ed7f43b9761ad8755df2d915be4aee410d
║  1e5a04105387f414b7827df94257fe3ea91b9bc3f3cecbdc0cc127828f6a933b82cb618b5a68323b40959883fb20970b879c32fc81eb6c98174d809032029ae6
║  b687ddcdbb060640da97885ef23562b4f5012e10f56fa43d181f136dd5341731765a14a0eab652f47bf1baebb7117770a778193a1e3c54f11b471879887d222d
║  8d120f83511801891b8a0c884734b8ddaac4bf28cd3b941c2d458e6a97b70ccc59db103bc6d14635b282186a9490ece71499639caeccea38c39274d1a266cdb6
║  918c24a67ba96285813b33ceafdc504553066d5e34e3c5c849477ec328aea7b4cc11d75ba7025faefd93f3c930cc811224dcddac654895499ecbe7b6619f2d90
║  3682b668dab2f7d45d444f19081b2fcd92d9957fdbf5936e1ee466fb19c6b5969aecb0e615b727f64225e4c4867a22b0a5bfccb3629dbfbf13a7fc96dce65914
║  5a5af741af37a0da5a5486d0b6dfae16791521f4116fe83445f69a38afb6a48b4094a9942686ae6e2b855be10918351ce6841f9cbc3ba499903502ef911872e8
║  21bb1356f05c7332806b69ccdcf957c09ddde67f6e76143ade057cd8c1079517079bd733c1fa156126599b9ca21a252c3fa08b0f1e22a86bf37cff627d4e4c86
║  2d55ea17d233445ea65d2925f4bfb25f0fb0144a7d38c20684ea8851ddb72af260c4064bea37c679aa231a09dfa569c77505240bbf7f29e60018e6b97989edd2
║  a9b13890b0c5320d5a2661b1fa5d34900abdd735792bbdd307eef3737216a2871570e53483d6befabc8d2db34e30a9bc24ac336155ae7e2d0cfcd49119a984c9
║  c98c6ddf27113e96543c9bea061ed6d83135f5bddfc5cd6e81b69f6d49099e70b7fa1d8dadfd307347a3a0534a22ee00514943ca399389e700c90a1d670de011
║  ce2983153d765ad8a232d3b323568885a61c22bdd1391e0d3013d94ce7fe05b0d461b37167cf29de6138efca811e229328d21f275f0a2de6c58d44d757edac97
║  9a57b3f2ef6663c880118c0684d91541b2bde5f6527f3a25965c457b880d942a360a2f2721ab827552b950492134504cc8cfd836405dc7991609dda9d2fe1508
║  8f5f520402f9a92ac7ba202079099647dd68dba34aa17a524095748fb35693910575298479ca4e28b4d512d6da94d255fc25e23f0c0e8a6f71544bcece57862b
║  933852ea6f4c6a5832330ce9ac09acf79ebf161e2411a594f9ccde723b36dc2e5ed753ec5ebde26792c22fde04809dd434fed0e964db01fa92369ed1ed093772
║  3f9664652ea53df0619b7854155a5972b8ca121a954aad7856ccf32379e42c8da2210394b4790d97505fb71e12c3211068e70269910fe7feb803320d555fe9ff
║  8596795540c02b6fd2176dbaccd23fc52044c1fdd7f1acd14bc404d2e8ffe3454265791ec81a130a27324dd19b3caa8f803622356763be25b63ef82b6dc75d52
║  628ca7c0429da4b9380db5617d079074ed300a922905c6524e7ba5e1815d91ddd3f5f43cd2174ef91681398ed81214e6c237545a6aef067883b99b07b8378992
║  a0b85cd41fee3a7b5c0e646b0b36f70f97cf32e9606e6ed5e4f270b4f8384cb19543be9b0163833b8d722ee9348fff89bf77356fb7bdf580f23e3da89258b594
║  132a72bb12304c6176a90240425761696e7ae2101e6a75c9d8d900052f3a5b94d4f538454bafb1c3c7f3fe141d21253390a0d200000000000000000000000000
║  0000000000000000000000040a131a222b2c33
╚═══ 1 ═══╝
*)
