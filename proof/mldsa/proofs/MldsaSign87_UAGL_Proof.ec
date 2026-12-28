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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e09490c3ff952c0ef0845bd6f6ab2aa34806e0920a512b264b9a4a039d87ca29fa58d2b307c7292eb4c5cb06de66cf30813605b3a113b7020e108fd5685dfa0a
║
║  43730e47167686f16dc77b4ef0150c0886c0c4ba41676c77afb1eaabcf3fd2b0c9f9cb731be9c8d7a6b1cb15102a60b45e8eb33aeda6ff90228015fdce274648
║  4b27b97d417d2b1f597442fb4f057a1eaa7aac3de83240447b7035760957acfaeab2bf44b306b9686535a712af4f22453ff78737c4fe0c44db33737312e3ebe7
║  c805e8d08cb93f729c847fdde100430c44f3e6448920acb2cde931f1add06f9fc32c3d7364474b147e8a80332ac0ad14a0ec21f2a1c4ef93b6038421516c08e2
║  e717e47e215870b8c33ebdbf7aa3f167061de416f58bbe1876ca43a0142c6f9421edfffed9ea397439e37d3dc2b079a9d2db2bc9283460c1bca528f3b2867ac8
║  5266d7bd9cfd86d35d2195cc3e0cd4056e2e0e91e1a9de19bf75d5392db43c18fea2ff67d1ec772840d8f27f2cf9a58e8dc62ebb1ea2af705f2c36c1e2917e35
║  5870b273483214f7d8c8501eda716812c9d20e3535ce5326ff739310837b36c65d7e6ffba0fbfcb749fd2952cc116fdbe0bb212fe46906a21b30fac592d0f88e
║  69904b7be85af886005e121b86dad3ac0965851bae03d203eec3306667a99592c85a482c9267c3d6f3e481a4a90b30362e95db156f2b78af31a7b575abe238fb
║  ad7528abef51f310e393cab0dd78d25ef2d547cab79edebcfe15caf9722570da2cd01523d1880b4a4b16c2af245ace21bcd420166bfbc7901b6898ead4ccc4a3
║  d6edefb1a87ce87fcd839523b3ba4fa8e0d4cf5c8860ba4b9e98140726cb928092c1ef666915099ab7193216807b5b5a5e2cdbfbcf1cb7688d92b4976131fd36
║  e62aa07ae6ebdc4e58558398784cb814e372414412b5c0260016820d28698938d4a0394e1b54bd7e3155f39d1c824167bd2c8bef03c1d4f0c00bd23cd16422ea
║  f61cfe6a89e40b84f53a0689eaab6d83681d4cde73cddf0cf69637629552ede6fee6aeb5cf9a4cfadc66e216727c19649ff6f081da3a2e7bb14f5cd7d056a5ea
║  6014eeb62e36ab15647020cdf2b0a8bee21d291438c02528fc3884fb4caff07da62e55306328a38fbd6507e2f16e77c603bd5e068980139fa47d29aafe8c0d11
║  f7f6b16d0db15f54b139d7661c8a42f417f778160a2dd66a26810bbe87feca3a3078af3ef1a14f2d226b08cce87f46f726785e19f3d7bec44dbe8d1dc131d5d5
║  72f354f10eccbfd1542922e90196a155fbef570a3851056e4c39ad6439781c164c375cf4799f4cee7ad907ea97bf82f86d0acd5139837e8aafdeee88931f0738
║  cf4cc1716afe83b528efe4c283785b126b18e6badee55645831b8584b263fd49112a6d42d8bebd22230ecea6679d3fda2fa46c0563a69f32a76468032dc6a541
║  986245e35fc0fa0035904d03bf3ef0411aaff7751f7ad31fff32a001d64402c08eed37b368cf0ba1778bb4fcf0be744dd0394b2071b581fa7631290a4c8c7cc1
║  a6512410d05f0de687b469edfaf7fb339e382b55ce59c0bad0ccdc8d5ac01da44e72f964b809a35e3d02ef678fa6d88ef5c6d19483e5cc42134f89a686f327f0
║  c451313f2540584021a9db554a65772b3e74a378b8e0dc6445afc2dc569d7e1c9faf7b07bf129d84502868bf4130a9ef1eb6fdb9790189e9f0521d5cd2065563
║  68f93869edb5e2b48fe7794a33fa83764330b04fe07ebe33386cead50bc1e7b2b382578505bc29fb71d6f2b370bfe2f580e49ad3a5a6d5002962ee9ec4168029
║  8d4e025f960ad8799ccd324af98fbb72eb594b395cf52b0686d4d51a5a5e32b1b487ecc89330a05f7e5c60d6f3b785f84a5dc913ad597c7c57dca3946b27a57d
║  02ad675a7c40dcf747e18063fc06acb929a1c0197591a6732117400b5807e8fbce4f6df5b87bab3948947c8cf89a3b1f94d8d3ab8dab806eba25660097d633cf
║  a5fa0e0fc8a086c1bd8fa28e27e0f96d973f3080b1667622d19813bb6e08a528df1c7169b2811f5a285cd11b3f88f23564af3913e9df4da66ec1422fa543aed7
║  56871c88064bdba0cb4cb951657ff502120fa1ba61e3357cedd94150cb7a9e13090f51a25e1159de84f0b55941477f011478754bada6c7c70ce6db421bf70f21
║  e9faa191b6c9566296401b8d90bb8a4e7b485bebcc44c74ae5327cbb91b4e516d9dfb90e7d9e52d94840e8a7912d58c1f77d60d3cf08aa2edd1a3ff64840b101
║  4d663b1534bea2b6ba5d7ffb091c1e51270a67244658802add589f7e71f327698c4d7fe751d401c0ee6f5c081a904f4786423a3a46d2b0bbd18490733ae8a31c
║  84b57486355d5e48dc6468f6aa46dae0725ec4ffdb602ab92e24f0f1c6dab945ecb829052a8defd59ad453459548e0d5d7dbf4587c58c7c34f4bba085f5525c9
║  8ed3bb109331ad9db8c1c9c775418ea8248175fc6ac72efcdbca3b55feeaae8938d07463cb6e0abe642d87351496e56ff3c1aa2db35f0ac1d14176ac9b4eb279
║  25fc861f7b6009ffe550ade91f1ad62d6218e8b504c6b7cb1ee0e15a1c2af38d83ab937e4cbd66a2ca76f0046b355f1cf0f9ef53bca76fce846167e68e8fe6a0
║  2031275c1fb12c22edf20d49a9bd5a0776cbde4ff4b1e7029e4a134236d5e5ef1827b1d2bf795aa19bd881ed65e1a3da5c5f4e25f6d863ae20942da8f455dd04
║  661d5e9408c455a96d1b6e48b618f6fa12efd065a91740ef4a577ceb6e7bfd922466f1641a8f62012b9ce0f2e592a106fb16df9e8c879e565b95f2c7c3ab6e19
║  b3c7e19a58dd2668e6c7f717a71f9da7917d8701907cab1da3c9c62ce510c381d54a036e80631310da0ffb93965fbd880f94c83a51646fabd570654f2b4deb88
║  6ffc018a7940586d6944f8f84bcc21e927414d3875a26009824706363089fff21254610bf76c67ed4061009191eb5b827de7f073ea034069186e7a849c63323f
║  153e856327eac9890a1e08171e0253dfaea62214ca66cd1f4946c3aa32f3233b0c68388fdf3e92ccc0b82f87022713db259bf94019e70beff26220514a55afa8
║  e180ca80661566a68600c2cc5cd341c68051029e6314c76934b4be5711172e65244023a10fc0b86c67be86340dc7820162ac6cda4a18597cb37f7adf6bba862f
║  9ca3e565b87bda73879b9b4fc92aca3f40a5f242caf1ea5091a7b2703ec194bce47a48318d78641151087417abb176a48a9f49197e545e83b1197cd1b4f6dca5
║  4d58e34af17a714aa14ef90e81b2231aa6e17439be6e1d563d2b405a5dad6304f59d18205a33ed0f8af78ccdb0d71eedbf56f73c21e115fd195533a2d81573bd
║  e4b3f61cc41f5389c9949217aa5a6cbc92ee2320a8250fdb53edcdf6cb9e06c3a8cf3ac5b84fd239d78218db089ae15cf4062057ab612c523114ae879df0a6f2
║  484d6225aa3e95f4c60beb449e712754525e0a3fc8d7723023ec9d473f170265c0bb33ff4c3bfbb9bc28d971147260f012a223636ab445090d5fb3268e65cdee
║  32616f9e56aff4e80cba5913fcca2c4ee6adc791caa6c34c94e65443757441fa3526f7cbb91c5c613ea8b95d0eef055097f841ad386fc068284cc893dfb80ba1
║  5b7183fb847bf564803b14df2015d51a2c8009b55e5878558647a6682b3d36243bb6702240849a99470dbbbc2bc0590de8bde50b73d4a6ca33425525628b04b8
║  dd842f9bb6464dc61296f04fbc355387667e565bde4257914443c81b388c0daec8839c791b1d7a15f69349692ce512fd6e1c2396cd6ae863d4d63cc922ece864
║  eea183df64313c9f2df04e9387c06989a7751e76b216dc845e922129688ec85d69cdf3dd89f41965918efe3984637b8b6ae7cc687a6ace59577c2b28a58edcb6
║  4f2620a83deb2f34655527a1c4aad7f1784173896e45e79b3e1b3f6ffc0e9604ff59a2d942bdf874845cc9ea190c36a64479746593b8baf70c69470ce4af8d4e
║  7fe8ab344b5ed9ea56e95b7ff02fead557e85cf06e4d33d41801ed40205373471070eb458d91d9b91658492877504033a3da82983ac39cb3d8c5a9225a56b089
║  944ae816037fb08abda7f72ce7c2c74b7c64dab8b8f16a11f26690417f8812214683db96e0333bd0da6559a05d86c356dc80d25d239bfd7d5b5cac7db34fcf54
║  caa87dd9a2b049949473d2c5eea56f4fab8f6b9cbe05a89b769a8f5961f8831bcb8a03ace5f831df9a622a449265134ff0d22e44ea8db977f017c7ddf6352485
║  58afec5882b44a4f80f33a2f49c19b6ed74fd92dd1b52124279ce961835e626fded3c6a5dba36fb7d5ceb504e85076a9d8b4f4de420c449cc669abd501c62c04
║  b0090b4ac82ab70c635137037745cb76e7bbeeab1524f391f083a5265adce7e8e1dbdf851d71c4e86929043c3f5aec5467a0d748ff6652ba7f415537073aa6b2
║  311d214e554353e4366f33c2b7bb6ace11a811308176e0aef94566ced3d0030288ed4fe268aa3c31b9d4771fd26fc0e39801962bd2628122ea604cb77d47a1cb
║  e73e20a8414b5c990928f5d6c572526dd74bc42e3f74ac2817bed473a7a95086e9135b2ed29e756ca3d4b2f46e9150638516994c33f4edf869536ca83e208e72
║  0c0f0550f2edb349fc7954c8d346c46417cfc8fdc9d71a21b437545874d7ff36279397620bc60c9ccd77feea5bf0e93bb898d45dd8b918253eeeb7fba9a0a050
║  9ff70d10fed64ec7933b10a8a9c463c3c4a8fcf9793bba1388eba6eb1959bf26e35b30451c24b64981307b51f86e3be76128c0459925a5cccc9d37a6b046cb16
║  e987f07fd090368e35bef29dd7fb0aa46ee8d31a5aba8cc6291eed0e6ae4af9ecd43fea7511332b0dcd86f95eed27ec6a775cb28e085620f2ccda10e5027e5cf
║  f848c4b3fa12d0dc0156c36ddc1b43b3b788cf5e1db27847edcda7e01fdf6b2490afd8da0c36251a93117257b040fc7fb830ccb56cfab9fdc7dbc5060fd998af
║  f3d5a40407b001d8bc2cab8fd35e27660a586f837d26968d7c919d4582eb397ba39b13407d78fab983a73519fa826c5d3aa9fef67a64333eb9b0d0acffc93d82
║  c94ece0ced8f4ba07ceedf412ed3f19ae28c6e5ffaefb8148d318da895e6e32b78889f18495e5f03c9ab84d192eafc8de1d25c5995492e773bd6dd4a55849e8f
║  2ee548835d4f3f2ed7490f7b0061345ab52154b1cf0b1d37ca67137cbefb8f4b83f54e9cb2dcc80399bb1fab13099108bc879984f30a15529c5ffb63b7d387c0
║  b7b8bb5c9b4daf12d281817cd6070536358c9c5c7e73797e9ee506ec762332ff0e20a27c40ca9ac394b56a52cb9948c3ee544d6cb226531be08bd1196f812edb
║  142278072b9227a83fc29f0ef3438b5c43414d7c15c4ffc0d841ea0e32632f95ff4d12e559ac33ecc59ff3c6b8308cc459333a0a9a09df778e099e204c1193fe
║  0107cfd44d0fcf982dbd14c6877a1bc769bb05e4a129ea579e7f027de4f5be506d32c87f00f33638891c30a53eb02032b56bd1dec0515eb889e50349744783bc
║  1b54ef203338120b7d15f9fededa15ec0d5e84359b44913c0f4de36309523a9c203536ea82096a3214560a5088f4b0d08768996f9ad22086a44764450dfb49fe
║  b8ba3cf482a97c88603b1c2cb6f382fc1fbc1cdea62f624060a281cb468fa872c0ce3e70a7fe4bac37745ad2dc58cf097bad43505904f16b154ef662ad95af33
║  c98048f5afd47cfabd811eea5a169d86e3713ab267927d80097d1ef0f4b8e5f10608f76622cbb8a669ee346741e54e93a6590608b314324350993e4dedb11231
║  a4371f76127dbc4a2fe30ddb2c51a3dd735553c6d255cd37a8565f3556255ce5633d0aaf8fb89ca4d9364944b8684aa80476a88cea65176e7e7703424fb48e75
║  63f45e02584dd1fb28320e7c59fcc96717e32db0872cae80820377cf1215f1709c5d1ae50c359e74a7fdd201acb39fc557d1456a408d0c5c7eeee1e8677f65af
║  72df7ff80737f2f9fca4b9c96448007707009a13ea46b6cd2bdbafb7372f1c467570b3d5e3477d0f0cb75fd798bb2f840b3a22f4b6aa0c961f208f719929607f
║  94d1539f60a608f3c52d7b1ee072e90182d851cdbfca502f03cc7bfe0fb2282d91e75df05cdc47b5d0041ed7003ecdd611148b2488ee37414e945b4c8f4f0a01
║  7317381cdf75ea9c60f95563214408ca452eee5f6293e24d8a6bedbebe4379aa620719696a079efc5405791dd9732eeb60c80e80b575265435ba5ebb6f5ea51d
║  e7e0245f0e12ee58ef1cc0e34f3ef073fa4f16a5c288a6a4b34dedd449076f3567df361b241107ca7eae32e645dfda3006f4c92c2b0a0744b80df983a59979d2
║  57b7a79a10562e54153d89132c81c47e0af8ced26f9d40802b014df7eafab2805851525ffb7daf4406c21d31980d949a161356af3b2f39ac428ed9baa59eaa52
║  969ee461b91bed6bb56679ef37b22a486a14fed7ae53f2a083ad518c9598081e5dfa8f7761297b69c0c3078dff9435c81d842bdc643eaad99dd40c879c09a429
║  268ab2cb39525d6167778be4253facf0fb013c80aeafff1240596490911f406f9fe6ff006271acb6d9f8080b89b3c3d2d7f2f700000000000000000000000000
║  0000000000000000000000040c11171d232a33
╚═══ 1 ═══╝
*)
