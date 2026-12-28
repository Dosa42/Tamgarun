(*
UAGL ─ MldsaSign65_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mldsa65_sign_mu against ML-DSA.Sign_internal (FIPS 204, Algorithm 7) of ML-DSA-65.

   k secret key, u the 64 bytes mu, r the 32 bytes rnd, gacc_65 k u r n: attempt
   n passes the four tests. 13107 attempts keep kappa + l - 1 below 2^16, the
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
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaSignMod_UAGL_Proof MldsaSignHint_UAGL_Proof Mldsa65Sign_UAGL.
require import MldsaSignSet65_UAGL_Proof MldsaSignTry65_UAGL_Proof MldsaSignTst65_UAGL_Proof MldsaSignEnd65_UAGL_Proof MldsaSignAtt65_UAGL_Proof.
from CryptoSpecs require import Keccak1600_Spec.

(* the arrays, the global objects and 1472 bytes of stack: the arrays may
   overlap each other, not the global objects and not the stack               *)
op sggeo_65 (sig sk rn mu s : int) = 1472 <= s /\ sgeo_65 bA_65 sig sk rn mu (s - 112).

(* 13107 attempts, n = 0 .. 13106: the program stops when kappa = 5 n is above 65531 *)
equiv sg_65 (_sig _mu _sk _rn _sp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (m0 : global_mem_t) :
  S65.main ~ Skip.f :
    p_sig{1} = _sig /\ p_mu{1} = _mu /\ p_sk{1} = _sk /\ p_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sggeo_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint _sp) /\
    bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u
    ==>
    (gres_65 k u r 13107 = None => res{1} = W64.of_int (-5)) /\
    (forall s, gres_65 k u r 13107 = Some s => res{1} = W64.zero /\
        bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s) /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309);
        (to_uint _sp - 1472, 1472)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
case @[ambient] (sggeo_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint _sp)) =>
    [hg0 | hn]; last by exfalso => &1 &2 /#.
have [hsp hg] := hg0; have [fp dfp] : exists fp, fp = u_sub _sp (W64.of_int 112) by exists (u_sub _sp (W64.of_int 112)).
have efp : to_uint fp = to_uint _sp - 112 by rewrite dfp sub_at /#.
move: hg; rewrite -efp => hg.
have [g0 [g1 [s0 [s1 [a0 [a1 [b0 [b1 [c0 [c1 [e0 [e1 [dm1 [dm2 [d1 [d2 [d3 [d4 [d5 [d6
    d7]]]]]]]]]]]]]]]]]]]] := sgeoP_65 _ _ _ _ _ _ hg.
proc.
seq 4 0 : (S65.v_sig{1} = _sig /\ S65.v_sk{1} = _sk /\ S65.v_rnd{1} = _rn /\ S65.v_mu{1} = _mu /\
    UStack.v_sp{1} = _sp /\ Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u).
+ by auto => &1 &2 [#] *; do ! split.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_sk{1} = _sk /\ S65.v_rnd{1} = _rn /\ S65.v_mu{1} = _mu /\
    S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
        bytes Glob.mem{1} (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB)).
+ call{1} (setA_ph_65 _sig _sk _rn _mu fp _sp k m0).
  auto => &1 &2 [#] -> -> -> -> -> -> hs hk hr hu /=.
  rewrite hs hg hk dfp /=; move=> mem dn safe sp' vfp [#] -> hdn -> hs2 hf h1 h2 h3 /=; rewrite hs2 hdn /=.
  split; first by apply (frL_L _ m0 mem _ _ (frL0 m0 _) hf) => y; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ hk) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ hr) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m0 mem _ _ _ _ hf _ hu) => y hy; rewrite /outs /= /#.
  by split; [apply h1 | split; [apply h2 | apply h3]].
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_sk{1} = _sk /\ S65.v_rnd{1} = _rn /\ S65.v_mu{1} = _mu /\
    S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309); (to_uint fp - 1360, 1360)] /\
    bytes Glob.mem{1} (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\
        bytes Glob.mem{1} (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\
    bytes Glob.mem{1} (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\
    vr Glob.mem{1} (bA_65 + 30720) 5 (fun j => ntt (lv_65 (gS1_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 35840) 6 (fun j => ntt (kv_65 (gS2_65 k) j)) (-(11 + qB)) (11 + qB) /\
    vr Glob.mem{1} (bA_65 + 41984) 6 (fun j => ntt (kv_65 (gT0_65 k) j)) (-(4096 + qB)) (4096 + qB) /\
        vr Glob.mem{1} bA_65 30 (vA_s_65 k) 0 8380416).
+ exists* Glob.mem{1}; elim* => m1; call{1} (setB_ph_65 _sig _sk _rn _mu fp k m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hdn -> hs hL hk hr hu h1 h2 h3 /=.
  rewrite hs hg hk /=; move=> mem safe sp' [#] -> hs2 hf h4 /=; rewrite hs2 hdn /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ hk) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ hr) => y hy; rewrite /outs /= /#.
  split; first by apply (by_outL m1 mem _ _ _ _ hf _ hu) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h1) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h2) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h3) => y hy; rewrite /outs /= /#.
  by apply h4.
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_fp{1} = fp /\ !S65.b_done{1} /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309); (to_uint fp - 1360, 1360)] /\
    S65.v_kappa{1} = W64.zero /\ S65.v_accept{1} = W64.zero /\ cinv_65 Glob.mem{1} bA_65 k u r).
+ exists* Glob.mem{1}; elim* => m1; call{1} (setC_ph_65 _sig _sk _rn _mu fp k u r m1).
  auto => &1 &2 [#] <- -> -> -> -> -> hdn -> hs hL hk hr hu h1 h2 h3 h4 /=.
  rewrite hs hg hk hr hu /=; move=> mem acc kap safe sp' [#] -> -> -> hs2 hf h5 h6 /=; rewrite hs2 hdn /=.
  split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
  rewrite /cinv_65; split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h4) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h1) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h2) => y hy; rewrite /outs /= /#.
  split; first by apply (vr_outL m1 mem _ _ _ _ _ _ hf _ h3) => y hy; rewrite /outs /= /#.
  by split; [apply h5 | apply h6].
seq 1 0 : (S65.v_sig{1} = _sig /\ S65.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309); (to_uint fp - 1360, 1360)] /\
    ((!S65.b_done{1} /\ exists n, n < 13107 /\ gfst_65 k u r n /\
        bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
      vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
          vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1) \/
     (S65.b_done{1} /\ S65.v_ret{1} = W64.of_int (-5) /\ forall j, 0 <= j < 13107 => !gacc_65 k u r j))).
+ while{1} (S65.v_sig{1} = _sig /\ S65.v_fp{1} = fp /\ UStack.v_sp{1} = fp /\ UGhost.safe{1} /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309); (to_uint fp - 1360, 1360)] /\
      cinv_65 Glob.mem{1} bA_65 k u r /\
      ((!S65.b_done{1} /\ S65.v_accept{1} = W64.zero /\ exists n, 0 <= n <= 13107 /\ S65.v_kappa{1} = W64.of_int (n * 5) /\
          (forall j, 0 <= j < n => !gacc_65 k u r j)) \/
       (!S65.b_done{1} /\ S65.v_accept{1} = W64.one /\ exists n, n < 13107 /\ gfst_65 k u r n /\
        bytes Glob.mem{1} (to_uint _sig) 48 = MLDSA65.BytesCT.to_list (gct_65 k u r n) /\
      vr Glob.mem{1} (bA_65 + 71680) 5 (lv_65 (gz_65 k u r n)) (-6283009) 6283009 /\
          vr Glob.mem{1} (bA_65 + 89088) 6 (kv_65 (gh_65 k u r n)) 0 1) \/
       (S65.b_done{1} /\ S65.v_ret{1} = W64.of_int (-5) /\ forall j, 0 <= j < 13107 => !gacc_65 k u r j)))
      (if S65.b_done{1} \/ S65.v_accept{1} = W64.one then 0 else 65541 - to_uint S65.v_kappa{1}); last first.
  + auto => &1 &2 [#] -> -> hdn -> hs hL -> -> hc /=; rewrite hs hdn /=.
    split; first by split; [apply hL | split; [apply hc | left; exists 0; smt()]].
    move=> mem dn acc kap ret safe sp'; split.
    + move=> [#] _ _ _ _ hi; case: hi => [[-> [-> [n [hn [-> _]]]]] | [[-> [-> _]] | [-> _]]] /=.
      + by rewrite w01 /= to_uint_small //=; smt().
      + by rewrite flgA1.
      by [].
    move=> hh [#] -> hs2 gL _ hi; rewrite hs2 gL /=; case: hi => [[hd [ea _]] | [[hd [_ [n [h1 [h2 h3]]]]] | [hd [h1 h2]]]].
    + by move: hh; rewrite hd ea /=; have := flgA0.
    + by left; rewrite hd /=; exists n.
    by right; rewrite hd h1.
  move=> _ z; if.
  + auto => &hr [#] -> -> -> hs hL hc hi hd hlt hz hgt /=; rewrite hs hc /=.
    case: hi => [[_ [ea [n [hn [ek hb]]]]] | [[_ [ea _]] | [h _]]]; last 2 first.
    + by move: hlt; rewrite ea flgA1N.
    + by move: hd; rewrite h.
    have hkk : to_uint S65.v_kappa{hr} = n * 5 by rewrite ek to_uint_small //= /#.
    have hn2 : 65531 < n * 5 by move: hgt; rewrite gtc // hkk /#.
    split; first by split; [apply hL | smt()].
    by move: hz; rewrite hd ea w01 /= hkk; smt().
  exists* S65.v_kappa, Glob.mem; elim* => kk m1 n2 n.
  call (body_ph_65 _sig _sk _rn _mu fp k u r n m1).
  auto => &hr [#] _ <- -> -> -> hs hL hc hi hd hlt hz hgt /=.
  case: hi => [[_ [ea [hn [ek hb]]]] | [[_ [ea _]] | [h _]]]; last 2 first.
  + by move: hlt; rewrite ea flgA1N.
  + by move: hd; rewrite h.
  have hkk : to_uint S65.v_kappa{hr} = n * 5 by rewrite ek to_uint_small //= /#.
  have hn2 : n * 5 <= 65531 by move: hgt; rewrite gtc // hkk /#.
  rewrite ek ea hs hg hc hd /=; split; first by smt().
  move=> _ mem acc kap safe sp' [#] -> -> -> hs2 hf hc2 h2 /=; rewrite hs2 /=.
  have hv : z = 65541 - n * 5 by rewrite -hz hd ea w01 /= hkk.
  split.
  + split; first by apply (frL_L _ m1 mem _ _ hL hf) => y; rewrite /outs /= /#.
    split; first by apply hc2.
    case: (gacc_65 k u r n) => ha.
    + right; rewrite /b2i /=; exists n; split; first by smt().
      by split; [rewrite /gfst_65; smt() | apply h2].
    by left; rewrite /b2i /=; exists (n + 1); smt().
  case: (gacc_65 k u r n) => ha; first by rewrite /b2i /=; smt().
  by rewrite /b2i /= w01 /= to_uint_small //=; smt().
case (S65.b_done{1}).
+ rcondf{1} 1; first by move=> &m; skip => &hr [#] *; smt().
  auto => &1 &2 [#] _ -> _ hs hL hi hd /=; rewrite hs dfp add_sub /=.
  case: hi => [[h _] | [_ [h1 h2]]]; first by move: hd; rewrite h.
  have hr0 := gres_none_65 k u r 13107 _ h2; first by done.
  rewrite hr0 h1 /=; by move=> y hy; apply hL; move: hy; rewrite /outs /= efp; smt().
rcondt{1} 1; first by move=> &m; skip => &hr [#] *; smt().
wp; exists* Glob.mem{1}; elim* => m1 n; call{1} (enc_ph_65 _sig _sk _rn _mu fp k u r n m1).
auto => &1 &2 [#] <- -> -> -> hs hL hi hd /=.
case: hi => [[_ [hn [hF [h1 [h2 h3]]]]] | [h _]]; last by move: hd; rewrite h.
have [hN0 [hNf hNa]] := hF; have [ha1 [ha2 [ha3 ha4]]] := hNa.
rewrite hs hg h1 h2 h3 ha1 ha4 /=; move=> mem ret safe [#] hs2 hf -> h4 /=; rewrite hs2 h4 dfp add_sub /=.
rewrite (gres_some_65 k u r 13107 n hF hn) /=; split; first by move=> s ->.
by move=> y hy; rewrite hf; [ | apply hL]; move: hy; rewrite /outs /= ?efp; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* the extracted program                                                      *)

phoare mldsa65_sign_mu (_sig _mu _sk _rn _sp : W64.t) (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) (m0 : global_mem_t) :
  [ UMldsa65Sign.f_mldsa65_sign_mu :
    v_sig = _sig /\ v_mu = _mu /\ v_sk = _sk /\ v_rnd = _rn /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    sggeo_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint _sp) /\
    bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u
    ==>
    (gres_65 k u r 13107 = None => res = W64.of_int (-5)) /\
    (forall s, gres_65 k u r 13107 = Some s => res = W64.zero /\
        bytes Glob.mem (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s) /\
    frL m0 Glob.mem [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309); (to_uint _sp - 1472, 1472)] /\
        UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
bypr => &m hp; move: hp => /= [#] a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11.
have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
byequiv (: v_sig{1} = _sig /\ v_mu{1} = _mu /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\
    Glob.mem{1} = m0 /\ UGhost.safe{1} ==>
    (gres_65 k u r 13107 = None => res{1} = W64.of_int (-5)) /\
    (forall s, gres_65 k u r 13107 = Some s => res{1} = W64.zero /\
        bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s) /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309);
        (to_uint _sp - 1472, 1472)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}) => //.
transitivity S65.main (={arg, Glob.mem, UGhost.safe, UStack.v_sp} ==> ={res, Glob.mem, UGhost.safe, UStack.v_sp})
  (p_sig{1} = _sig /\ p_mu{1} = _mu /\ p_sk{1} = _sk /\ p_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\
      Glob.mem{1} = m0 /\ UGhost.safe{1} ==>
    (gres_65 k u r 13107 = None => res{1} = W64.of_int (-5)) /\
    (forall s, gres_65 k u r 13107 = Some s => res{1} = W64.zero /\
        bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s) /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309);
        (to_uint _sp - 1472, 1472)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}) => //.
+ by move=> &1 &2 [#] *; exists Glob.mem{1} UGhost.safe{1} UStack.v_sp{1} arg{1}; smt().
+ by apply sign_split_65.
by conseq (sg_65 _sig _mu _sk _rn _sp k u r m0) => // &1 &2 [#] *; do ! split => //.
qed.

(* ------------------------------------------------------------------------- *)
(* equality with the specification                                            *)

lemma gres_mono_65 k u r N M s : 0 <= N <= M => gres_65 k u r N = Some s => gres_65 k u r M = Some s.
proof.
move=> hN h; have [n [h1 [h2 ->]]] := gres_ex_65 k u r N s _ h; first by smt().
by apply gres_some_65 => //; smt().
qed.

lemma kmax_65 : 0 <= Params65.kappa_max <= 13107.
proof. by have := Params65.kappa_max_bnd; rewrite /Params65.lvec; smt(). qed.

(* when the specification returns a signature, the program returns 0 and the same signature *)
equiv mldsa65_sign_mu_eq (_sig _mu _sk _rn _sp : W64.t) (k : MLDSA65.BytesSK.t) (msg : W8.t list) (r : MLDSA65.Bytes32.t) (m0 : global_mem_t) :
  UMldsa65Sign.f_mldsa65_sign_mu ~ MLDSA65.MLDSA(MLDSA65.MLDSA_XOFA, MLDSA65.MLDSA_XOFS, MLDSA65.MLDSA_XOF_SIB, MLDSA65.SIB_RO).sign_derand :
    v_sig{1} = _sig /\ v_mu{1} = _mu /\ v_sk{1} = _sk /\ v_rnd{1} = _rn /\ UStack.v_sp{1} = _sp /\
        Glob.mem{1} = m0 /\ UGhost.safe{1} /\
    sggeo_65 (to_uint _sig) (to_uint _sk) (to_uint _rn) (to_uint _mu) (to_uint _sp) /\ arg{2} = (k, msg, r) /\
    bytes m0 (to_uint _sk) 4032 = MLDSA65.BytesSK.to_list k /\ bytes m0 (to_uint _rn) 32 = MLDSA65.Bytes32.to_list r /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list (MLDSA65.H_mu (skD_65 k).`3 msg)
    ==>
    (forall s, res{2}.`1 = Some s => res{1} = W64.zero /\
       bytes Glob.mem{1} (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s) /\
    (res{1} = W64.zero \/ res{1} = W64.of_int (-5)) /\
    frL m0 Glob.mem{1} [(bA_65, 109376); (bA_65 + 109376, 48); (to_uint _sig, 3309);
        (to_uint _sp - 1472, 1472)] /\ UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
have hk := kmax_65.
proc *; call{2} (sign_derand_65 k msg r).
call{1} (mldsa65_sign_mu _sig _mu _sk _rn _sp k (MLDSA65.H_mu (skD_65 k).`3 msg) r m0).
auto => &1 &2 [#] -> -> -> -> -> -> hs hg -> -> -> h1 h2 h3 /=; rewrite hs hg h1 h2 h3 /=.
move=> rr mem safe sp' [#] hn hS hf -> hs2 [r1 r2] /= ->; rewrite hs2 /=; split.
+ by move=> s h; apply hS; apply (gres_mono_65 _ _ _ Params65.kappa_max).
split; last by apply hf.
move: hn hS; case: (gres_65 k (MLDSA65.H_mu (skD_65 k).`3 msg) r 13107) => [| s0] /=; first by move=> ->.
by move=> h; have [-> _] := h s0.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSign65_UAGL_Proof.ec ◇
║  kapsam ─ 18191 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8dc92a9ad4b7f144882d54e503d7f0e64eac3f7f82835db9477ecbfc0b4999e210a1162e538c8f633cfd66bf12cb675c061d5fd96ee990b0f5700cba7190b205
║
║  28aae6129f159e75bf541f8be6ac8e3f45228a23bea61f2bb19fbd97f72cbc3676530802af777f48f14eb92723f4c239a93561c45f1ad2621ae750c993baa7d4
║  7e0838abd0c65945a799fff924d6f615b934acc61c7c58ea20c0aa2b34fab600af21e59971b2201e54bbd7f65097078c873ae2cefb92c2c87e9432145fd746e3
║  336612f35eaa611965825e6a3f565e71d3bfe08ec667cd8437e99ab3f1636e862a1e848be33b2b554dad01eedff3039d3a9d1440bda641a59424056498604056
║  378cc48eaff45b9ee3266e69902af5e967ce2d31017fd6e337e0cb461e4beab7dbadb98a3e1fb85b476c4e29969d7584c89210066f0c2492ec43e5d0246eef79
║  19a330e9c9e18e28670e63627ef7d74ea67d34b8af01c0a7caaa2fac16448061d58459d4641a0d7d03c04e51c3057e16054e4fb93769959ba0306c6bfd28eac1
║  5e09fff983fa39833b736b4379359dad41062c3085ca50b59cc6adb6af5f68837b93123aea5e54cf3479b8fb370445e7ca7bd72ca9fbc05ded37f70bb924b82d
║  ba8843dd26c12996801bbd0383e3f7d59a5dd638c8b4100fdc9577db21dbf244d35fd160db846fae1c32150e92673385153f0865da867c658ba69796f3bae701
║  c951fdf09d7f1223e09931256545dcbe4c3c65f0b938fd2044f66fbac2cfd797c683c8780b500cb253f332b0339a64346feb09bd200f9f73ff6acd57dbf92fd2
║  4673a59265e5371577523caaa28333cd3be82c8c0fae5f4462c8649f66f681f17cca954999613ca499ca5f624540c4b4518bfe57d1c7b0d71a5e6d913853938b
║  d1d36390d7e6a44fb0736e7f349c1a82c4bd97583ccb5c7ffecb5b08237f6aaa893bd20e414659fca79bb6aee5d1b83712c377ceaf256ce1687b1540db55490d
║  9c77d6f34b02cd6d9a76be3c45a65d47b68a0d7539669fd3a0074bfb3d212aa12937e816f912fd266e3f8d66c31a1ce9eba9c381b21bededc1f86a3911cabd0f
║  814fe56b3135cf05b01f5979af73dd825801b83ca36c0fd1b6fe3b767c889036d191f043f96f307100496daa8dee6e99e3576a8099bc59ba2149a2a691db2d47
║  e264dfd558331b967c49aa9f835735f9402aec7eec90fa59ea540ad0fab73b7005c4c29626b251697f6a0482394cc5c326ece0fa64b4b6b66c9e5908dfa52ad4
║  915ae1e9a69e32a2fe3915b996b02353d32cd1839a64a33af7dda61013f2bf5d6817453aae7b8bb061c8f58414e20245ffdb64f9df7bc861afedd7af62cb17b7
║  1a95c21f016659de2a84344c9c22d52fb5e9215711e562ed93a15c79bb2111bd528e965f1cd77308abd8dc5e92e36c329220388b21d6ca474a8597f653ae0351
║  8a41ba3cbe7e0aa132dfe2094a3b4e6b3ad5d3d58442ea523348a3e339e0c085c9b6f54755d7f95f3372a96b77b5d2d91e431a523d934fafe9848c65ebb70efa
║  9d315346dc8084cf5cd49c91e6a18071fb981108517f369cfdec75c44171ebd2c4ca4e483ea1b7b8c1352e5de53b9e927709e47a812c16111d47c8b68c8ca8eb
║  d28b0de9c706a9c12245d1ec386777de407d6ce321b8b2a9fba26bdd925f6c705feb985ade32426f95da1d7d1f50786fcb52819a8d3d1e6fd1d77bd574667cb0
║  22ba8ea8e09224c2da6b703170080dafe13e059f134f070f797aeadd2f2c03467cabc004feaf632c6967f17fe829cc659530b4d84821ac031a5f3ade719a5405
║  654fdca4e2a146e91ed56d7b0d637f1b027397df93a4a8c9a7328465df10d384cbbf74f5628416ea7fe257dbfdb2f010c66f3d6d44b80e18437bd54b25dac3d3
║  78ce8412c9398043068b9328b7ecd51afe4cf811aa55a1d28a80e3a8637c50e1616b32d9fc71831bfde67c10009941a6b95d8aeeabd8fbe8e285e814290fc3c6
║  dcb0a6218f4de5e101cf15b0cb939be68a987bed29ae02e999510b3bf358ac7544a1389d79e0474a2bb66603b4884543924da9b13af1ac32bf817a6d0c97e5ad
║  5d7e8dd308ba513191a52eac9749721ea26f6e0046797586a6705496fbb50cfb244e6ffc089dde51b9067ec17be4abdafc5c7289caf4e90bca29d1233b0a9c5c
║  44bad2057f7ff8461d8436f8fac269706d7f9f20af40d4521b64575437f297ba789109855c3daac6e5d606144a786e96092dac29953d779cb5d5d16e8c79c69d
║  9875fa3ab9da0e15a83548bd4b0f8ee69b45e28e1f269af237df9a36c7037c77a19696b9ccf9bfd533efd045a3b6198598f03d453e40d92c87ba5c17a21740a2
║  689dd61c51c967dff5f915ba8e276b30555a0bece515a4c289dd4ce6842d7545c1d45d99c0d0ed5d2c330c0512a4261f9967eef77e142a8873698d065d245446
║  77d288ab6360bb153afbb5bd300739f687a7a5b1c2d865d0a6463d6d714f5c97dc5b4d6659e7500b32d6d415f82bea748457c5622db08768109efd817a2d37f6
║  0faa2f35546a6b4daee3ca794bd6dd52c3e526ec574b40204176bbed142e06d94be5fe92e97714f4d14ebcb824ab93b5c6fcc50fbfbdec1526fbc4073d5c448f
║  04925c4fe63fe59ddd9390cd1ee426f62930977ecf72023f1216e6240638d19f8bec2b3ad2bf27c3c0412d47bfda62f74fe12838e2c91ac39a30bf995f62ce20
║  4df4ace82e7129b9468ec1d14724a98ec6d0f16812e4a24e49b2b50c5d8d411d4bb3e8d76bfc74b06b770b5a44ad725280a5ece82f85e3271f1362e1e0e2a64d
║  7146786f62b3c5f5c4a5b7c0851f6cdcb1bdcd6cecc15e4b847c4c50775a7dd0a6a988530294c391f4f1db7212314fa080a0c86ac0b10d0dfcc49f0618ffb5ad
║  f8d2f32c6659cfd42b6251cd0feb11da0466ff581d20a9a18053139fb76c6300f4b82939802cf20f3597ca8f0f514292907d28588af498de2e93d2d9338b8720
║  c00475d01ab1f6dfaea3eac776e69841fe1ca2b3f3bb41cb1c03916c89b678a4aedeffc164de2bcd5cac14ee970c5acfb9c5aa677ad0d0c2c1e72ed70bf087a9
║  5bb3b6560a63dfeb457776ba4d3c79e3b24095f3b4e14e5aa629a4a7554bf5e36328493c6d43e6cee5f0907b739d6f3bef11afcb6f51cf940fa2febea5310522
║  94f5732b3da24d9acae7217b71b12d8ffff4e66502ccc417fc5e2e84afebabdc17260eb1e53050b77f1c24d78b2354e23ac27ca9654bcded9e3ced98f0e6bae6
║  763c73f119ccdf84a56e88837eb5c57a064f2ff8a917401f2cd4ee88607467abd3064cb63f43bde77c96ede8ec26481030ab8a8ad295f62cbcf08d9bf88c72b8
║  e509ca1ee9c35508ba88d83da550ad8ad393f0c47711d9b9208ae722795f2f82341fcfdff215b3aa21d9e4d9993e2c6acd59f532f62c284c4941dba7462c67d8
║  595ac1079dcbb87a6a18bdd1c7e3a560e44cbd48276d8029d60e792411314681b546fa771f5a9ca1a4fff012fada84572aa4bdfbf7a720fada02b4bbca84b5b7
║  eae6a0d56377426ee6047eddd2be7c78ba11891a115c0543ca1ed47c76fb7034033e845312d124277af3211761d0d0efe0756b6d39555c2a08976fad5ea4730c
║  0994ae4695d11bdef8d04b28f2cb463090be5fb0319fef6c61a5fcb46577b60f80609aafb021abebc755ab30b1575fb8799edd8d35457f21160bd11b2453a0b6
║  cc190c41398ce8e156d744e7b1cf7c3b3dcb9a13d3402474c82cd666422a815ab3fa1c5aec8462f24f2da307b298d244e9c7c7eb3e4f60c4aa6590ec299d8df0
║  51e60b201728a88f265be4c70424ddc38a0f78adde4ef28134bd286fdd11cf41abe9903642598a53ef2afa66066760293ee9bd96b476112182371bd5f5fdc42d
║  13d43e3983d584487c5e863a4eb50b364206fae1c002d3afb6b4039e6d037af2c1968cf53f98efa2fd3489d1dd9fc080754dd8b7b460b42e78ce399e2df882fc
║  41b76ce0700571f5c7efd3d11d2aef7a76e452e96a91d94394986ff827422ce5c2e66183f36d2696e8ab318c03489dcf027f67c106feafbcdfa172b5aa036f84
║  9160a7e18fca48262f7016a67e827f83babe928e4f81aa223f07179c7747f5f70fff7d0d85c25e7c4dc174c541886c959784c943a7131a360294504467a10c37
║  ce282793471b4e29446859eb652630c8e3c32964c57f6321e5b70cfe6f071fc091198494f7a98db3615adcef01b6495a979afeace1db9f5c4c781bb7b2454bfb
║  3caf3145141e3aa8d77a7f9dc250b075dec98a55fb25308833935d3801d7753b63582e907b37333c0cc48721a213e8a263338f523f470791cb6f7e4c74a6f81f
║  239f48a07304b60dff0d3851353b302de7381116776c3479b32bba83366cba51966aaf8e58caef69ccf8544bb54d05c6c8aa35affe16167a0d706ca68891653a
║  0e7c6c45c00605f89c2792ee8286f7e49355f7764374fa28c5d5ab09695e5b38b87409c9f169233870c192d13a7b6240c15033c562b5c8421ed5eae13e1dab41
║  cba4f953e823e5f30bbe3b981fd7af4bc0e9d87af18554e6c4037d26ce43868ceb3ab982450136c78f48c7c14aef33cc7687187d3e5560caf069db4d271a9ed3
║  548c619c12466a5d36a724734b361b88dbdeb235df1e127566b509be179425f925200caa4989f477464ac6b188a3884e7e8a2341ddbeb8f89d1887e3854d59f8
║  4a0943d235aee0cb7e3eff75f248ba2bd04ded8abf2167e068bd9b89db362455a0bd075f9211e24735409a0d30dcd7805bb15153d00dd0125d100ce4ea231f5b
║  b36ca8e7c43e02567a2bf55197db97941fd98008c36683f85a1fc2adf042d133080593930c573a671ae9307958a8974ac7077294629b155ab142b6f4881feb5e
║  79366264a896348d4df0773dd55f36fe6e606b23ba0d48eb710800b2ecf77dee23f2493f21230340c2cbbd25784b6ec4cd7d24c13eaa96cdc7ee3309a1202b0c
║  d14f5661d7154a9da82d483190b9d11ec6accbe341d8ce11132544b0f637df80e1d1b29f1792aa5e52567ff2cb24a5b59d4b2f6a0a089a29bfeb3af9acb8c558
║  4ae615034be254a934552842c9f5afedbaa4ce8ca0819553547073ff7bd30c311a1850c2a23686947e48c02923d9f295dcd8377e6ebeae985e77baf54187d952
║  9d741e3b4f3e37b96fccbfbfe95817bad70cc97ae4a5c416739ceca1a0ae8fd5e4d37f5f8869778c3bddb417dccde3aba41ef6574ecdda845f184d36b7a90648
║  456a448582801e3e5c3d901f267f14a021f2eb515ca8d500d15a52265fa3ffe448fee823099321c2759f2a3dc30758a2623008ca60a6e95f87ea061d65a43792
║  6d02ae98c89ef945c649d672d22f8137a54760c79af397f79b3742c04066a609e311d1799acebd63c45747ac907e280e9f742dd5fdd6f6a537bdef40f7255bab
║  b7ec1a978be2915927d2211cc40aae76fd62ca09858d09508dfaa6a0c0909b6854bd5c6fc367d842c3f7f282b0f037b1422d4eedac84aa5983c2f42b3e673272
║  91b32866e721aa84e7de4f617fbd7091cec46f7c354685310e7c821c285ee422e4d1a96561e1f091a0a95d15b0653804c0cc400d1a9fada4ca45262b02c44f55
║  63c53b2ba46c2ff027950155a5df1190409cb4babe3c2520f7cc2bce087bcc27e37056864960b873166e0a42a3bb78f3d99bb74c845d57b3c30ad288acb09e5e
║  cd4024ee3f17e9c1a49f2ff49137ce834e3c2d7ac76f03f3e0472cabb7ecdd9c2393fe88efad51e4073290cc7005107eb04d168071f6557bdbc27d87993d1565
║  fa5c812ff15c753b56a5d111dbf32b97f0bb723144b3d4c77d862978f2d4acced4fe82415e0937d74c23f0014b7a072178e75b71738e1e85cc372413d78ab04f
║  e7c0858280530cc2552f955eb998522954fce5b2afa27dd75f0aad2fbf1fed447e0367c42b7c820cbf18b0c2623c13430d06a728af0dd01fe5c994963b27f129
║  6523406e24cc31959e37d777f72b1063d1c82b7e7ba8c46ec5db57781d5fcd68c9db8edfbc91a33c264b4563b58d237f6db450159d90db6ba314064be1273300
║  7ee7455b86c508709ba1d32249b9c02906b10b201fe4d3c9c899af9b943c494551cb6eebde079a40827b6f9d2a8af1fccbb4cfc6f4a0814f97b6a36575b24c90
║  f50465c6176356f360d56980a65e0bd9ee97a9b8d74f9d57346d2bf5e599fd6f8f40b24f0788e5a7cdfb730bed6af853009c5917554363ff2d77a0fe09faff28
║  b5bf62cde2f5108e5bcd929b4e2e4547984cea5a2e8750a3ef5ff0811dc599518358849a46609446df1a6934619ead120085cfce577e439c9a643f8bb5b9d53c
║  0f08b658ebaf66ee4a270256fb1173dd9cada7de908775f83dc3055d94e8fd9fa6982a1f8417705588207bde0bd856975e7f9518bee4cd082cca692b06e36d84
║  17e42acea1f7d7b92b9d958b3f997f5c1b9c8b0af6595a373c4c4a58cf621ba7a4cfd8649fb0209f11a18cdc6509603922b26e81726d8382bd98df0b8c74c86f
║  119db9c3d5daf02b3b63a0a6b2eef2f74e7c818b163957a0b9ec4b4d52c21c22494f517295c7041f5c91bd19384d648fa9b9ec00000000000000000000000000
║  00000000000000000000000710141a1e262b33
╚═══ 1 ═══╝
*)
