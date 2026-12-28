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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f4a13ab758be653f83be86e292d7dcf7c33093d0af178f685da1496a36f875cde9b21169d41ed1b3cad86d4d29099b24584bf3cc9a9adccbeccbfc582a97f20f
║
║  91dde0f8567a4f346f4cb7b0321f73990a7601ee5e90b1d574c9ecf50588c5afc462f52943526d454e6efe18a98df8deafb313e5b32e2957a1666a01a54cf8e6
║  93dc5d47ce8b6a9150396ff0b73bcc9b439915b547e8d355961d4506fe360058776ec9ae0a9e97795d92de8af29267ff2b2c9413aad0b32e569b448cc99fdef2
║  b59684d950785fe7765e19eda452ea0bc7855fd3fa6308287bfb77f8c20d00912bf8e73c89e99f65686cafe396bb3726bf184cde71046ac60ce7ddcc4ec2f351
║  1e57d461af89a3213858ceece9ee8adba60caf51faf5d3fa5498098478170967e664fb26bf42ea42c4d3d19a79de4d4ebc11426cb46e670254b39a1e6c3419fe
║  fbce272f652ddc97b74834c0dd80605b28d224b7f61ee84558f656193c0a4c55e654c0fcfcb3b2825911e3bebab66df5cb6cdd71524cd04bfa6085f3e187a51c
║  a66537e75c065ca85f6cbc36f4473b3eacca8c0fed63a8bac2aa31ebc6d2a1b5697c87a6369d8fff5c06dcef87e9684ca6b63d8d654ce89101527ec699d86869
║  6d106598e335a12f29510e5d9c309a15e75df0a08bf2f8cc014c91f08db939f465191ba8e2412443120dcfceff5f10bcb7ff9157f68a46b8cd1b75e74dfc79c9
║  bc52de6896b600484f8df81cd050d2dcdc9da020a52d02558fe4480be0620489d5b1ec8c2557d0fba0d2cd9fc5e645ada4a6999345e786481b1f116456be8f97
║  69d954510544fc14dfe858e3af9b6d9f65d94efc3c913498ece6e3b1dae4e554bf4df8cea263491fbcd433dc5ffae0d85554de7ad5cf130c587eadef66c4d8f4
║  1416e7fc2e9b1a052b280316b0b89eb5c37164678e19bf97e08318e4ed13667e8586852e8d396b6b0c5373495b469251e61912247f66c2c0a9141fd7b18ee8d4
║  79385dc0a37a338ab8202e3370fe54569cfc95f1d7b54ab7591c45ee841eaeb639291e921c7143c6da3ba3beade3819de801f04a38edc20746513a93a18f8b15
║  08b006274d58aace5971caa69b686a6ce4228d042bf393f2f93ba6e2aed9d92174e63599ced23dcba6126858d171c011bc68187fe29d0b25e5d343c42d45157a
║  696baf89bafdf1174449bf2af0f253cc1286cfb4ff6e36ccf1813f325f46c52a5b622fd7402115b1bd12dd0d244242400d2bfb0d8bbfd7357c7921b314644160
║  84b25adb678d57ab2c9df5aa6ae0f3367662e41df9db4351d70ae53ca286bf4b52c52585a6989e8ead718b7dabd3a3f482cde6e6a8654316a1e7eef7c84e1147
║  c026fbfa01d97346388f80481a7aeb7fba48acebddb7c48ffcef0272a34819722937669150eca376eebd8dd46c37f945a4df179f15cf31eb3be781b0633dcc08
║  fa058e85705e5e6503ceb50f8b6ea14da0d79f8685c5461a1d8ade87391930f1bebcaa8657de506ffee0a3e49fe998737b2af32958243a072ec842f254524c97
║  695a50629312e1540c28eec2b700621af1c0471eb4b227a59f47294563d6b745eddf738008fff988f63a685c44192028b0955dc338663d1e492d2b20e32fd71d
║  a5f2ea6fac6c2cc3172d49bc81e1758ab47859bf0419918ac1f8283cec8e0f169e137ad2b492fc56492b5c5df3c2cc3be48766212b6b83245f5d27f8d53739db
║  0c39b92a1d277cc476fed95cbd74bf474d5a6a1ae1afe1103344304211c9b5569e077d50d037c307b960ba286a03813b3740eacf6d863c078a44f7f65fb682d1
║  fa202a02b56eabd7390002ab5295c911ef277fc12aea3748de7abb0101f6980d92ddaa003a93bf348f1b0e64edbadc51265b5485f6d34a98345b071d37c89bcb
║  aeefe43d469db8efc214f0495c0d4f49f00f424e992822c1baf81b48b69fa3d6c7f741fc4a3a655843238f63b7b7bdc2a99e9a28e616daa5cdf9438a069e61bf
║  64daca2e37307fdc879971b83c997bc263d4676a5f8dd591c72fa245973522922e9a950c4dd0a0a4c6e8568884880a05d60e74e7f53a080e1957a102601bd3e4
║  e45c86c24377806cd2d4a80a58f78dc35b967cc0b39a7c127eff7b6209fb35aa89eb29ca2397d60e42a7844b9e80414d4822e230b91ba4ddc2f97894703a5b0e
║  1b2cfabedac532087430125714e0b105314a859b2a343c074b1bfbdf7e75f8f380385d1902fe8dae3d85f6540fdace4c6ca10c17bd595910f81432fca4a7309e
║  7d8740c843b6f052ce723dd9fd4c4965d303f95bd7761eb2cba7c20458ed66aa0cf039b3580436fe8a36a9b9e0ed6fa9c826378aa0e5437cab4cbc953fa0fe6a
║  876bde1e384080343501e7b0b5dc90408c070e80320fc75cb593a6b515104dcd465249195f2e06eff807e937e6d636553630a8fccca2fe0285a8d097e93d358b
║  cf9380e742ba5028ecf753b6cb1e0b0440e12ff1f4b4b82ecfa08aa71b9e8fbf2dce27dab4bbd7fe089d84ebf874588539c04678d02080ed94a668f2d1ebc177
║  e54e94595ab48ffddfae5cb7da143d8bdb04b58df9efdbf9abbbf415b47620a84d2e7c55034e905e2c1f9c45f1366a8ea918281b8683ca1380a73eaf1778b9ba
║  a726624da5a69bd18b7e119da72c0329b36b513d89c3313cb5c1abe064bd571dc82cf94317b4ba3deb5b89bd22983a58f1032b60d6b6e216b09a50d824dcb66a
║  5569248a2adac6a66ab4f8b82551c846aaafc8095437f52a725bda32f7713dd7f87d801eec0c712dd16b704180a23f8a8817686822d284b887049461a76f0cca
║  775240a13fc72598c4281f90e3978528effd3825e7f8f6612dfb7771a8ec75e1f7532fdef081fe2c06c001cb146be58bc197ca8b34ec71d251d623ced26692ad
║  7801d118c05e19d1178e74079dc92c969f06ca8b37ccf25046c25de4847f1df76397b50aafcb0d26129006c6bf59369a99265e8053ebcca884979bcf61623e99
║  9adb208094cdb9ee8bc3979e70b593cbe74bb1337636518540f7970afdb0ec6fee5e5394ec9d0daf326217c2e3f8ee04790c86405b778e992301316659bed3df
║  509ad6f917ff83445c6aa7ed7d3f7f9949ab540938700b70732dc6145a23cc96e042a87e38d250ec0ab30ec75c2993a56ecce91bf02d8ac3a22baa87b120b862
║  badc5cf8feea692a6d1cc678f9d16e4bfdb01e2340bed65c838d90fe1007ee15b633fce838aac80f58434f651e4180bb714a0b4d093722418402705bdb083546
║  2090e31ba3b23fbb4e4d4209743ca53ee6cc78a407a137b7bb6e06e8208febe8c23a387bad6c3afc2d90573d7fa0dc1849db858c38428cf40d1eb2cd50bd9468
║  1d4a06af222923b29657b32bf134d8691aa1387b4725e2ea7a430516b35a43e7516bb503fe0106ce5eee204fe8845c1e99d34774a26e3dbd1a52e109eb22d73e
║  3ca92c66ca635a8fd402a66db3c91f05778f025d92d48617aeba2719b50b3af78cc5e28d02a41b09633522ac3b8c2eaa7eaed471938db01d4c7dbed17477bebe
║  c78cfd4ab28111a63fe7ac4686d58454d350c171df57eabe77f3d1b89b87e879222b2c0c6676821bc13f4d74e63994ead437258d2c82ab7ff9c34edbc445ceb7
║  de27a56288746802fff67f5c18499fcdad1ac593bf7a37fb0c9343ae87fb50988c390eea09c3bceaafa14c00e3305b24fab49c2a1229ef7a009378fcd8e2272c
║  2dd3e5160f79eccb268cc6218cad8296b54125027d890c1b2836f6c790fb70e963f5c9fca6e192ac6449843646a92e040679ba5d044e282a7e2c061129f3c26d
║  9b6cc7640dc15b2a3c3732fbd651e0adac2a50feed50794615603791de7c726b983dd603f2f2f4d7a4bd0efc792df16b41519e372ee85626c574811413f688db
║  a1062ba12958a474a444381bdff6fbc5034cb52936931c3e1f14187040371d68d154fad4c3026f59eb1181b0dbea49645966970e15e27f3476e346c4fade6063
║  33eea6e6b574d70d0e3b95b7f0f117a0f0d9f30ee69ca0881b6685a5602f38ff9509b8d40c24e20a899c02109cfb486fce0a9bac276a66b01e45b4f6276200a0
║  13cc8caac262417e9ce1420c99d38157b62995da39daaceb6e8717ce6ead013724a7982987c8526cde8b43207b39d744b85232c04b576d93cf7923f98f6426d9
║  aaa206326356f49dcb5cdc4e39b85b99680539d2174903b83418ea3a65fdb39ca5827dcb481f08a08235dd3a005446c1517fa33d1dd786d0dcc9e85c72f42ad4
║  32589350e2d879cd5a1aadf566a117244fce18c968ef9c769e39c158532b575948cc3b909fc0d5e5e09d9a9f44be8fe21c5a4eac5f95b795addabac96eb3a734
║  418433261f869f7942f3fefc18353840a8a0ef5d7978e802bd57c822edc318bf923329e6cf17f81febcd91ca7b200e836c70aab8e29e8b1feba4c0ef82377038
║  afd53069be5ff8e86fef26aa120a6a7cb4650b1758726cd87aad41c7e6f91b95d4e20556d50e5b4b12e1e3a6f214d633a032f37cc2b30e392448848c6984e95f
║  5b797af52cf186e305977e3f6b22b31b3a5768335ca1e11d36a1ffcc24946033934c498a47687f17599d9f276d84c0c5a9842faf58eeeae80aa566cf0bc2e065
║  94b37ecc9860fb2615d0dafbeb2dd5e5d70a3d243c4455f35eb9ba9456fd6d3070b020283b27c008610ce99e11e3368efca0312e66cd87620b2abe5aae572bd4
║  b62585ba474bb9288355e95ccb0e8516c8b8c35162c7b12baf21d5f17f1a0f13efc1b86b48cd91792ede879bbc483ca3d5894559d5f4705b7e91f080a8459d6b
║  e107bcaf1eec018b75d3f3f6bdcba8acadda9cffbf05674e5bdf14689b03af89f9fc44547c304c0fac22992066aa54b0c7a4b0559014b52f0906fe791a7e58b3
║  c416cb2f7533f1b903d836e25ae33e6e633bbf68962bf57b8ee7bf78b407c67dc0ba8f700396b525d74b689b16dbf71083fb255b2ab73a21d332f629e2fae3cd
║  b5d883874d904d871957097359d49341d71453a14d0598c49eda1e7de96a9ef4e0571666bd8e7b41333855c23e5dceecda34fbd03412c3b8769c7f1cdefc91de
║  6f6b80bbbe2f704160baa9d5192de1ba88df41e4ba104fd9f2a3d3a3c850828b00bf214c98acddf0cbb3aa11805e63c7fd3b095adc3bfa48aadf0964cf81df16
║  9fc2bc6dbb63d4fe2306ecc669400c4f4fae7bca835a34aa36fb4eaa65a142f42d0ceb09d7ae70a0fd036f73daef3d1544d65051d6c3f5f318c88a615f53b2d6
║  d5e3cb455543de4207002f6980d305cec984669a5cdc40b18ed7a8558d60ca0ce19f77952aabb8e1625dbcc7928bbff87ebbd34f5afc5399a58133dd03f8d670
║  041b0fae4cd859136921141d8fff0b7e199121f34c9b30d8d5c349b366457a1c631d442c101b7845486e7381babd85019b1d9bbc7510cb02d639c89c92d1f85d
║  4ea9ced1b559a10f8fcd0c71a7f56fc1a7b5d9e241897813b1a93a7b8c565bb03d4d9e72003d36c7974569ef37754b11b8ba15c75209140298fa6186a6e8c67d
║  5823f501e7cb133461b7f76d8fda60fd20bf8e50de2818c9fa8761bc172d651ed7bd0d71b4658809831afa193526bbc3d4df33e7746b12cb0d8ab8c26f2d9abc
║  7548b1a040809ca32cb8fe9d6b35236ac268ed897c5404923c4147166c8d31979633be96ccc7d4d6fa8ee5c31f0afcc57ac83c5d1698d8001a1eea5564756c7f
║  be636a2ff7b16580c69881fd12c16a35d19bb78be4ddd3edb18fc17d22baa88d8e0199452673a6cea62898716bf2ba46e203c3f1dae9e619b4b486d81c74e21a
║  4ed1ad0fef7fece6bde18a3dbccdf66dde8d19d67dfa38d2f19fa1c0eeb63dced251588b476f7ed76ff9646f4c0459c6b88f80aa5eace1381e5433d87f616ec0
║  11dffdd3b3a1b7565e389e2d04c131b3687270b9d8b96a6e32ed07884c9bf7beef2ac38aa531ebfb516c12e5f4e0afa4f35be66aa62bbd87830381d62dc18604
║  cd7460ff7dc0e9cca6991a5a8672a10c718de92fb0a341694935cb9c2a34cc2c4b0f0852608f157d6ef6b2f1ecec77a8a38e5482d298fa87d0393724479fa220
║  c8c4151c40c49a697ebdfe8b6be163be23ce46fb10d24f3dbd75a79266cc4540b0ff1cc942e388ef8f6cef33d697c906f60f1e5aac3427b2a867810d91dda73d
║  96a2fff21677b5571ffbded13d330d17e32a0d0162619d49a62c6ab994d62db211f466dc28278f79f486e6f83f49a79faf8797efd3e07d091f69dbb84505c1ee
║  a9662316898a673c9bec3c82c57c70e7b021da499990b8532aee06fd0b33cf5ee0006e4b81abcd58b2075ba18b1473051b7a92c9b3fc6eba855f2ec339d1cd4c
║  beebdd396cf05445eda613ff4b2c11ed69219a2dfb5e1b74e81caec14facb0254283501a51dc8e7ebbdc8bb5223f6a7c88f313e56164a86ab22edcc6d2481cab
║  08e4d20cad8948247158e40b4112de68c3795a28e8b97dc2b18eac5588bf5106c989178d5dbbb9f7a187c160eb85adcda7c593d199c8eceb70c295c34ea31383
║  33478ea3b3dffd3639406e7f8c9eb3c64e9bb5162246757a95c5dbf3f9608ea2bee0fbfe070e1b2e6c728ebfc9cdf0468a4453828ea6d0000000000000000000
║  00000000000000000000000710131d242f3137
╚═══ 1 ═══╝
*)
