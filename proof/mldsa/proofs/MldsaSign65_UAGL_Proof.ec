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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3aaff69672ac1917dd75917f2c31d305d7a75112319782e31001ea9d5ae9417495e9400d3cf9d36312c5b48b81c85a9eeba39c54325f74d97c3f482314ef4d00
║
║  9ef3ffcf4f7826a072ab52309c4b94becf148d48c2a38bd133dd63edc62db63bf267dd75ba1d576c82fe4ad0f303c46fb80e74c677517d82df08f945028bba00
║  4d82da98ed748ede615a28d6fb55a93eb722889bae7d8639bd3d5e8ead104e9531e661b42e4232fc61f2c1b2358b9dc54e95ebf05e38762b90139479d9721df9
║  f31ccc17d77d1aebfa4de7193449fc339551e1ae6927128d11541d62b73a7c8b0313fcf154cd307a14c47d0fced771168f1b12c800427be036e55d606e205638
║  39962728fd0f3ff2d22eecb6b4eda226df432283c0fed8b936acecb1347dd72cc6feb5708161ca45cbe48bd3c6596f521bd363640f13dd25c8a6656d2057076f
║  4140b0034696487e9eb628f4fc2cff3b660384d134ee6545635fc23431789e325c345f72f810a62e93d7689fd5338772ed5bff32ae2576df00fe1f5898822734
║  dbd6d8541a61b0ada4ba485470a19936d6d5d2014b180b95e1317f1147ab528609b35fb9f71afeca2707be4ad19a2acb86a80ac7043c1eebe0e07a681df2b2a2
║  2f19da6b53900eeae0d39fa7ab990af19bdec6f4eb8b4172c12f8d2bc00107c6974fe156c31669650cb6d1af51ddcabb6ed9eeca6de013f86921dda9e0391195
║  8e413c2b458f5f6fce7a276094f8d4cae2f36f4cc6b44efda073b716d2e2dce93c9d395b1e719004cf8a1cfd90b32f14c2b6696f2a95a9ba4a45c6279078eace
║  69ef690a04274350546676131dc904f48ca12a8d50ced265a1e0345e21649e6d9c2c63b2f63162c03cf8c0f5d8b3537f9e6b306ebc6b6fe225a4edef9107e369
║  0fc0d46b4623814d1e21153375b05baae847daaf32bc865403edee851dbb3227ae23cac0dddde6e4594449e107242432a30ada72f32ab3609ee86e003da2112c
║  a27664bb082f742e023d55fcdf72f2aefe63e33055a6e8bd094c332f0db589494939f084e5c969a071f788d71ca9d0f62b588ee28230b58b0d3f7313174e196f
║  e1caac869469428e17a049bfa81aab44740d292ad1e3de62c2cace25109cdea83d3018e7c11b4e91b94dda2ff6970b619cc729906fa8c556da96985ff960ce8f
║  72e180f2c8b147dadf74e833182f066ca09b806f8d8478e03bc532408fc79315e8dd45e5cc933365de7e97502bb424645be22996c86ab81f8e3d9ff87139498e
║  8bde51f3ecd4bd186a8c7b628b2711652839c219661bd83b612907523df68c20410fe8f8bd727b97f0d515dfbc6ecfece68f87743a262b0b05256a3f2cf2ef3f
║  77dbb2383085a1f3d69ca467aa9a1577cb81365cf80f654c4e0c212c8443259d8d42515d2f3bffbd4c8bc832c15e426f9d7dcf0eddde9d2b54d4471e32a16693
║  f1154c1977a858e08c1df0179a37004552e535c129041b25c9477e7fa6f620f11136ca011d6b0047859daccf15a195d11b4d562d984736030b0c18ce116969d2
║  afc09b2d538aab68dcf2418053853e3e3904cfb3854ae45d650c254d2a626fa64a76403e166368af62bd9dc4e542db8297540e0099c0dae0ca9dbd12637f3cc9
║  9580c7559d698c9f3259c317963ee9a620db73f857926ec88ab492811c517fd087b0bc6268db964e678bb685771fcd964c2cb7ecd55397d21569cd268dc909f1
║  394163140f35054e9130b4dc121c2be04337cc1c3d6f3fab9c4992427a8da888a01f067c253f2ae3fcab0a435e2fc5dd5e2466a280c15674f40f5b478991f461
║  465f4d5c8a53eaa0d3cf49d2d7776622b6f10bac9e8c0d6ba431dc6c22eff881bab6f5d90d8a3339344b60e174c5a29c8eca6e2b69aacbc3ba876ab818e64b11
║  f632f6b94a55f0f048366a9a42bfb7b8d2bf4a2112bdd772d6103efca9679cad067adce6febc5f0922faafbca3f7e485ad45250a02efd0b5613d27d0bf5f59f2
║  f31ee40f6963890ffd6e704fcb0a348b81a0d018e3bb9e11803410896737325d4fb06b729d1248bbdc28104576f0f3e29d2e274210e108a06fcab5d01ae1c76d
║  a3543ab03cd7959e2015cd2af196ea62585602ab9c62345b15bf155e37b1c2e6e606cfc1e7cd3a3ddd3c3261690da3f5f709431dfc94bb51395ce60d4d80c276
║  512cac3684936dd97c185627f642bff3d9b146fc0a428205d4f7b2e4a3ee0b8668b4527f80d9fa44807e1620a0bb6ffda53a73053a38935827ea90426dd73ba0
║  57f547fc3cfe3a04b7279c8dd623b0734720f28d330868e6d4f3b6362ec41e2127eb49bcfc15e4c30aa8bcc8a06905043b4b15fe1a69ce449cc1364a52e434ed
║  eb400eb3ca59a76568ddb03157b3546448bca6e9c11d61732babed7072c6b6b44a99d4eff2b985c3267e9b5d7f5a37bc5ac5dbe19e1b0d5e154526e09d02ca62
║  727e67a85fe364ed9a1706b91a6370459e6e13dae98810988d34d644b92b8415577fe17f4d5daf7c0a0809c721c2292ab7ff3efcf0402d132392b1176385596c
║  738dbf9ee949a253a03558f347efd002aa17945d011d22a73d62b65b11a97914b88a7e8ce913a53224019b35e4494e6288c0b85210995b85ef47c701261c3b9d
║  ae4e8c82b4c7c2473f50b2acd1d6a5d19fa4876faf88f52eaaf6cb55cf9be689ff2d5e9c8af42de7c60270b3cb7319b795df3265c8a1ad56ef4ca8c08f4466cf
║  4c0983fe371a34074869ce34dc28ab4e3dc693787f09adf4244d4c90656248b5848016341248f8a617b1503cc3a82efa7acc865c49f9702582269904bfa62759
║  b241bc0adfbcade77abc76e1f0d974b9c725df5aedffad479d49ad3a0294d9e1c62f4d2857ff2263da48515a0c8d25aa88fe575ef4ae39bdb1e4e34470151839
║  c26bc113f96348fbae06c1d06ed6a1c1e3a681e507d70f2b3b6fd0539ec37763f8721412e7fce981879bce18a176fa91f6d2988345e52a097f89461126f72601
║  1808e0a873a37d3e3e443ce7642eb917596a379781b8f6b7df098de9a3ff467e54bf6c53676065dbe0559de887b0670d0bf3819d062ada0e56435e9b8715a3f7
║  98234961319a4876915e0042525389b2a45d2830f5aad66378fefd111caca9f7e8743a58c75534a85f5455d2d59306eb26877c44bd05895bc82879cf4661617b
║  60efe2671df49f3bbad04836ee51b2d6764e267693d163591efa08aebd0021a828f07009ded5692414460816510c685773aa639a1b0c801f69b387914c092c5c
║  58270879b2b078ae38a9feaf1dd4aaf1e0562b6dc03c647fc4b55b7532ef982a3edf6ebeb07caa6f18d0aec25468b956e5a39c13484cfd475b44579a927ea9dc
║  650558a349ef3e1b8a355fe58f4c27e8f477147b82dc1161d824b93ad1ff016884c04f2ce871830d9746d5b3eab743cc0b5b04d4e3988fd29d120e411f17e822
║  350bb85d737365e97b22034bc1f9ab6e0b5e33a75967693483bfe101b8db596826598ea8ad05a7a133ce708d183910129df62ec0cee1c30153be294513757c5b
║  5ee3b203e6c39a055bac7004d768e1179c92992294c976de30d1963619c8b62490ec2c4561fe88da5b35f3b77dfb6d177cd491bc472d0d6ea64f4d01b7b2534b
║  bfd7ae54c9d5b6f9983a779fdb1a3fd988af918c5d91dae70dabc11370ad36a6c8e285da1e9f0900d131a61d481a3ff4ccd49cc448195525ad7ce5c8c6581d9c
║  40048d0d29d38d154811504e031d009d0756857c90cf924b186d56310ad2a810f7c5f5eaa7e8b3acd4ca3099ac47f5436adf129ff91ad86e5bfce1adde65b125
║  5a10bb9ce495f21eb3ee517d4ac41a3a402149c2d662b31dcbc59464a250994350752a64bd15866a43334327b4bdbe4d9203a598a59c3f2660954e42a738ed89
║  c4aa6ed0f4ea49b1496a2d3c362009d1beafea9d7372441f55ad21f0019a8e7a8bdbef52d25c44c841f974160f1161b3090191cc83058613e84a6fb95e5a7930
║  0de4ab5fc1c69f96e40d0fe9bb55cb3c4b47df6feba143700cde87c007478f40c9d3b5372884fe75c7de5c34a63806a30f97d05c133cfe0021055002fbbed133
║  ce8014d5730a03e8318b3d60347ef021703bcd00d7b6fe53501fb6611185efa72e618a84f6d5aa8961b9d6d421ec55a0fa3ae7ca978f9aaaf1be1db9e6a531d3
║  d3fcbc03d3d19ae4a20ff1ba3c3c3b70defbf7fd8ce569dbbfcd0dbedb08a6cd3172fce529b575866046eeb22a5933ae7f21af271b8f259b6fbca08532f66188
║  2b41fc56976863d9ca233bed30e0fc8160ef6531c1f9a72e6009129ea09be9d1b1e63e2a6edd45b4b1d36f14d8cf88202b72dbdafcb9a331f306c6440ca312ab
║  128b27fb3fcfd19db1e6eb644c7b0862bfb2438bfa52434a9110a18cbd69bcfd701c08029ef49bbac133f9ea31004f07147a328653b72b352b121c13f28d6748
║  1ef624eff9a3f3a0d7a0b3c6d23c848e020ba3b8493f9760fcc8ebb69913378a81b479d9cdeea03ca0995a98b0c1b18374afb1a6c24f6189b7703a3a39901833
║  6cd7b4743697a6a24e83819d6ea44103962cb817fb7a3d28983f1c6400c67934388e350ef56ed0fe5debd0422d24f5b5d6ea1de268936675d3c9ca7fb243f70c
║  725059f8856f0f120e4dd38cec24f4677aaf506fbcd5ae28ff356ea838e4becb92bc0a00e4f6a31085d0c97ac65eac9505c36b6b708dfe1b9a35fb3455919f49
║  e314eb9e4444b0a90a8bbfdcf1968c287e3d785bc4502fe27030e8a3d6e172598265da86482c87704ca756e2a846b8fd7e0be5843acfea462498ee92d0b1a306
║  7755d8c7080e2cd22545b95af37a619a800cc19ba4adf62852ebe525ffc03cb91a85fe44e571fdbf833a2d166d3b942cdb990d844612a9661e5de415b4e4ff83
║  800020fd96fa5cc59c83f464ca335737039907e6eab78861e5079900f7f9167d8561e7e46f9d6f5aee4b51a597ff2b8944ec918c76f830709fd858e7ebf58650
║  a4b7b916ce1ba5ce0a2cb6878ad70e7156f0fb994a438750be32112c503a64056a2c771475c940360c5ef352896293b6ff154d1ef3d04962487acabcfbfe6fe9
║  5f6eaaab489da6343ec4d87583324a6142aeff6641a915981f00ed789271eb88b5f3d466f2c3e9b2daed35b70a7ecbb13c56a7389be444f648d76473ecb41735
║  59e1b7fb33f8700fc6fbb4a13c5dec04dcd0c9932be1d741df48d7e6733de3e21626694a4920ea5aede84994ebe436361f1470cd21b6f7228a879794e7e59b8f
║  e1aecb81a4749fd2ab178930c1bfe959c2ee70b6406ddd78d6c2df4eee81b2ecf81b413ae58a6872b6621cbecca2334db99dd95ccb9a35c147871d75d7570fe6
║  64c809cf35f045c26615588f620248b019233bf02bd81bcf96ea76f15809ab1b65966a476c12d87ee9b22b51eff2d48e55fc34637559097ddc0e1d4b73446f93
║  0d101794193d39d5fab323cb9de4358b0df947f02dd3e909cd477f6aa9457a8be50d1777b87dd80eeed22af0d59111e16c74ae158725e2f8dd2e2718c38f6354
║  94e771cb146c6bcfb05ba203f30efc8b8ab72daee702ba6c847e77f437edf9d21b7158dce0c87fb1b0419339ceb6d2f2207509e63d8d506e42af3ed2b240c85e
║  a8da0c2f714ec49b18e482b39226647e8bfed073f5500444922191936e2d450637d11d63a50cbf467ab42dba52ee8782347076f078b85a29827d7d950b43c180
║  de9fbe9c88b8e77fb408589e3b73e807e3cbe87b514334072bedb5f81bdd9ec9890ddd6ec08625ec283615b5a9eaf50da9829a89ae879013fbfaed63f1c1f8d4
║  41b78f30041c509c82ec6c81595be212997774bcba7e247271cb39df4f1ca705085b1a451b0468e64d9023162bf6d90de7983704b39ffeb32dc15b07ba6ed8a2
║  85b1827389e05921a12b0192f698232fc4d5f400733b1e6e9d9fd507c7822820d9db7ba5a80fb0ac12d66acb8ec7b3b0e185b05dd3d99ecbd0ac08be2e8faa54
║  d95299d3872a8112c1c4cac9aa31d3c5fce813554e4ead03684ad18526ea67873059a8dcb9dff7874e0c16d01f338a069cc7e7fabc68cc665f01515ca6e9e42b
║  a4ba0aa76812f074cf74f67ad4ab25e8d5697e9090c549933d5fe81e8f3c97461c567630d74adc57366178b11263a675943dc11999c8b7ddb4c3c7916554861f
║  f3f2811e15fa5c088c310598dfe42aca2af48231044e945f19135500da4ba349ad2532a5cdfc1187820e748256d6489608dd653f6c05d733869d28d65c8c435d
║  9e9a65e6416ed7e2d25a2d6b6a79a79342dec75324bccaf0d9b2f8e90fdcad8155f1e22046c80d5044d4408a803554cbe3db2beb6685d12b21286924316b65f8
║  cd0496a416eefe377660f8e2cb4c3f335a2105af61e839498484d53ea5e015b608821a36e5193c31f274a85a01d5c0ccb0e0f259696635675e7b85562eb89fcc
║  589a2c59ca0630ec3f8bcd3bba389f2d5c9925303a9587dece1f31d23ccd88373d7e92ee58e04df2c7fc26231c699171ceb0615df25fc28c4e56af43f6d9e38f
║  0e212d5766789093abc0061a7079b00d11141db8bfe39f006797b7cdecee1d264f5aa5a7d61f397e80858d000000000000000000000000000000000000000000
║  00000000000000000000000a0f16171e24252b
╚═══ 1 ═══╝
*)
