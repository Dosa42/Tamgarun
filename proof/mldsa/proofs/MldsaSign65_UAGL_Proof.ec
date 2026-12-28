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
