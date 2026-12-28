(*
UAGL ─ MldsaVfyAcc_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* A signature of the signing function is accepted (FIPS 204, Algorithms 6 to 8).
   k is the key pair of the seed x, n an accepted attempt for mu (u) and rnd (r).

   dotp_add, dotp_mul   the product of a row with a sum and with a multiple
   um_*, hb_*           UseHint (MakeHint (-t, x + t), x + t) = HighBits x;
                        a small summand does not change HighBits
   kv_*                 what the two encoded keys of x contain
   hw_gr_*              w'_Approx = w - c s2 + c t0
   vrc_sig_*            the return value is 0                                  *)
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
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof MldsaUnpackHint_UAGL_Proof.
require import MldsaSignW_UAGL_Proof MldsaSignMem_UAGL_Proof MldsaKeygenSpec_UAGL_Proof MldsaVfySpec_UAGL_Proof.
require import MldsaVfyW_UAGL_Proof MldsaVfyMem_UAGL_Proof MldsaVfyEnc_UAGL_Proof MldsaVfy87_UAGL_Proof MldsaVfy65_UAGL_Proof.
require import Mldsa87Vf_UAGL Mldsa65Vf_UAGL MldsaRej_UAGL_Proof MldsaStream_UAGL_Proof.
from CryptoSpecs require import Keccak1600_Spec.

lemma mulpDl (a b c : poly) : (a &+ b) &* c = (a &* c) &+ (b &* c).
proof. by rewrite /(&*) /(&+) !poly2algK PolyReduce.ComRingDflInv.mulrDl. qed.

lemma mulpDr (a b c : poly) : c &* (a &+ b) = (c &* a) &+ (c &* b).
proof. by rewrite /(&*) /(&+) !poly2algK PolyReduce.ComRingDflInv.mulrDr. qed.

lemma mulpN (a c : poly) : ((&-) a) &* c = (&-) (a &* c).
proof. by rewrite /(&*) /(&-) !poly2algK PolyReduce.ComRingDflInv.mulNr. qed.

lemma addp4 (a b c d : poly) : (a &+ b) &+ (c &+ d) = (a &+ c) &+ (b &+ d).
proof. by apply/Array256.ext_eq => i hi; rewrite !poly_addE //; ring. qed.

lemma cancp (w s e t : poly) : (w &+ s) &+ (&-) ((s &+ e) &+ (&-) t) = (w &+ (&-) e) &+ t.
proof.
apply/Array256.ext_eq => i hi.
rewrite (poly_addE (w &+ s)) // (poly_addE w s) // (poly_negE (s &+ e &+ (&-) t)) // (poly_addE (s &+ e)) // (poly_addE s e) // (poly_negE t) //.
by rewrite (poly_addE (w &+ (&-) e) t) // (poly_addE w ((&-) e)) // (poly_negE e) //; ring.
qed.

lemma subp_eq (a b c : poly) : a &+ b = c => a = c &+ (&-) b.
proof. by move=> <-; apply/Array256.ext_eq => i hi; rewrite !(poly_addE, poly_negE) //; ring. qed.

lemma mulpA (a b c : poly) : a &* (b &* c) = (a &* b) &* c.
proof. by rewrite /(&*) !poly2algK PolyReduce.ComRingDflInv.mulrA. qed.

lemma addp_eq (a b c d : poly) : a = b => c = d => a &+ c = b &+ d.
proof. by move=> -> ->. qed.

lemma mulp_step (r a c f : poly) : (r &* (a &* c)) &+ (f &* c) = ((r &* a) &+ f) &* c.
proof.
have h1 := mulpDl (r &* a) f c; have h2 := mulpA r a c.
apply (eq_trans _ (((r &* a) &* c) &+ (f &* c))); last by apply eq_sym; exact h1.
by apply addp_eq; first exact h2.
qed.

(* the products of c in w'_Approx                                             *)
lemma mulp_fin (w s e t c : poly) :
  (w &+ (s &* c)) &+ (&-) (((s &+ e) &+ (&-) t) &* c) = (w &+ (&-) (e &* c)) &+ (t &* c).
proof.
have h1 := mulpDl (s &+ e) ((&-) t) c; have h2 := mulpDl s e c; have h3 := mulpN t c.
have h4 : ((s &+ e) &+ (&-) t) &* c = ((s &* c) &+ (e &* c)) &+ (&-) (t &* c).
+ by apply (eq_trans _ (((s &+ e) &* c) &+ (((&-) t) &* c))); [exact h1 | apply addp_eq; [exact h2 | exact h3]].
have h5 : forall (x y : poly), x = y => (w &+ (s &* c)) &+ (&-) x = (w &+ (s &* c)) &+ (&-) y by move=> x y ->.
by apply (eq_trans _ ((w &+ (s &* c)) &+ (&-) (((s &* c) &+ (e &* c)) &+ (&-) (t &* c)))); [apply h5;
    exact h4 | exact (cancp w (s &* c) (e &* c) (t &* c))].
qed.

lemma mulp0 (c : poly) : poly_zero &* c = poly_zero.
proof.
have h := mulpDl poly_zero poly_zero c; move: h; rewrite Rq_add0r => h.
apply/Array256.ext_eq => i hi; have := congr1 (fun (p : poly) => p.[i]) _ _ h; rewrite /= poly_addE // poly_zeroE // => e.
by have <- := ZModpRing.addrN (poly_zero &* c).[i]; rewrite {2}e; ring.
qed.

(* t = 2^13 t1 + t0                                                           *)
lemma p2r_eq (p : poly) : scale (incoeff 8192) (poly_Power2Round p).`1 &+ (poly_Power2Round p).`2 = p.
proof.
apply/Array256.ext_eq => i hi; rewrite /poly_Power2Round /= poly_addE // scaleE // !Array256.initiE //=.
have [e _] := p2_spec (asint p.[i]) (rg_asint p.[i]); rewrite asintK in e; rewrite e /=.
rewrite -incoeffM -incoeffD (_ : 8192 * p2hi (asint p.[i]) + p2lo (asint p.[i]) = asint p.[i]) ?asintK //.
by rewrite /p2lo; ring.
qed.

lemma p2r_rng (p : poly) i : 0 <= i < 256 =>
  asint (poly_Power2Round p).`1.[i] <= 1023 /\ -4095 <= crepr (poly_Power2Round p).`2.[i] <= 4096.
proof.
move=> hi; rewrite /poly_Power2Round /= !Array256.initiE //=.
have [e [h1 h2]] := p2_spec (asint p.[i]) (rg_asint p.[i]); rewrite asintK in e; rewrite e /=.
by rewrite incoeffK pmod_small 1:/# incoeffK_centered; smt().
qed.

lemma b2i_c (b : bool) : incoeff (b2i b) = Zq.zero \/ incoeff (b2i b) = Zq.one.
proof. by case: b => _; [right | left]; rewrite /b2i /= ?incoeff1 ?incoeff0. qed.

lemma b2i_z (b : bool) : (!incoeff (b2i b) = Zq.zero) = b.
proof. by have h := ZModpRing.oner_neq0; case: b => _; rewrite /b2i /= ?incoeff1 ?incoeff0 /#. qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

lemma dotp_add_87 (r a b : MLDSA87.PolyLVec.polylvec) :
  MLDSA87.dotp r (MLDSA87.PolyLVec.(+) a b) = MLDSA87.dotp r a &+ MLDSA87.dotp r b.
proof.
rewrite /MLDSA87.dotp; have : forall i, i \in iota_ 0 MLDSA87.lvec => 0 <= i < MLDSA87.lvec by move=> i /mem_iota.
elim: (iota_ 0 MLDSA87.lvec) => [_ | i l ih hl] /=; first by rewrite Rq_add0r.
have hi : 0 <= i < MLDSA87.lvec by apply hl; rewrite in_cons.
rewrite ih; first by move=> i0 h0; apply hl; rewrite in_cons h0.
rewrite MLDSA87.PolyLVec.polylvec_add_iE // mulpDr.
by apply addp4.
qed.

lemma dotp_mul_87 (r a : MLDSA87.PolyLVec.polylvec) (c : poly) :
  MLDSA87.dotp r (MLDSA87.PolyLVec.psmul c a) = MLDSA87.dotp r a &* c.
proof.
rewrite /MLDSA87.dotp; have : forall i, i \in iota_ 0 MLDSA87.lvec => 0 <= i < MLDSA87.lvec by move=> i /mem_iota.
elim: (iota_ 0 MLDSA87.lvec) => [_ | i l ih hl] /=; first by rewrite mulp0.
have hi : 0 <= i < MLDSA87.lvec by apply hl; rewrite in_cons.
rewrite ih; first by move=> i0 h0; apply hl; rewrite in_cons h0.
have e : lv_87 (MLDSA87.PolyLVec.psmul c a) i = lv_87 a i &* c by rewrite /MLDSA87.PolyLVec.psmul MLDSA87.LArray.mapiE.
by rewrite e; apply mulp_step.
qed.

(* ------------------------------------------------------------------------- *)
(* the hint                                                                   *)

lemma um_87 (x t : coeff) : `|crepr t| < 261888 =>
  MLDSA87.UseHint (MLDSA87.MakeHint (Zq.zero - t) (x + t)) (x + t) = incoeff (MLDSA87.HighBits x).
proof.
move=> ht; have [#] a0 a1 b0 b1 e1 := MLDSA87.Decompose_cases x.
have [#] c0 c1 d0 d1 e2 := MLDSA87.Decompose_cases (x + t).
have hg : MLDSA87.gamma2 = 261888 by rewrite /MLDSA87.gamma2 /Params87.gamma2.
have hr : MLDSA87.hb_range = 16 by rewrite /MLDSA87.hb_range hg.
rewrite /MLDSA87.UseHint /= (_ : MLDSA87.Decompose (x + t) = (MLDSA87.HighBits (x + t), MLDSA87.LowBits (x + t))) /=.
+ by rewrite /MLDSA87.HighBits /MLDSA87.LowBits; case: (MLDSA87.Decompose (x + t)).
rewrite /MLDSA87.MakeHint /= (_ : x + t + (Zq.zero - t) = x) 1:#ring hg /=.
move: a0 a1 b0 b1 c0 c1 d0 d1 e1 e2; rewrite hg hr /=.
move: (MLDSA87.HighBits x) (MLDSA87.LowBits x) (MLDSA87.HighBits (x + t)) (MLDSA87.LowBits (x + t)) =>
    a b a' b' a0 a1 b0 b1 c0 c1 d0 d1 e1 e2.
have : incoeff (523776 * a' + b') = incoeff (523776 * a + b + crepr t) by rewrite e2 incoeffD e1 creprK.
rewrite -eq_incoeff => hm; have [k hk] : exists k, 523776 * a' + b' - (523776 * a + b + crepr t) = k * 8380417.
+ exists ((523776 * a' + b') %/ 8380417 - (523776 * a + b + crepr t) %/ 8380417).
  have h1 := divz_eq (523776 * a' + b') 8380417; have h2 := divz_eq (523776 * a + b + crepr t) 8380417.
  by move: hm => /= hm; smt().
have hk1 : -1 <= k <= 1 by smt().
case: (a' = a) => [-> | hne] /=; first by done.
have h : (0 < b' /\ (a' + 1) %% 16 = a) \/ (b' <= 0 /\ (a' - 1) %% 16 = a) by smt().
by case: h => -[h1 h2]; [rewrite h1 /= h2 | rewrite (_ : (0 < b') = false) 1:/# /= h1 /= h2].
qed.

lemma hb_87 (x s : coeff) : `|incoeff (MLDSA87.LowBits x)| < 261888 - 120 => `|crepr s| <= 120 =>
  MLDSA87.HighBits (x + s) = MLDSA87.HighBits x.
proof.
move=> h1 h2; have [#] a0 a1 b0 b1 e1 := MLDSA87.Decompose_cases x.
have hg : MLDSA87.gamma2 = 261888 by rewrite /MLDSA87.gamma2 /Params87.gamma2.
move: h1; rewrite abs_incoeff 1:/# => h1; rewrite {1}/MLDSA87.HighBits.
rewrite (MLDSA87.Decompose_unique (MLDSA87.HighBits x) (MLDSA87.LowBits x + crepr s) (x + s)) 1,2:/# //.
by rewrite addzA incoeffD e1 creprK.
qed.

(* ------------------------------------------------------------------------- *)
(* the two keys of the seed x                                                 *)

lemma rb_rng_87 (rho : MLDSA87.Bytes66.t) i : 0 <= i < 256 => -2 <= crepr (MLDSA87.rejBoundedPoly rho).[i] <= 2.
proof.
move=> hi; have [t [ht [h1 _]]] := bnd_fuel_87 rho.
have hs : 0 <= 136 * t by smt().
rewrite (rejBnd_87 rho (136 * t) i hs h1 hi).
have := acc_in (fun x => -2 <= x <= 2) (gE h87 (xb 136 (SHAKE256_ABSORB (MLDSA87.Bytes66.to_list rho)))) (136 * t) i
  (gE_in h87 (-2) 2 _ h87_in) hs _; first by smt().
by move=> /= h; rewrite incoeffK_centered; smt().
qed.

lemma kv_87 (x : W8.t list) : skD_87 (ksk_87 x) = (mrho_87 x, mK_87 x, ktr_87 x, mS1_87 x, mS2_87 x, mT0_87 x) /\
  pkD_87 (kpk_87 x) = (mrho_87 x, mT1_87 x).
proof.
split.
+ rewrite /ksk_87 skDE_87 // => j i hj hi.
  + by rewrite /mS1_87 /MLDSA87.expandS /= MLDSA87.LArray.initiE //=; apply rb_rng_87.
  + by rewrite /mS2_87 /MLDSA87.expandS /= MLDSA87.KArray.initiE //=; apply rb_rng_87.
  rewrite /mT0_87 /MLDSA87.PolyKVec.Power2Round /= MLDSA87.KArray.mapiE //=.
  by have [_ h] := p2r_rng (MLDSA87.KArray."_.[_]" (mT_87 x) j) i hi; apply h.
rewrite /kpk_87 pkDE_87 // => j i hj hi.
rewrite /mT1_87 /MLDSA87.PolyKVec.Power2Round /= MLDSA87.KArray.mapiE //=.
by have [h _] := p2r_rng (MLDSA87.KArray."_.[_]" (mT_87 x) j) i hi; apply h.
qed.

(* w'_Approx = (w - c s2) + c t0                                              *)
lemma hw_gr_87 x u r n s j : 0 <= j < 8 => hz_87 s = gz_87 (ksk_87 x) u r n => hc_87 s = gct_87 (ksk_87 x) u r n =>
  kv_87 (hw_87 (kpk_87 x) s) j = kv_87 (gr_87 (ksk_87 x) u r n) j &+ kv_87 (gt_87 (ksk_87 x) u r n) j.
proof.
move=> hj ez ec; have [eS eP] := kv_87 x; pose c := gc_87 (ksk_87 x) u r n; pose y := gy_87 (ksk_87 x) u r n.
pose R := MLDSA87.PolyLVec.invnttv (MLDSA87.PolyMat.row (mA_87 x) j).
have ecp : hcp_87 s = c by rewrite /hcp_87 ec /c /gc_87.
have eA : gA_87 (ksk_87 x) = mA_87 x by rewrite /gA_87 eS /= /mA_87.
have eA' : hA_87 (kpk_87 x) = mA_87 x by rewrite /hA_87 eP /= /mA_87.
have e1 : gz_87 (ksk_87 x) u r n = MLDSA87.PolyLVec.(+) y (MLDSA87.PolyLVec.psmul c (mS1_87 x)).
+ by rewrite /gz_87 -/y -/c /gS1_87 eS /= MLDSA87.PolyLVec.invnttv_ntt_smul.
have eT : kv_87 (mT_87 x) j = MLDSA87.dotp R (mS1_87 x) &+ kv_87 (mS2_87 x) j.
+ rewrite /mT_87 MLDSA87.PolyKVec.polykvec_add_iE // /MLDSA87.PolyKVec.invnttv MLDSA87.KArray.mapiE //=.
  by rewrite /MLDSA87.ntt_mulmxv MLDSA87.KArray.initiE //= MLDSA87.invntt_ntt_dotp.
have eP2 := p2r_eq (kv_87 (mT_87 x) j).
have e2 : kv_87 (gw_87 (ksk_87 x) u r n) j = MLDSA87.dotp R y.
+ rewrite /gw_87 eA -/y /MLDSA87.PolyKVec.invnttv MLDSA87.KArray.mapiE //=.
  by rewrite /MLDSA87.ntt_mulmxv MLDSA87.KArray.initiE //= MLDSA87.invntt_ntt_dotp.
rewrite -hw_e_87 // /eD_87 /rowz_87 /eT1_87 eA' ez ecp e1 invnttD invnttN MLDSA87.invntt_ntt_dotp -/R conv.
have fS : forall (v : MLDSA87.PolyKVec.polykvec),
  kv_87 (MLDSA87.PolyKVec.invnttv (MLDSA87.PolyKVec.ntt_smul (ntt c) (MLDSA87.PolyKVec.nttv v))) j = kv_87 v j &* c.
+ by move=> v; rewrite MLDSA87.PolyKVec.invnttv_ntt_smul /MLDSA87.PolyKVec.psmul MLDSA87.KArray.mapiE.
have fR : kv_87 (gr_87 (ksk_87 x) u r n) j = MLDSA87.dotp R y &+ (&-) (kv_87 (mS2_87 x) j &* c).
+ by rewrite /gr_87 -/c MLDSA87.PolyKVec.polykvec_sub_iE 1:hj e2 fS /gS2_87 eS.
have fT : kv_87 (gt_87 (ksk_87 x) u r n) j = kv_87 (mT0_87 x) j &* c.
+ by rewrite /gt_87 -/c fS /gT0_87 eS.
have fL : MLDSA87.dotp R (MLDSA87.PolyLVec.(+) y (MLDSA87.PolyLVec.psmul c (mS1_87 x))) =
  MLDSA87.dotp R y &+ (MLDSA87.dotp R (mS1_87 x) &* c).
+ apply (eq_trans _ (MLDSA87.dotp R y &+ MLDSA87.dotp R (MLDSA87.PolyLVec.psmul c (mS1_87 x)))); first by exact dotp_add_87.
  by apply addp_eq => //; exact dotp_mul_87.
have fH : scale (incoeff 8192) (kv_87 (hT_87 (kpk_87 x)) j) =
  (MLDSA87.dotp R (mS1_87 x) &+ kv_87 (mS2_87 x) j) &+ (&-) (kv_87 (mT0_87 x) j).
+ have -> : kv_87 (hT_87 (kpk_87 x)) j = (poly_Power2Round (kv_87 (mT_87 x) j)).`1.
  + by rewrite /hT_87 eP /= /mT1_87 /MLDSA87.PolyKVec.Power2Round /= MLDSA87.KArray.mapiE.
  have -> : kv_87 (mT0_87 x) j = (poly_Power2Round (kv_87 (mT_87 x) j)).`2.
  + by rewrite /mT0_87 /MLDSA87.PolyKVec.Power2Round /= MLDSA87.KArray.mapiE.
  apply (eq_trans _ (kv_87 (mT_87 x) j &+ (&-) (poly_Power2Round (kv_87 (mT_87 x) j)).`2));
      first by exact (subp_eq _ _ _ eP2).
  by rewrite {1}eT.
by rewrite fL fH fR fT; apply mulp_fin.
qed.

(* ------------------------------------------------------------------------- *)
(* the return value                                                           *)

lemma vrc_sig_87 x u r n : gacc_87 (ksk_87 x) u r n => vrc_87 (kpk_87 x) (gsig_87 (ksk_87 x) u r n) u = 0.
proof.
move=> [h1 [h2 [h3 h4]]]; pose k := ksk_87 x; have [eS eP] := kv_87 x.
have hz : forall i j, 0 <= i < 7 => 0 <= j < 256 => `|crepr (lv_87 (gz_87 k u r n) i).[j]| < 524168.
+ move=> i j hi hj; have := h1; rewrite g1_e_87 => /(_ i hi); rewrite /infnorm_lt allP => /(_ j _) //.
  by rewrite mem_iota /#.
have hl : forall i j, 0 <= i < 8 => 0 <= j < 256 =>
    `|incoeff (MLDSA87.LowBits (kv_87 (gr_87 k u r n) i).[j])| < 261888 - 120.
+ move=> i j hi hj; have := h2; rewrite g2_e_87 => /(_ i hi); rewrite /infnorm_lt allP =>
    /(_ j _); first by rewrite mem_iota /#.
  by rewrite /MLDSA87.PolyKVec.polykvec_LowBits MLDSA87.KArray.mapiE //= /MLDSA87.poly_LowBits Array256.initiE.
have ht : forall i j, 0 <= i < 8 => 0 <= j < 256 => `|crepr (kv_87 (gt_87 k u r n) i).[j]| < 261888.
+ move=> i j hi hj; have := h3; rewrite g3_e_87 => /(_ i hi); rewrite /infnorm_lt allP => /(_ j _) //.
  by rewrite mem_iota /#.
pose cs2 := MLDSA87.PolyKVec.invnttv (MLDSA87.PolyKVec.ntt_smul (ntt (gc_87 k u r n)) (MLDSA87.PolyKVec.nttv (gS2_87 k))).
have hs : forall i j, 0 <= i < 8 => 0 <= j < 256 => `|crepr (kv_87 cs2 i).[j]| <= 120.
+ move=> i j hi hj; have := MLDSA87.cs2_norm_bound (gc_87 k u r n) (gS2_87 k) _ _.
  + by rewrite /gc_87; apply MLDSA87.sampleInBall_norm.
  + rewrite /MLDSA87.PolyKVec.infnorm_lt allP => a /mem_iota ha /=; rewrite allP => b /mem_iota hb /=.
    rewrite /gS2_87 /k eS /= /mS2_87 /MLDSA87.expandS /= MLDSA87.KArray.initiE 1:/# /=.
    by have := rb_rng_87 (MLDSA87.Bytes66.of_list (MLDSA87.Bytes64.to_list (mrhop_87 x) ++
        MLDSA87.IntegerToBytes (a + MLDSA87.lvec) 2)) b _; smt().
  rewrite -/cs2 /MLDSA87.PolyKVec.infnorm_lt allP => /(_ i _); first by rewrite mem_iota /#.
  by rewrite /= allP => /(_ j _); [rewrite mem_iota /# | smt()].
have hh : forall i j, 0 <= i < 8 => 0 <= j < 256 => (kv_87 (gh_87 k u r n) i).[j] =
  incoeff (b2i (MLDSA87.MakeHint (Zq.zero - (kv_87 (gt_87 k u r n) i).[j]) ((kv_87 (gr_87 k u r n) i).[j] + (kv_87 (gt_87 k u r n) i).[j]))).
+ move=> i j hi hj; rewrite /gh_87 /MLDSA87.PolyKVec.MakeHint MLDSA87.KArray.map2iE //= /MLDSA87.poly_MakeHint Array256.initiE //=.
  rewrite MLDSA87.PolyKVec.polykvec_sub_iE // MLDSA87.PolyKVec.polykvec_add_iE // !poly_addE // poly_negE //.
  by rewrite /MLDSA87.PolyKVec.zerov MLDSA87.KArray.createiE //= poly_zeroE.
have hb : forall i j, 0 <= i < 8 => 0 <= j < 256 =>
    (kv_87 (gh_87 k u r n) i).[j] = Zq.zero \/ (kv_87 (gh_87 k u r n) i).[j] = Zq.one.
+ by move=> i j hi hj; rewrite hh //; apply b2i_c.
have [ec [ez eh]] := sgDE_87 (gct_87 k u r n) (gz_87 k u r n) (gh_87 k u r n) _ hb _.
+ by move=> i j hi hj; have := hz i j hi hj; smt().
+ by rewrite -g4_e_87.
move: ec ez eh; rewrite -/(gsig_87 k u r n) => ec ez eh.
have hn : MLDSA87.PolyLVec.infnorm_lt (gz_87 k u r n) (Params87.gamma1 - Params87.Beta) by move: h1; rewrite /g1_87.
rewrite /vrc_87 eh /= ez hn /= ec.
have -> : hw1_87 (kpk_87 x) (gsig_87 k u r n) = MLDSA87.PolyKVec.polykvec_HighBits (gw_87 k u r n).
+ apply MLDSA87.KArray.ext_eq => i hi; rewrite -hw1_e_87 // eh /=.
  rewrite (hw_gr_87 x u r n _ i hi ez ec) -/k /MLDSA87.PolyKVec.polykvec_HighBits MLDSA87.KArray.mapiE //=.
  apply Array256.ext_eq => j hj;
      rewrite /MLDSA87.poly_UseHint /MLDSA87.poly_HighBits !Array256.initiE //= poly_addE // hh //.
  rewrite b2i_z.
  rewrite um_87 1:ht //; congr.
  have -> : (kv_87 (gw_87 k u r n) i).[j] = (kv_87 (gr_87 k u r n) i).[j] + (kv_87 cs2 i).[j].
  + by rewrite /gr_87 -/cs2 MLDSA87.PolyKVec.polykvec_sub_iE // poly_addE // poly_negE //; ring.
  by rewrite hb_87 //; [apply hl | apply hs].
by rewrite {1}/gct_87.
qed.

(* ------------------------------------------------------------------------- *)
(* the program returns 0 on every signature of the signing function           *)

phoare mldsa87_verify_core_sig (_sig _pk _sp : W64.t) (x : W8.t list) (r : MLDSA87.Bytes32.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) (N : int) (m0 : global_mem_t) :
  [ UMldsa87Vf.f__mldsa87_verify_core :
    v_sig = _sig /\ v_siglen = W64.of_int 4627 /\ v_pk = _pk /\ UStack.v_sp = _sp /\ Glob.mem = m0 /\ UGhost.safe /\
    vggeo_87 (to_uint _sig) (to_uint _pk) (to_uint _sp) /\
    bytes m0 (to_uint _pk) 2592 = MLDSA87.BytesPK.to_list (kpk_87 x) /\
        bytes m0 (to_uint _sig) 4627 = MLDSA87.BytesSig.to_list s /\
    bytes m0 (bV_87 + 106560) 64 = MLDSA87.Bytes64.to_list u /\ 0 <= N /\ gres_87 (ksk_87 x) u r N = Some s
    ==>
    res = W64.zero /\ frL m0 Glob.mem [(bV_87, 108800); (to_uint _sp - 1456, 1456)] /\ UStack.v_sp = _sp /\
        UGhost.safe ] = 1%r.
proof.
proc *; call (mldsa87_verify_core _sig _pk _sp (kpk_87 x) s u m0).
auto => &hr [#] -> -> -> -> -> hs hg h1 h2 h3 hN hr /=; rewrite hs hg h1 h2 h3 /=.
move=> rr mem safe sp' [#] -> hf -> -> /=; split; last by apply hf.
have [n [_ [[_ [_ ha]] ->]]] := gres_ex_87 (ksk_87 x) u r N s hN hr.
by rewrite vrc_sig_87.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

lemma dotp_add_65 (r a b : MLDSA65.PolyLVec.polylvec) :
  MLDSA65.dotp r (MLDSA65.PolyLVec.(+) a b) = MLDSA65.dotp r a &+ MLDSA65.dotp r b.
proof.
rewrite /MLDSA65.dotp; have : forall i, i \in iota_ 0 MLDSA65.lvec => 0 <= i < MLDSA65.lvec by move=> i /mem_iota.
elim: (iota_ 0 MLDSA65.lvec) => [_ | i l ih hl] /=; first by rewrite Rq_add0r.
have hi : 0 <= i < MLDSA65.lvec by apply hl; rewrite in_cons.
rewrite ih; first by move=> i0 h0; apply hl; rewrite in_cons h0.
rewrite MLDSA65.PolyLVec.polylvec_add_iE // mulpDr.
by apply addp4.
qed.

lemma dotp_mul_65 (r a : MLDSA65.PolyLVec.polylvec) (c : poly) :
  MLDSA65.dotp r (MLDSA65.PolyLVec.psmul c a) = MLDSA65.dotp r a &* c.
proof.
rewrite /MLDSA65.dotp; have : forall i, i \in iota_ 0 MLDSA65.lvec => 0 <= i < MLDSA65.lvec by move=> i /mem_iota.
elim: (iota_ 0 MLDSA65.lvec) => [_ | i l ih hl] /=; first by rewrite mulp0.
have hi : 0 <= i < MLDSA65.lvec by apply hl; rewrite in_cons.
rewrite ih; first by move=> i0 h0; apply hl; rewrite in_cons h0.
have e : lv_65 (MLDSA65.PolyLVec.psmul c a) i = lv_65 a i &* c by rewrite /MLDSA65.PolyLVec.psmul MLDSA65.LArray.mapiE.
by rewrite e; apply mulp_step.
qed.

(* ------------------------------------------------------------------------- *)
(* the hint                                                                   *)

lemma um_65 (x t : coeff) : `|crepr t| < 261888 =>
  MLDSA65.UseHint (MLDSA65.MakeHint (Zq.zero - t) (x + t)) (x + t) = incoeff (MLDSA65.HighBits x).
proof.
move=> ht; have [#] a0 a1 b0 b1 e1 := MLDSA65.Decompose_cases x.
have [#] c0 c1 d0 d1 e2 := MLDSA65.Decompose_cases (x + t).
have hg : MLDSA65.gamma2 = 261888 by rewrite /MLDSA65.gamma2 /Params65.gamma2.
have hr : MLDSA65.hb_range = 16 by rewrite /MLDSA65.hb_range hg.
rewrite /MLDSA65.UseHint /= (_ : MLDSA65.Decompose (x + t) = (MLDSA65.HighBits (x + t), MLDSA65.LowBits (x + t))) /=.
+ by rewrite /MLDSA65.HighBits /MLDSA65.LowBits; case: (MLDSA65.Decompose (x + t)).
rewrite /MLDSA65.MakeHint /= (_ : x + t + (Zq.zero - t) = x) 1:#ring hg /=.
move: a0 a1 b0 b1 c0 c1 d0 d1 e1 e2; rewrite hg hr /=.
move: (MLDSA65.HighBits x) (MLDSA65.LowBits x) (MLDSA65.HighBits (x + t)) (MLDSA65.LowBits (x + t)) =>
    a b a' b' a0 a1 b0 b1 c0 c1 d0 d1 e1 e2.
have : incoeff (523776 * a' + b') = incoeff (523776 * a + b + crepr t) by rewrite e2 incoeffD e1 creprK.
rewrite -eq_incoeff => hm; have [k hk] : exists k, 523776 * a' + b' - (523776 * a + b + crepr t) = k * 8380417.
+ exists ((523776 * a' + b') %/ 8380417 - (523776 * a + b + crepr t) %/ 8380417).
  have h1 := divz_eq (523776 * a' + b') 8380417; have h2 := divz_eq (523776 * a + b + crepr t) 8380417.
  by move: hm => /= hm; smt().
have hk1 : -1 <= k <= 1 by smt().
case: (a' = a) => [-> | hne] /=; first by done.
have h : (0 < b' /\ (a' + 1) %% 16 = a) \/ (b' <= 0 /\ (a' - 1) %% 16 = a) by smt().
by case: h => -[h1 h2]; [rewrite h1 /= h2 | rewrite (_ : (0 < b') = false) 1:/# /= h1 /= h2].
qed.

lemma hb_65 (x s : coeff) : `|incoeff (MLDSA65.LowBits x)| < 261888 - 196 => `|crepr s| <= 196 =>
  MLDSA65.HighBits (x + s) = MLDSA65.HighBits x.
proof.
move=> h1 h2; have [#] a0 a1 b0 b1 e1 := MLDSA65.Decompose_cases x.
have hg : MLDSA65.gamma2 = 261888 by rewrite /MLDSA65.gamma2 /Params65.gamma2.
move: h1; rewrite abs_incoeff 1:/# => h1; rewrite {1}/MLDSA65.HighBits.
rewrite (MLDSA65.Decompose_unique (MLDSA65.HighBits x) (MLDSA65.LowBits x + crepr s) (x + s)) 1,2:/# //.
by rewrite addzA incoeffD e1 creprK.
qed.

(* ------------------------------------------------------------------------- *)
(* the two keys of the seed x                                                 *)

lemma rb_rng_65 (rho : MLDSA65.Bytes66.t) i : 0 <= i < 256 => -4 <= crepr (MLDSA65.rejBoundedPoly rho).[i] <= 4.
proof.
move=> hi; have [t [ht [h1 _]]] := bnd_fuel_65 rho.
have hs : 0 <= 136 * t by smt().
rewrite (rejBnd_65 rho (136 * t) i hs h1 hi).
have := acc_in (fun x => -4 <= x <= 4) (gE h65 (xb 136 (SHAKE256_ABSORB (MLDSA65.Bytes66.to_list rho)))) (136 * t) i
  (gE_in h65 (-4) 4 _ h65_in) hs _; first by smt().
by move=> /= h; rewrite incoeffK_centered; smt().
qed.

lemma kv_65 (x : W8.t list) : skD_65 (ksk_65 x) = (mrho_65 x, mK_65 x, ktr_65 x, mS1_65 x, mS2_65 x, mT0_65 x) /\
  pkD_65 (kpk_65 x) = (mrho_65 x, mT1_65 x).
proof.
split.
+ rewrite /ksk_65 skDE_65 // => j i hj hi.
  + by rewrite /mS1_65 /MLDSA65.expandS /= MLDSA65.LArray.initiE //=; apply rb_rng_65.
  + by rewrite /mS2_65 /MLDSA65.expandS /= MLDSA65.KArray.initiE //=; apply rb_rng_65.
  rewrite /mT0_65 /MLDSA65.PolyKVec.Power2Round /= MLDSA65.KArray.mapiE //=.
  by have [_ h] := p2r_rng (MLDSA65.KArray."_.[_]" (mT_65 x) j) i hi; apply h.
rewrite /kpk_65 pkDE_65 // => j i hj hi.
rewrite /mT1_65 /MLDSA65.PolyKVec.Power2Round /= MLDSA65.KArray.mapiE //=.
by have [h _] := p2r_rng (MLDSA65.KArray."_.[_]" (mT_65 x) j) i hi; apply h.
qed.

(* w'_Approx = (w - c s2) + c t0                                              *)
lemma hw_gr_65 x u r n s j : 0 <= j < 6 => hz_65 s = gz_65 (ksk_65 x) u r n => hc_65 s = gct_65 (ksk_65 x) u r n =>
  kv_65 (hw_65 (kpk_65 x) s) j = kv_65 (gr_65 (ksk_65 x) u r n) j &+ kv_65 (gt_65 (ksk_65 x) u r n) j.
proof.
move=> hj ez ec; have [eS eP] := kv_65 x; pose c := gc_65 (ksk_65 x) u r n; pose y := gy_65 (ksk_65 x) u r n.
pose R := MLDSA65.PolyLVec.invnttv (MLDSA65.PolyMat.row (mA_65 x) j).
have ecp : hcp_65 s = c by rewrite /hcp_65 ec /c /gc_65.
have eA : gA_65 (ksk_65 x) = mA_65 x by rewrite /gA_65 eS /= /mA_65.
have eA' : hA_65 (kpk_65 x) = mA_65 x by rewrite /hA_65 eP /= /mA_65.
have e1 : gz_65 (ksk_65 x) u r n = MLDSA65.PolyLVec.(+) y (MLDSA65.PolyLVec.psmul c (mS1_65 x)).
+ by rewrite /gz_65 -/y -/c /gS1_65 eS /= MLDSA65.PolyLVec.invnttv_ntt_smul.
have eT : kv_65 (mT_65 x) j = MLDSA65.dotp R (mS1_65 x) &+ kv_65 (mS2_65 x) j.
+ rewrite /mT_65 MLDSA65.PolyKVec.polykvec_add_iE // /MLDSA65.PolyKVec.invnttv MLDSA65.KArray.mapiE //=.
  by rewrite /MLDSA65.ntt_mulmxv MLDSA65.KArray.initiE //= MLDSA65.invntt_ntt_dotp.
have eP2 := p2r_eq (kv_65 (mT_65 x) j).
have e2 : kv_65 (gw_65 (ksk_65 x) u r n) j = MLDSA65.dotp R y.
+ rewrite /gw_65 eA -/y /MLDSA65.PolyKVec.invnttv MLDSA65.KArray.mapiE //=.
  by rewrite /MLDSA65.ntt_mulmxv MLDSA65.KArray.initiE //= MLDSA65.invntt_ntt_dotp.
rewrite -hw_e_65 // /eD_65 /rowz_65 /eT1_65 eA' ez ecp e1 invnttD invnttN MLDSA65.invntt_ntt_dotp -/R conv.
have fS : forall (v : MLDSA65.PolyKVec.polykvec),
  kv_65 (MLDSA65.PolyKVec.invnttv (MLDSA65.PolyKVec.ntt_smul (ntt c) (MLDSA65.PolyKVec.nttv v))) j = kv_65 v j &* c.
+ by move=> v; rewrite MLDSA65.PolyKVec.invnttv_ntt_smul /MLDSA65.PolyKVec.psmul MLDSA65.KArray.mapiE.
have fR : kv_65 (gr_65 (ksk_65 x) u r n) j = MLDSA65.dotp R y &+ (&-) (kv_65 (mS2_65 x) j &* c).
+ by rewrite /gr_65 -/c MLDSA65.PolyKVec.polykvec_sub_iE 1:hj e2 fS /gS2_65 eS.
have fT : kv_65 (gt_65 (ksk_65 x) u r n) j = kv_65 (mT0_65 x) j &* c.
+ by rewrite /gt_65 -/c fS /gT0_65 eS.
have fL : MLDSA65.dotp R (MLDSA65.PolyLVec.(+) y (MLDSA65.PolyLVec.psmul c (mS1_65 x))) =
  MLDSA65.dotp R y &+ (MLDSA65.dotp R (mS1_65 x) &* c).
+ apply (eq_trans _ (MLDSA65.dotp R y &+ MLDSA65.dotp R (MLDSA65.PolyLVec.psmul c (mS1_65 x)))); first by exact dotp_add_65.
  by apply addp_eq => //; exact dotp_mul_65.
have fH : scale (incoeff 8192) (kv_65 (hT_65 (kpk_65 x)) j) =
  (MLDSA65.dotp R (mS1_65 x) &+ kv_65 (mS2_65 x) j) &+ (&-) (kv_65 (mT0_65 x) j).
+ have -> : kv_65 (hT_65 (kpk_65 x)) j = (poly_Power2Round (kv_65 (mT_65 x) j)).`1.
  + by rewrite /hT_65 eP /= /mT1_65 /MLDSA65.PolyKVec.Power2Round /= MLDSA65.KArray.mapiE.
  have -> : kv_65 (mT0_65 x) j = (poly_Power2Round (kv_65 (mT_65 x) j)).`2.
  + by rewrite /mT0_65 /MLDSA65.PolyKVec.Power2Round /= MLDSA65.KArray.mapiE.
  apply (eq_trans _ (kv_65 (mT_65 x) j &+ (&-) (poly_Power2Round (kv_65 (mT_65 x) j)).`2));
      first by exact (subp_eq _ _ _ eP2).
  by rewrite {1}eT.
by rewrite fL fH fR fT; apply mulp_fin.
qed.

(* ------------------------------------------------------------------------- *)
(* the return value                                                           *)

lemma vrc_sig_65 x u r n : gacc_65 (ksk_65 x) u r n => vrc_65 (kpk_65 x) (gsig_65 (ksk_65 x) u r n) u = 0.
proof.
move=> [h1 [h2 [h3 h4]]]; pose k := ksk_65 x; have [eS eP] := kv_65 x.
have hz : forall i j, 0 <= i < 5 => 0 <= j < 256 => `|crepr (lv_65 (gz_65 k u r n) i).[j]| < 524092.
+ move=> i j hi hj; have := h1; rewrite g1_e_65 => /(_ i hi); rewrite /infnorm_lt allP => /(_ j _) //.
  by rewrite mem_iota /#.
have hl : forall i j, 0 <= i < 6 => 0 <= j < 256 =>
    `|incoeff (MLDSA65.LowBits (kv_65 (gr_65 k u r n) i).[j])| < 261888 - 196.
+ move=> i j hi hj; have := h2; rewrite g2_e_65 => /(_ i hi); rewrite /infnorm_lt allP =>
    /(_ j _); first by rewrite mem_iota /#.
  by rewrite /MLDSA65.PolyKVec.polykvec_LowBits MLDSA65.KArray.mapiE //= /MLDSA65.poly_LowBits Array256.initiE.
have ht : forall i j, 0 <= i < 6 => 0 <= j < 256 => `|crepr (kv_65 (gt_65 k u r n) i).[j]| < 261888.
+ move=> i j hi hj; have := h3; rewrite g3_e_65 => /(_ i hi); rewrite /infnorm_lt allP => /(_ j _) //.
  by rewrite mem_iota /#.
pose cs2 := MLDSA65.PolyKVec.invnttv (MLDSA65.PolyKVec.ntt_smul (ntt (gc_65 k u r n)) (MLDSA65.PolyKVec.nttv (gS2_65 k))).
have hs : forall i j, 0 <= i < 6 => 0 <= j < 256 => `|crepr (kv_65 cs2 i).[j]| <= 196.
+ move=> i j hi hj; have := MLDSA65.cs2_norm_bound (gc_65 k u r n) (gS2_65 k) _ _.
  + by rewrite /gc_65; apply MLDSA65.sampleInBall_norm.
  + rewrite /MLDSA65.PolyKVec.infnorm_lt allP => a /mem_iota ha /=; rewrite allP => b /mem_iota hb /=.
    rewrite /gS2_65 /k eS /= /mS2_65 /MLDSA65.expandS /= MLDSA65.KArray.initiE 1:/# /=.
    by have := rb_rng_65 (MLDSA65.Bytes66.of_list (MLDSA65.Bytes64.to_list (mrhop_65 x) ++
        MLDSA65.IntegerToBytes (a + MLDSA65.lvec) 2)) b _; smt().
  rewrite -/cs2 /MLDSA65.PolyKVec.infnorm_lt allP => /(_ i _); first by rewrite mem_iota /#.
  by rewrite /= allP => /(_ j _); [rewrite mem_iota /# | smt()].
have hh : forall i j, 0 <= i < 6 => 0 <= j < 256 => (kv_65 (gh_65 k u r n) i).[j] =
  incoeff (b2i (MLDSA65.MakeHint (Zq.zero - (kv_65 (gt_65 k u r n) i).[j]) ((kv_65 (gr_65 k u r n) i).[j] + (kv_65 (gt_65 k u r n) i).[j]))).
+ move=> i j hi hj; rewrite /gh_65 /MLDSA65.PolyKVec.MakeHint MLDSA65.KArray.map2iE //= /MLDSA65.poly_MakeHint Array256.initiE //=.
  rewrite MLDSA65.PolyKVec.polykvec_sub_iE // MLDSA65.PolyKVec.polykvec_add_iE // !poly_addE // poly_negE //.
  by rewrite /MLDSA65.PolyKVec.zerov MLDSA65.KArray.createiE //= poly_zeroE.
have hb : forall i j, 0 <= i < 6 => 0 <= j < 256 =>
    (kv_65 (gh_65 k u r n) i).[j] = Zq.zero \/ (kv_65 (gh_65 k u r n) i).[j] = Zq.one.
+ by move=> i j hi hj; rewrite hh //; apply b2i_c.
have [ec [ez eh]] := sgDE_65 (gct_65 k u r n) (gz_65 k u r n) (gh_65 k u r n) _ hb _.
+ by move=> i j hi hj; have := hz i j hi hj; smt().
+ by rewrite -g4_e_65.
move: ec ez eh; rewrite -/(gsig_65 k u r n) => ec ez eh.
have hn : MLDSA65.PolyLVec.infnorm_lt (gz_65 k u r n) (Params65.gamma1 - Params65.Beta) by move: h1; rewrite /g1_65.
rewrite /vrc_65 eh /= ez hn /= ec.
have -> : hw1_65 (kpk_65 x) (gsig_65 k u r n) = MLDSA65.PolyKVec.polykvec_HighBits (gw_65 k u r n).
+ apply MLDSA65.KArray.ext_eq => i hi; rewrite -hw1_e_65 // eh /=.
  rewrite (hw_gr_65 x u r n _ i hi ez ec) -/k /MLDSA65.PolyKVec.polykvec_HighBits MLDSA65.KArray.mapiE //=.
  apply Array256.ext_eq => j hj;
      rewrite /MLDSA65.poly_UseHint /MLDSA65.poly_HighBits !Array256.initiE //= poly_addE // hh //.
  rewrite b2i_z.
  rewrite um_65 1:ht //; congr.
  have -> : (kv_65 (gw_65 k u r n) i).[j] = (kv_65 (gr_65 k u r n) i).[j] + (kv_65 cs2 i).[j].
  + by rewrite /gr_65 -/cs2 MLDSA65.PolyKVec.polykvec_sub_iE // poly_addE // poly_negE //; ring.
  by rewrite hb_65 //; [apply hl | apply hs].
by rewrite {1}/gct_65.
qed.

(* ------------------------------------------------------------------------- *)
(* the program returns 0 on every signature of the signing function           *)

phoare mldsa65_verify_mu_sig (_sig _pk _mu _sp : W64.t) (x : W8.t list) (r : MLDSA65.Bytes32.t) (s : MLDSA65.BytesSig.t) (u : MLDSA65.Bytes64.t) (N : int) (m0 : global_mem_t) :
  [ UMldsa65Vf.f_mldsa65_verify_mu :
    v_sig = _sig /\ v_siglen = W64.of_int 3309 /\ v_pk = _pk /\ v_mu = _mu /\ UStack.v_sp = _sp /\
        Glob.mem = m0 /\ UGhost.safe /\
    vggeo_65 (to_uint _sig) (to_uint _pk) (to_uint _mu) (to_uint _sp) /\
    bytes m0 (to_uint _pk) 1952 = MLDSA65.BytesPK.to_list (kpk_65 x) /\
        bytes m0 (to_uint _sig) 3309 = MLDSA65.BytesSig.to_list s /\
    bytes m0 (to_uint _mu) 64 = MLDSA65.Bytes64.to_list u /\ 0 <= N /\ gres_65 (ksk_65 x) u r N = Some s
    ==>
    res = W64.zero /\ frL m0 Glob.mem [(bV_65, 69360); (to_uint _sp - 1472, 1472)] /\ UStack.v_sp = _sp /\
        UGhost.safe ] = 1%r.
proof.
proc *; call (mldsa65_verify_mu _sig _pk _mu _sp (kpk_65 x) s u m0).
auto => &hr [#] -> -> -> -> -> -> hs hg h1 h2 h3 hN hr /=; rewrite hs hg h1 h2 h3 /=.
move=> rr mem safe sp' [#] -> hf -> -> /=; split; last by apply hf.
have [n [_ [[_ [_ ha]] ->]]] := gres_ex_65 (ksk_65 x) u r N s hN hr.
by rewrite vrc_sig_65.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaVfyAcc_UAGL_Proof.ec ◇
║  kapsam ─ 32654 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1ffa4cb2e6f57d6b801d33ad9a6d08457f0802fcfd4162d31348a024bbc4c65e152cbe616cf2a23834ce8a46f8bdba0d35f8f175e1482feed16a801659cdc60a
║
║  e132761c0825e9a0bc0d8e8488901835b01a94f83bd3197696347c2b0012b484b95d00d1a1d022cacb760a5e76589c5348a799217838f224e79ed3beea0bb701
║  3d04fe6709b8721edf757493d7686f1f749197a10690d5b10196d2bd4c69ffbd4aa1be70025c15d19fd09e03453b998cfa83cbff3ccd759ee23e78a0baa9e22e
║  638a4a2a4deb285a33ce2ab29d5c9783985e3312a7b2a613ce207338c6eb7ec93572789ddd926bb740da4554720e5775deac93683a9bbdcebd562f2d7ae3a84b
║  63850ba51a65a623071e7245c41650a9976f95fc66324481836821e2f3692a33ccf43da00282a8b26d1274c327fafe8bc09b49d8c0e17d01f7ec425ddd371db0
║  13e3f162549b9a08a67fb6a83b85d323e6c7eb6b0c5527c6bcd7bc88f45787ae0ce7975a1b136181d048383e3e129d0d94cc0b68e50e442dfded4be7cb00bc27
║  88ad87bbe35295ce05e35398ed571de27450c4574b8d585cd1bc0602ac15ebd17d830a27b475d98b50c2d77e341e5df321d40bf654ae0618b58aba0004bf44c6
║  33508343056b6c784d04a62128d538bdcf2405679230f797b5bfb9b07fe6a7284c3cb3f99666b5cc13cc39512355f3cacc93277183f8bc7c5771d15e524bcbf6
║  8dead1df6700fd5adc77996a153e1beb6d1a399bcffa1499b8bb76bb5525bcf96a1dc7bd4b5400ef6400ab40accde18f4af7ed1090c12b89864c1e0c01a340ba
║  7fe602c87245ad5ba499df7420be10aba2910b7728e719f901f8a2008cb063f9b28a1d90830167101818a9eb58defad18fe840a4fd3a3e4741d49a1fd13d7a28
║  49a9e66ff7754ede8ce3882607581e8d27fd7c6fff1ec9a4ef343b47da3e90138e157989a6eab6b5eba16e199c6d9587c0a1799fac3c02fa8b0173b559e29bd7
║  28ae6585dec3aee01fa633eccbdf37d43ca2718bbfb3a9524b7aed49ec5a2824a5aa8b311d78be67292e6fa5b49cfd786e14d5786321425551cd69a835a7b200
║  e7dd544570befd682e30f0fb385dfdc0c91c6601fd4cc261dadd6e973ec6a43b289f706270eab64613f152854ad74b2cfe79e30c49f66e931a5ffb7e0ab3f555
║  12ef0c6ec4584a321370eb141a5baf5f442873951f9b636f2bd4ac5194e53f0cce5f49046a52caf2293fc86336a3b812b272d2bf8fa4a7cbb2d4e99a772160ba
║  41e2cd0ee6510fd2a78ceacf68ecbaf4d40a5df69c86740d22691bb6c01e9c97f81298fd90d0bc7aa88c3fb09fdb35a23069276ff1139f36e2d2e6bdccd157fe
║  e08f8df23386eecda7c4f0e5701330f7c7ef47244c2fdd723f423585d3dc4fd78c18f5c2e9e3c1b0f2a931be1107a824b88fc4490260ad661fd0ecf09c85cd74
║  863466f4a9a7ab17deecc7ba87d5b982c436cc86943f7ae3b12f1c892784c9b7360d40697f35ef09f241b642d9ebc4bf35598fe1aaabf87cf0ac496824c47b74
║  f14529ff5c3f3446cbef85877a85e608f35d3aeafe77ba625aa1e456080cac13a09c15118123b45090db7f3548bdb6ea1b76c09574c9415b6bd48c4e4704b474
║  4ca3787511d43f3da73b9e417007ca417ce4e5856f926a92aaa7c28b1593558f67ce931dcdfbd68197d0bfa82ee42158873d1897f16cd6984e1fc6b9e98312a8
║  648f638ac0eb12256365d31180b795d940135b128dd8d5af163a467a5a2658ac64645627054fdb0b8cc5eb22c85a5ba8632e7ed14ecfb44e64560a5e24da6750
║  430bb27d02b7c9be3da6f6afe004d3d530a42ef04af3cbefae1c325206f816626fa77629fb518dc7be952a5001dd241e3148c6ae4d71ba424973c40592897e6b
║  0ebb11e3ac613c6edd9fc578b943669aec80cba1a9fffb0ea00a83bab1915f7652df5e8962df51693266f17adeb7a1e9ee1f1b670a41b3c421a891339337d912
║  88150e226dec8d811f7f696a401962e76b0de2a20c542ca61c095dd8f2142c45721d21695c02c3bd36a6ae613d0a723e7269d80e4fb8cac0baf5c7ab7f5101bd
║  7d52369d98cdf6220629bbb46b14703aa7aed841fa27ae0c32ad5f77abc165b25fbd16869e9686ef7441d1ba88b2509016a9e217b7ab5202f3d1ed11f0fef5fd
║  05f077cadd1f48b6015355e8b40eba9bf302912b43fc57c05fd8048488b3f6d60dfacc3ee37f5469ef3902d072d5e87277abca09ec471714fe885e287065f983
║  bd6051fa84206ee6a6ae6c0d1c6c855588fe97d69a44a8621a8e04bd2cd17f39fe3d3a16ad7a6d0f570d5171466255113def627714c5fb4efc5e61dccbae6ae3
║  14efea3f2c13f3b820a1eeb3d8626510f74fafd5b0689a08504660856c9e31529806d02f3b4b64af47133f63bf8980fb34a42295b9a9aa392ccbed6988e6e2ae
║  11079849f9917f6a2e2d418c5da5e0c5871dcd05454daad2a3fbaf0250013970998b85220f9df212f8fa78937af5ed6ae414d22211e4f1b9cca7d9c92ffa90f6
║  b16764ebd9859c137a40d170a24eb897881449e381bfdbacf1096252b5e9a06155ecbdde58548e4b7010e8553f36d10a92ada1e9d1bd59e44100af83a953f814
║  59da5430c17e27216206572e6c6e9684a795217572d5cf24595a195b8530de7418c59aef2f67b56917ce9f88681b7a0f3b6caf353784f8d7b15e41e59a3f20e7
║  77ce483ceacb33ece496725375892214331e4e5566b2117034db13856d1a5bd4ec928e22988b7caa9e781d9f351b57458e4719cfe68f10b7d8075e170b7b96b5
║  6b51ba7433014bdb31dfe7a6ae33982dc561e3409494acc2a475e6b2ce4a538d25992f69e22f8c00eaf6ccfca62323b0a1f7a6046e476aee1015c373ab80ca2c
║  1d95700b7beee8b4d903bfb48281212312035066f08e2e249d0957a9e86e0af36eb245cd3c1140a4b4508e257738f62239d3f9abd195f74e3ee03c0acea2383e
║  661a527aa3671c8037212406b52b63e1e6088c21c3f8dc304615ac2d8d60166da3248b39244bc2aed9230ce38f1594f89f00a355a90ad788185585259a5f2e7c
║  d370609b6dfe22649d7527c66038e511b95b5e657aa900dc5450391a129067b43442e4bea5ac117e3410c30a76622ea5b9ef2b194413868ae4f29834f45192fd
║  2ca94346a38631691aa2154f5fc8553d31422f2cfd6e2142e4c5c7df4c5847a2696cf8322d43513181c2635c176b81b8f145b206d53701e7d0cce775ef8fbb74
║  e8c6e517bf82f0257e2e3c5133c861b796ea223464dcd241d0d00ba881b214d480e8b4a77e3238634c9eb2f0d845c5eab4161a13849930e72b592897ee296d18
║  d155487c7f7d0935c772981d562fa0d20a828867343a0b0c4951589e5a9a43a575ed400595122ee4e7f1756ccf1fa0353820d98af9cf440f3630d2d4244d8c38
║  6d63fa86197d50cd489f8e184b8cd97a76b46e9c715783536e9c523343d7544903331aa3fff23a27560f2996d593e14932a72ceffb05700aafd8d3f5239dd910
║  e05953efd0145c59d751b884b7ceeb6d9f06a04eea4bb971dcf984eb778dec9c8b04ede6c08d977c67bbc5b47993f35e9a8a13e743e49a083d43a60c64b1d051
║  e9f8dbd39b7388e7fbdd8b8355fc68c4c3c175cffbf6d5e0710b8844035792b389597dd1446fba26eac742f521c431ae322c17cccd1dd4e93257578f26ca627d
║  2da84c30b3e2225c092ed1e2b80c27d9f3782d8de5f0fe924569f41717a498b0fb15bfcaf3e7867fa7406cffccbe236fd404e3810689ab6fc514bb1e14c8fcb6
║  928e849e49d9b77088af5a643efbfd87ea06e0196b6715283052a1b45a4f25905c6345ea3e80956f99e3a89da0e6dbc86ab112640ae84ebbccbd9c1384df6a97
║  fe70a4c3a6493ceda091c3327f0ec898c8bf99b0090e40b8ad83494ef7f594a368d0d4e60544e8af4fdec4941929d6d7ad75cae014693f0d209c40bb97a1b330
║  2bab9d299daf35de01db51c05cd83c92459f11a2ba5ffa0f8e30cace5e2f9771481caa3f283a678e4f6687d71816cb242bf875253ff6597a37f0c8a9b166e00d
║  d1fe7dd2f8ab9e24cc34d18fc876f2135cc647ac1a4b1e8690dd692389ffca2e96749287205bb73317c817388db1f47bc475d88674c9088c94521cced814a48c
║  ee47895ad4379cc38e3eebd2240ada957c8bbb4046f5a54701540900ed6b9a1d4b663d8527f8a88ed9498d32e61216c1269db56832a27163640159e698ccb65e
║  29f30c97bbdfd1e44b55a1cb7adcd25718e8ea17ed6e7374685a06f9b7460c5f28b2909332627c10db0ff4801b29a69044a4dc188d802162e6518457ba0bc8df
║  1f5d70a8e05bb4063947c228123967648f6e8f7f0599b5fda556839fe4b240f7fc1e7dace18f4f5da9dee61da017a657e7f1af24b5f063ee2f3e8ac15a24659b
║  7aab16149b263d3dcd8cdc636137d7891c6031a8bb88a4031380d74cc0f788e9e96efea51790b6c855cb6f2decb0288c5b3861927253aba811124ccac81442d6
║  5e6313f0f2301dae1fbae1135acf9d12bd93e42f5ba8423014eddd97cbb368f37a181084ff0744cfc9f36ad6e90924b680bf6675f6e6191d75e319f0d2fb9357
║  1c4c5fa5acb7b7fbebe0f17425576616430c1d684f2a3baca856187def6c9bb7803ca6d69790b3f57b34c6ce4669e64fc73aeca3e903554bc7077f19829ecfad
║  3e64e6a20f37b66857bd8f708dabd65de70d318ec8b026c28af3a5d31af78654b80a6314449f2c2d158a555bd9465f4a89759108100ad19476cf9c47cc17d1fa
║  e2b625ad12788bac2b0cef32de49c3bf9768726480b46b63a53ca58d92b38ebd1ed403d8167fc4af07456f040d8ff48e4b4bea28cf4f7cfefb3e0f65a9728d26
║  1d92593c6a0f5f3b3aa22179bbb84597586eca7f6e15a72a1f889a0b99ffbdfa9f27e7fa277f2fe7d33677a745097c6eb4fd98720249164fbd27d8f8b3a1147f
║  9bc1748c31578c2ada2535fb5745543031d865b3023d1abb1e9383046ae0b231b86b3128dd4f47270d10c94d7d26d7f39712185fbc3890bdd7c88717e88841c2
║  12a98659937fa2a262347d82df9a6bbe8640ccf1f4ce579581b2ab8c543f2c174487cb9f5ac5e421302bd967c53d3550c0b348c270a342a8fb55f035edd8a333
║  01a21926bea9ef0c828c0601d2ad6720f586ded98195d888f158d3c68fa36f5ce9981c26512b24b1f1a5732e2211e24f17caf88edae8a7c59c4f44ceb983bd4a
║  34f35d7bfba27c991e7c3ff867f129d7a9875787073da5b29bc819d0e6b04db2fa21a05cb010385eaa7f21dde110e7a24a264153e4afd29ae3089f304cbae790
║  0da0be9366a6cb689653d096fe5d88ee55a6103266a16e9c26c6dbf82ee47366d3f85372ce271b54c6b88cd2ee4a33abe2d7fc739b557bee15f3931b25d30040
║  56c280daf928f469113a39517729031190c5319eb5ce84c4d6943a090b3b0c8b882ba8ce6a14ef848bc17cd5436094a4ada34cc4c3b6eb2ba04dc19327a01bb4
║  64f94b870d2d4006a47fa56085e57b8a918ab3e3319ca42d323665580ae8833de1c8f1ea673e98a4a9840ac4db4933e4c39a842863309ccbc515f923af064dd9
║  ea98588892a1959e75887e7be1a34162f115ae87b72048d87a8539567b8f64ffb27e7dd488a0e264d2625bb6de469e4d24b73f555864ec2837c7de0865b09f7c
║  536e887ff35d07979ecb0743ff2d59a208b8486268b08c564f0f0a1f45ae9ef1c0f0de5df18603c32ff1ca21b8379075584cc12f47d3dcf37fdf2d651c36abe5
║  30aac8884bf42e5fe47379a57a02ca88d4d9f95b8cdb660e738fb99bb8d3cac60c50e207f9d51c9cd8bedf775facc695f0c72593445de27fbcaf959a9fb5f006
║  e9aa226b7362951e80463d99474a676952b9e505ad4a87add5f98e979eecbfa37baae5b92b1c13541d15321c692975c6bf1ac34deb6033ac4b2b4de74f281f2a
║  111f78885c49e1f8624ac2ef39caead0cb689f2307aceca74c2579edb6b0bbf325d7edda1b1884bb4afec91a2d04931640f6b7d9ebb8d5c5c4dd86d839df539b
║  9ac02ce834165f9aeb1757e114c8c9b2e06ccd7fe44b6bfbdea1c18f713580c3e246dc3c5fa701d173b0b61440f794153d060bbca0a1e4d748d3d41e66e5209c
║  41bb75ab52818e4511db1ecc25e2c3c3a687b13132fff45271270fe9fc9b5e391097ebdc7a9de8fa047025d5f2a2bda623ad2c5c1d892063a41aac854d561767
║  567ad528f5646d98fe5e0855a3a9cd89d1c52e4c4fb5c2eba1407cbe60ff7aeb67c931a0bb5117c38923f3fa210367b38b28ed5f7a270361b5d75ec8bb3c459f
║  5674d9a6f08b29d0abbc10dffc03ff2619a60fe62003ccd13486a6c5c57ea30be98608ee81d661ddbb4d317b69b86ae7da53d89d2841e4572ab5bc9856685270
║  85e7542fc608056409ea02f417517ff712425766766ef2229f7df1abf3cfe1bdc7d01ac31ff72b3280fbe793d4b4d9bcb0150ee57c8bbc52c0617f44ba1989b3
║  02122940587e8189c8e5415d747b828830e02a2d3149546c999ad3df394d768dc1c9eaec0f4a5b60676b893c415157c2ef4b535d6a80e9f40000000000000000
║  00000000000000000000000a10121c242b3138
╚═══ 1 ═══╝
*)
