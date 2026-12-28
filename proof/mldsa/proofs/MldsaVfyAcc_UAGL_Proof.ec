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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  7f370d8e0ced1e7ceb3b2817c35fc99e232778e26e8c50eae36716e4b39e8c656fd2520e5ab6b0b78da6b82c5ce6fce6deeccbbcec3f4a9f9e9affd2e1191c00
║
║  7211a1c50f979f1b931a8f84e0c27fe05e7aeb8bc962e0ae93bc96dfb8ab8848f94ce372680498327355cbaab75bdc568e489f622b904f97f4ff4fdf3cec4022
║  31c498a87cc00a72862d0bcba12179bf706ff6d091da5cb674471139a091a342fb52395584c5f6d79ad0cba88b3f2a89075a96c7b96955a6dd9668d58d051c6d
║  c4143c0b3bcc42e362dad64b7dca5344b855c940a90a09859ecebc4f2c3a2eee00922cded5f3c1157988afa2ea3137192066ceb67298a34417fd75832a450851
║  4beb31e7554f788aa911a17a98760941fe3babca4ddbefb2484c7ed3c7aa3f637408717addc1d47ac779f69151fd0b4745aa2a52e619e19f2666f05f26685738
║  96df80e21fa7af9ff4b8c11ed9aadd3e91427e5175556ffe17640c11cb08ca52f4a54219e92c6984badcb8366a3fac9b97ee290d3e592a921a120fe2342985d8
║  1f441eab5c70f8d9a5f73c124f3c42c76aca474baf39b4d0c4d14299597fdee5df4cdf6eec7ec0ccdf7349fbf92d98ab3c218d955e1fd41c0ecc2786bd350c31
║  3ad6d5202a0b696cda5d030ceb7f11433b884c00fe4c91e66bb2609bd93bb4627d13f458a366776330cefef5d0a578dc0c27ebd31cd2cf5fa8b8b67c5cbd4ddf
║  eccc0e94e778307ac3b9a612981a08e3e5581746a24fe8564389b2a08347d5d7f07b9e994ea1ea2f50f8b540eec8dcad6ef1ae3c80a9348a36ec4d22cf5ca3cd
║  cb79e54c5e652911878e67da7772b720dfc993a586449e51fe8ee42f054b0aec554d3d35e875a14ed642d44f58c0615af445184cec5421dc57008caf3da88ca0
║  e9229c0c555e048622fb392e48bae0ef394b9377c87701307dd2d7fe636d34f16ebaa2cc6938364a6f78d3ff07677c886e12d6ac37ab08562837d8a45c51cca7
║  de116fa60495e53c535e1773d9c6c828031b5a039972ff5adab1e532cdf07ccb212472b30c8d932aa115028fb3f4970289c5e98e45bb7b20d072e529fdfd4e75
║  0389ec6e5fb7a5390f88b9d9b4980ff9d206da0e1611b811597a2f1239b76b7a7783ec45227d8afda5a2dfc3a1da177255102460d17456a4f2e0c6ff53f61981
║  1348ba14fed260ac43ee51838e7e047ec0d19cc669c70111b841dfd5ae50ee2eeed952feb61a62e4a2d25cc6ea06948c9ba982ed5f49dff9025752c8a811bd6a
║  991fb4a59f1a0e611c259b45dc329ec6558517446299457d2f7f09cbe9376bfa106d9bc8d892e8901659cd07fa3c8613d5ce31e763c36ad12118300e1c1f7a33
║  4212584e4739088c1c4308b22fc1b087351e6b73e0e4677a52564f8425a362e442f547d145103fcd610614f94ae62486da562d6d18ccb52e2d613e7e69efc4c8
║  14d4a5ada68fb4d03be62faef5e5be7340cfb238d8b07d1ed7d9dfdb41698d9f2588a8b9c18d8b14629971f083a7cad30d2347ec988c4574f86ec369042d145f
║  6fd02569c39251a2c05fe33cf9559b4cb03f100fd525cb26e15d3401085ed8db5b801472565affbdbeed73385087f91cb7258f8d12f3a654561d6923b1024ba0
║  7c45438bdd45765e88604f0c14ee99b1035f7848fde3e3696cc82f2a1424a439d668889d70e512bdaec165f85b33594d9b4615f1abcc5a32a16a2f760307402d
║  6ad215c55815ce5dd8a3670825c7db55751b5f4035019758f4d8378da2e764be137289cf177f84ef4d0ef31cc1c25cff45a4f62ea1be5f808594ba98afcf2d65
║  2edf02565fe526a444e901add1ab30c3a7ead6fec5dfc96a8d2c610b18a4a40b590c829084e0ea42319fa4919e515e704dd6b53eeac62b1d4cdd2ef6604015ec
║  ea70e41459e169e3e4942a4b8eb6110b88766e13590a8ae588ed71b6c2d65f1cadbf8ca4de2b6e5f47850b12939425451b899cd231e07af8f02051adc6f227b7
║  7cf8bf8d514bffc7225705a231d63d13772809a8e3bd87fc9acca621fd52490d8c7dbef3a3d9400f0d2983bfb9cfa6cd2e7017fb33f489bfc45ae56486fe304f
║  c1137342ca2ff65885dfcf3371e8f21f66d97b4d4859366b9f1349ba1c1c11d5465ce2fbe8b1ff17896d94bf2b0d1e0c5b69d1597291c8a24377243b1f1ecf9b
║  2d310a21af1ccecea7098ffd4b0ee5a8ad806a019257bf12b09fd6b04d666406241d970efb07918a0795c7e45aed61204ced083372fc79c491729ea04ccb74d4
║  0357298be2785d1d85347168b241329c1b1bade59edf405af05203061c90db77eb17b2e6b49701e522535d272799ba5a3f053a1ede78ccb0440ecf0758ef46b6
║  71db64754eee3c25482c3feeac58a1dedcb5da1033f6f0f39c6a5f39a5669ce168ae6a3213fa36718a71d5a016425980d764f48ed6857819f0523615b8d3ce05
║  852463450b98d12fa94c9090c084f1d82cbf6204983030bbdbbd361ad028abd65dc0035fb89a5732ae110a065b1e493b5fecc375fffd230a0fca2f43c2aec8ed
║  20290b16772deca57ae695ce24f9a666abfa7a665f1e02ef7adc45373bbdec4eb2fee62772df20ffd2192906a054cf7fb29b3b6b0974d252a686ba48532674c5
║  315e6f87aee89cdb9563b76534675d3742d4eeda87ee19cd9cf56222e0e29f180c62db6e8d7e20b802fbdf19a6fa445d0deda85f527768f05f91e67f1541a48e
║  00ab380d04eb7e589933cdc4c04e271b990066c81d9050374b32f5d2ff41da302ebaa48641663e2fc68f1aed30b58ff055e08bd32e7d84389a586364ee49a5de
║  4f1fad4a70814f3eab9649c18cc333fd169be3d3b8c203155c60565a353ce248e19ad8693d955fb61a71f748c96bf5376a695326c6ebb40889a5c4fa078b7aa7
║  3064a2cd3f5eb285d00c82ae21d74c1fd3fae5ad0189acadb38671d96b31c585d294cd4e1ea87ea479050d2ea6896eb18bb24fd9e81e714a8ea73b28f9eb8324
║  1dc8a35e2bfbf21b8874c5fa6a9810ba9ed851643c5cd87c061edc5ce0923d18b39c2874a9b31752353691d5f934266abb559bd8d4f5e2cd7bac2dba9274a53e
║  74c24114c286a189ca422f460009e82f37a9d97b8fc0f873ac71e599921210385cd0f0b67b83cafe180c874f9585b4749ae3a35f16b0fb6f274035b96d435b9c
║  e0b130bcc7b96f422337636569ca71fec04f02bce8dd94471e870be8d4b509f94fb0f5bd8f500b795e58d341b0b1d1de28e6d78b4ad1402b424a9fd590d82268
║  4043a35b2136dcf6f232ac8de4136c33eb08531c7556f821b35e5455eec38cf506031cdea22a3a8d83d2218f8eb7e1a55d57e86977696de6984c69c1288d7e02
║  34c3f24e3b41b19809f4609cb5f6d8c9f33f74b7bb7242729ac2deda7e66bafeb9bd8bc3d9dce0cbf58e0c3af7299eb1367ca6bc50ab1252d845d6b9cc2a895e
║  4f0ace8ae0faf6f565d7e064c9fbabac4865104451b4bc96e57b3a4826ea843bc235a16f6c00f2e4139d0934ffdb4270e592e170be39bc5fb0cf81d5a67bebf8
║  222fd73b7dd74a73cf163e0dd07947b2b3cc2e86234a36a7b077efa82637fd2e014c57d156454f991a11c7575b58adb1a46435c6fa5b06dad0f83cb26cd6ad2f
║  0e1124272c19ba2a0652004e1a99ea89a04d8411ccc644444cd7a66cff2f4e40edabec758e28e8d3ae857a628c31b9dff7ab6304daeede276c91a5896605ac46
║  418f10ef115d52de803ac11a71187340fce65f4987afc881c6237de311720528ea3d69cff0ac2abfa6a5ce80fc37825f36fbe96b742c62158b221b33d72678cc
║  c34a647db5b6c922e7eb909f747bdc0b5fc9310e8f122f30bcbb12e987ad0fbbbeacd5628ffaf97bda0f5c7f116e414cbf98619cb7fe0fd0ef2d27641afe00dc
║  4318fe430b7b5dc9d984b80e2e35e72ba5dc391c869812ea0df6292cb4879de00d36a22fe19fcd54b05f4de70516b819265e08aa45b87c03b9780e7651f9b734
║  83e7586c5b8d928a3fd63e29b4047487e373e888b90cfbe18b9594656b40d032f2560a57badf70160bc77400c988d933e8263db0f35d6f12818c5c143dbd115b
║  2628416982e2d9776cb012636ce8f26d214c843e3b05840eb33151c87f327fe72537b7587adc523642b223847fbe56119154b0626ef51a247f33dbd804e593cd
║  76d3431a1ced7bbb204362a5d895eb9d04ed046125dde20ffda39dd08dcdebea1a0b93c15456cd0aa76407eb7b8f2b2fffc9671d0c7eae40eb16003425fe4f73
║  e12d402256cb48741ad3714269decf9385e815ab31f46ee45cde3b06323cd3b3d75142d61b4311bed8a693731f4ed902f8c69019766481f0bab07f7dc29fc429
║  bf4996f5d183966c49b0dfbb38e84d9506b656af76e56d4b66817ccd5560f5862d80d8404210bb87bb5bf7711ff6f51fdc0af3084bd509199336b5b1d605d94e
║  243b73ca039827d63e1c3522aaa25ff477d51214126c02d2c57616eb2c578534eb094372b3d8b3f988f326d919be936cb57e0783533c94b0722d274a13c4b25a
║  88501f08ff46c8d2af698be85c77e5c4f6f811551bf90b057acdfbde8bef239533c12bcca299ba5a9d7f7e1c431bb5b9c7ed25d815c65c0a6f35b079809c1e25
║  badf0afd67e552cb12560fad38e1ed80b10cb62be93e23214ecba3f8477cd2afba5e0b6c6efa4830397cb3842b26a2ace72345067c37250a8debb83eeaa3ffdc
║  5885d3189678ee19f317c3339a081fdb767f700eb773efa7cced9d3a0e041883a6a46f1f27d36f83a0306e4cfa7a623a777fb3aa61e71698d8a48389ed800190
║  9799004fbb867e8099d4728a2ce3862cabe44092d85d86c5f152ca2e471de6820196aab26939f576fe0041a6e4e52f5e44859ddb491ae24af28a2560285041a6
║  1c87be03a723e2d13ee4deaf44c95a4303d50b2a8ae4576df0221457dac26eaa50b48a075e4a33cc9096b96c4d0c803a40ba21673f8e236b6b750a043669f13f
║  3bd8c5a79c831d66e639f0bb473fe03c9b2f66e57192bd7b6bd4269ee71464506a6bd9b96d6959d392dffb3500933d5fcf2c33f2745a40cb5b1ba0fa6ba8a051
║  4b7a6a2a2c870360cac4a0125203b0b1a1a72548a5d316a507728446ac5b250f7217315d976268a5cf0d069d60bcaad06115f1016d2af45a42085579959d68a6
║  2964878602f476055c180f57a354d066cc131286acd72bfa28f880e3a904b294d1d772a24bc9284cd075090457262c5aa1c22ab49df221282c894fd4ce6a7bc4
║  a6ea1557e3f7d09c77416de568b76802343bc17f4571e29fba743cb7e1b00514f26cdc937fb0cc20abc1a7e9ed90a0fd255b65bcb0bfa6a72370a363922ee90e
║  a767d10fc56a4ec924d15ec1021a6c9bb3b24da0a72fad2bcdb29549a474ef9b60b36fa7def3dcf4b9d198a3741e4b1d7e5783d4a4b47f0d6032f3229a6706fb
║  f1593148c80764b080a52540d78f7c51262d4bcb66fbea8619d996daa749dba6ec83314ab6971cb9c5002811f42bd0f205e26549c7251d91f0fafdc015d9eacf
║  2216c7b4186699bc437c3630b33b004d503948d72d1b236c5d0c9580e8cce77aad026ceed5f8d30d3314bbc7dd4b8e436426dc35bd6ef7a2e4e55ca3365ea544
║  f69fd9193c71a069a5cdc303b218a5ea64287c7f167bf41910a421a389070647531c77bcbcf4b611f73a5890521b0ce9ffa001309897e79908bb8ecc152309f4
║  2f29086c642725bc2a4640f215d594cf6122d8922f54214c5b93f14c2637b58989e09a1c0e43a82b3819ae5e345658855672fae4f912d0b224224101eb4a4963
║  4cd40106bfa074ae6ad086af30a9e9e1dbcd7b4ba07fd7ce44ddbe43cdbd82d0f63f86fd5105ddeef19b31c8b2c5dfccabb1550ee58f79a05d72073ed97cc020
║  c816fb0ac66dde28b08f56abf64d4bff56112018797dd635118928f0fe45169e495fae6f46e4ee905fc4f9570aa323ab2af38b8e10713b48bddf174e16a37d1e
║  dfc93cf8b1d2d2325783ca47f2e6c9b1092736788be72d33c5eae64cca8e9c595283bf8a74f2fcdbc69efe12db0776cc8195fafbedf23cdc2ad11fbc40c98d58
║  c4386b6d1f4d09e0e41af4f0c72df078fe0a78eca7fc9d49e169a5c46c98ce35b220ca5b46301e40537a7a8b1cf73eba597f2b627833bbf61e6118b314a0b48b
║  4dc20e7c0ee9130b57f8aef0e2e85dd8d38cba02d8e7f9a3263f9429fe3c28a5f24c0ce970a088e01528d21a347b856f0404410f2eb93c6c33838dec9b2df97f
║  457f79cf28a87306cbd1c6a19a3851a11a4465ac062642f7b6e7c8ae425c82c79809fb34b07dda9390b81ab8ace89362f76383ac1e7157d4c543c35641345114
║  aef30ef665f88257f2ba78bc6d2e0023c8a4ddeecbb8e161e957049e4e8d93417f5c8a4dfc895d19b507bbcfaafc61003bbb07fb8117a5986e5644b770e3c8d4
║  871ff26994cf88fc710883e2cb2513ba59737b0e97f4d44f9880008caa2cd4e4e00446128c429403592742e4d3f73c4990e1e6515eeca3f17e03dca3305572f1
║  051027284d58737f838e9caaaddfe632528b8c2c5480929b9ca9b5c2dadd2047b20a3384a9b8cf16495c727479a6b8d433662352a9bff2000000000000000000
║  00000000000000000000000f131e2127303237
╚═══ 1 ═══╝
*)
