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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e9adaacd45ac76e8ea3ce589e9f16b4bafde8af7ec746966c34b65b7ab334affd9b94d0ad98eaa3978b9f099306fd00c3871dc88c4b92bed2c1e06cc27892807
║
║  38ad7714eef196cbebadf63b8648367429c07e85d1e0778e47fd39d6176d2a802ab6da98a44ae53056af2c66fc94ef512171c96e2f57b1b7cdbca977c8fae403
║  9202f3fd7c6cd76a340c41ffbf89172f858138b414239dc7da516a38b35669a578bd6ebaa2a2561c9f192553d9d170e9783bf5fe1e181f5e208d75fc8a398a11
║  faebf7fc440a906576470aadffc70f612addbd09bb3d8cf4ca931a7eb7b137e0070a89821fac9385676395644f23a3131b0e27a0ec3e3663b9163a3554248878
║  8d4d2f4c49d9599b4c80d763a5ba6a3a44a3d5d01857c8de647d0a8a4adf66d96410bd1a355ac4b015c723a4aed11bc3f7ff47ae808c825edccdb10e64653e60
║  3b09c36e216989db22066aea8160cf0d7aca4b2a376b059869ebedfd058120020129f97e9ba8858db3ae3c211722c6df414658c555a31e995a6d545c7d3a56ac
║  522e6eb103048c39ea09ea555e25f51859d0ec5d963d69f59feb36034479d78baf547e85a6e98f597970793c1ea54849701b74829d78d7e481f98506d6f82a2a
║  a8c5ea9b868cb8efa113ffcdef9184f069eed9e792b4d4ccd916a440844b0073d9757122460e6ce3530afd62e5af7ad93957b8ae5e6bce6463fad214bb28985f
║  486a67a5a826d4b416a356d2b54bccb70f55271fb19f87f4d631b97dbc5ee7b135da25aeaa58cb92e51db634d6f3d23e2f3f0b0c369edeaa9d783e040a742fb4
║  06cd8f83c4cec5c4ec55fa33f7b00516e3b882ea5c95671f64f062f4d6ab87b266549082dabafe31cf9684a307e5f6637d6d93d17d66a15f940de5bd5c32c57f
║  c5758dc4c6027bbcafc46cfe6f8d17b993d5c2d8dca5b97ae49772e04c41814a32b6973e9c9268b034887d0cc617f25890697b0b68970d06a3c291df23edae72
║  403721dc62ac08fc35861be606a62cf3f589e349ef063052d37cef811aab079edeaf79b1c7999570dde5a819f202c00b7abaab8407cffc2ae43e4e8b62f5a5f6
║  9ae21b82600a3307b77f17f170c9ac8a3af0002e1b004ca529d9b3795679dd73d0910460cb8a0b7d1e92aea2cb32d62b60d45a131203a5f8976f35ff1ab0d044
║  652e42e3fe2df23caae82a7623ecb448374827d3c9d5b20427830db9e273efdfad7ccb627c374bf1235f20a31719882a2e181973145e0621bbca9b5a841c39de
║  3b90b6add481ea26ca4b47fb922b7137704f9550b22f8f984d63af27422369f75ed1c442b3741e52b6d3d7b312ef9bfe8c19a33ce64584d335a8a12877610ca3
║  6f542f71a8f7423d60bf75f70710885e7b0b51333a25db114e6d66e85c0e78d2d2bc70a79258a606e6f64f663b0d6599348daafa7f422c8d7b4e8a7eea364ade
║  b503df9d1bee28ce1f81cff10ac9c439b6cc78e12687fb48437e26635ad7a24b874a5ca96f03efbcaa6eb815c50455d7b29d41af12b6002f491d88bf85a8761f
║  dba97b452e06f94cd6b716e58ddbdf42847acb3514f54bec6eae533e05c68d1cc1f5bc07c7404237f212d3ab9b7143098a6f8e28579eb8e968fd0d57223ecf95
║  a04e72e2cb68297d0b4089cf0a83d3ba34a02a0037e85764289b0b55ffa8bda0a7bd5562a31e0d08239b25608901d70c8945b521fe920a4224a2f26350dd1de7
║  349d8144a97d5e04181d65f99d098645b193e103abff4117fd3693fa961f47aa9f46d24cb646dc33ba109ee2ee5dfec4b4a80a04b093b3b069af809e490fa1ef
║  b03d6cb91412ddc6ecb336ec733a36af922c3b819d628219f8d45798a6f61aaee157169cf708a7b3b9a10e1520e19ce38f393bb259e4697146511d48f8ea11de
║  c07ca711c4f8c9594d2bc5a5a4af2bc1a0d9d4ad539fbbce1ec8d41bf168419521154e0329356ed25c8df656ad9cdeb76f76c8983c686de7209cc0be9ae132de
║  19b36f30b910ea49d2830793e4829da0d0f4faf0943bc56cace5b3edc3dbd9441cacdb1d163aed168f0e3d76344e1bd9c1e56802a0f4ec7de6ca11956d6a37c2
║  baae21b58c830a441b06b36cf7109a747e4f2499aad16c3385261caf4f458d888fc90ef8b0d4b0547881994598333be8ef4d57df23d5955f8f1e25a37fd988ee
║  045feb9e0149dc49bc1d20100e5672747884189c06eaa50a5076e4d9d68b04900cd7bcadcd7014d39db4355a277a164b5fc70eb970e7d3be995be406697687d5
║  6123cec91f25c78a67f43e8123812af4df5051a9dee0babbbfbe7b639194b72fba42699c36aaaa2fffb99bce1d2c8c4647f7c1954c0327f5c59fab6066790c06
║  69de1aeb1c9af97805356254815bc93e6c80330b4582a9d094f572a0949889faec7670def67bd644144f358cde14f1732e06880fb22ce304388b7817caa18721
║  9039fc2af3b1a115284fa3f8af302fa5aab1b213fda921d98935654027d590b0cbaaf2b8fb5ca696a187edf9eee059a5c5ac6ec19de2c4fd05203a433d43adc5
║  46a6ce244ccd97cce47399326a6208d5ca4307e72cbc18d400953fea6b04b1215b7cbdb8fa0e587b129f0d890112d5cc99249b074847b986464d6d970c05dd50
║  44dcd4de163d121ec6a4bff117a329924bc0d917eed772abcefa7c755ee5c20e25ef28227addeb228450b06bfb26baeec199308a9f19b1fcd9303db41b729639
║  d6c71cb29514da2d14f4c23e4f1c644518c5ab096034c9cd10360d8581a3f3139d5c9c5a99d399357b4accba0cf88ae2a4b9f85b8583078aaee54c157c9818f2
║  dcbc4d7defbe820db9777bfd54bf2af51c2d0934b8938d6abdad5386b7f6e51c4fdcd81fddd5e73393ee25eb12944b78da429aeabaa0bbcb9851ebb420b65828
║  dd9f712737ef7c2c13bf92e97f5863cb07ca5bbc05adea362814a60f3efa83c97835d3175599c73221ff58f072028677f24d6ff3a50abe4139f1c7d03c8758b2
║  1c9987bd18f5e332f3d05c2169647aaa3eeae5ba34b8e4207671a58aba3e858611fab2663a91b19a95263bd78ffbbb8c0a94492f5ce1c31e397381c45bd6a3c6
║  5cf01ef31250a72b2f05702e06ed07171e1b0964793a4bc0de98c591d4abdadfe1a1352a8ca66a27beb5c818387d3af5ee4e89fcbe7fa9ac577260f76ae420f9
║  73717a046e49f5e33c17418a3b860fb088d4c74ec23b0353d05ff3a959aa5bbc5e490c46cffc3d59df552fa8ac5595ca51d39a53bf6ead7c381d8d06b9d47f2c
║  48f9d1b62874f573d68d549e2c60420b725a72c50cd09a343edeb18cc3125b9cf4f9ce8f8da5d082f330fbaa8f536a0aad3baa137adc155ee304f36acea712f8
║  448ce0ce727fce514c6aeb3fa89803e9f403e0e1fce98e2631a182ed954682552c5a7135aeb386db99e981ae61ad9fe162fd21aedc138d0e94d7673e57814941
║  bba80522afeeca6459657c0b48e9d2b228ad0f88a3f2d605afb6d652018c0c1f9b950d99834b32e11326510d76051da002daf86d48ff5f67d36ca3a6aec684d2
║  e26359354f307dcc4d94942a620b4baa4855b75bcb4783652f6a50728f447153df0d9739e50f3a59edd1cc7b4b4cfe98afa9c4ef99c290a8e9ca22aaa395935d
║  7bc4bc03b415240255bab48ef0546a56b33d1e242650faeafb88ced4547399d5a743f40e5d71a29c6c941c819c85043d8926bba8941f9f0fc6c463d3123411a2
║  9a48096a5601dbac72d43aade408053e5528529cee3c06a6d325e94cac5110cd22e790bedc433f16c62c2fbbda3effdc6f6b89b6313bf6a5044812c873838b88
║  d06ec12fdd8329830ce568ef177d292e2af4670491bd45cfd9cdd0309660b8b6717044487d794436d8b2d65eabae674bf725143841b7031e66ddf4b70846ba13
║  c698dd35ce5673ca057689186e29cc8ed0d950170eeb27a7bf28d6a89a9154f3389e8cc0e7b3d68db3c67bc74466dacd1c610f0db1255ddd79c42647ce24c268
║  b88b6739f3ce58febed9b6164b6911158f8d270298a19b7698a3870114dd2e50f8ae38760b27f1861fc5be6ea8df51162133e73185a1ede9173f7a63c2bc7557
║  b2f4180262f2f8cfa7c4d81a136bfa5375718da7b24fdc26ae87d72cdf26a011e5228a32319addf35e4815f69720db7ade96503cfaa2de2a3bae7c2fc482f203
║  e87e9bb4d570210683de9e8db950eaf9ba150770763d4dd74c2abcb7051fa1538bdcc779eee6760805f4f22746b9d1f435fb106e1636ad023b5d27c4f09d4d6b
║  bc14722c4a8e0dabd3b63c2b9d03f4bd23d6cd664762e7178446749b476cec87aab8e2ba584a668f58653fe49384bb8c2d641604f83a5a15ed01e7489a15a10d
║  748600637b3b1dbd269db87c2559dea6a357822654ef57390560f5646243ff23267b7f3b256ef9eecacd26b7084120cb4700794c46791fc498273cbeb7fe46c7
║  e8f4b9e8b3b97eae48baa6e2383d697cb578988a41267749f4e7c899da8f7749f591c681da4ce7a8b5e19bde3e89cf8392d10b29b4d0dcda340341e3d33c239c
║  6a000cf1bf7458e67204d98ae0259e4de393f2b984c03bf1561f30dc16ef64ca203b5b78f0f353d6408b337eaf0e9dccec2947b16a899a526831ba569bf353bc
║  c1fa0e559bf2636bbdb36b47341b31e271ffc114c9d941c72fc760126e1eca2e584a44071a47b4a51799a4e06a3a2b15bfcb94755652381db4677e96e23a44b2
║  19b186d7d01d4b0f863aed7cd79f7b4cfbbd6ed95c88f853ccca56dcf28a8bcfa6526baae299728a1387dfed3761eb1e46741f392364d5e9820eefecaf3ad666
║  9e7e0ac2e401bafc47d02affe8a2e6c5d749453f22abc2b84c49bbb39a9966fdbc239ad44d7eb7942207cafe07213775ef9e41d8b8d5015afb5acb4fdc934075
║  db5a40d4a3a17db08d786f334ac6ea9348e64de048e1e221dfc53e87a34143d815d5e2180781af52e10ddb7c0fe2ffc1726329b1b3b38f952255c2643a75bdc2
║  949ec4830a72e2c0dbc7853845ce78eace6d1a9a162dffd4c271aba051e9ef048b8aa91c16893844fb7c4ad86b6014f30640f2fee4e0a29ba9ea4adec8c6c056
║  7aa39e77ecb7df932db585fa8d7cad319a5015ec3b3b563f8db21a5d5cc7742b94d480890718072a624b9b92e71c752ae56b8ab3f40d6c53862fa61b4a2b2f62
║  0c7f7fb770fb2dbcde21cb69109076e124abeed26b77696541e2f03835fbb86b25e4c3cffab6aa4b65564d48e30a407501170a573b54cce411fac5c5d6f4a621
║  66f59542ff076c8d30894e43dd024997afa570a17dee55c075a1f204d931b58d58de73548d7f73b69449cb76c813fdb65a367266123f1cc97761cae9be138420
║  5c4c4094fa12841d8de6aa1bba3776dd1436587e7d56a62956bfae3423b894b24b891ed15fe428e4efee3d03fd8722353168c3fb3a91e8bbee1b8a7eb821f599
║  45b4fb74bb544f286456bcc296a8178c51a5a36289fdd535bd8124d7eab84b773cfb22b7acf138dd49b2ba2fc3a64d9ceb793c2972efef934a19aa320e124939
║  e90a6dbb67dcd8fde318bc3d8077923b0361626652ceb37ac544e05a6ad5e54adfa372ecf2589a21c71d7704b0ce075a61ca4783c1191a45f23b68a9d1b02958
║  f23ba6bb1bbc2fe763660a72ec778c814355bc526d39ed738add54aa2c85e83947737e3cbb9c0512243dce2277aac8c0479b7891b306fdf7c488f566b4ba7dea
║  79f28bba561d2c00afb9514c9d4005a947fc30f3bef589cac751ba3dfbcd58c4a496bb4abe35c0f957c1bdc90ac0be711ff6d53c0b982e8af19082b1f6f2d5bc
║  96baa3a0d4e7bfb4087a43c667e77b87bd13107242329eb6a07a60b3ca92b46f290205e996713542a2d2f591fd3c4a658115942b24cf6ff7d50fb2afed9284ec
║  fbde4e58714c70ed507d41a55635c83fc743b06ddf7b02be11ad94da287740067655f5cab0dc42359433a4f0160e1c5f904df2f9825321299e6b6a22d193b7b6
║  d083f264b1f8b1975ee164497b03977ab8b3f7d1eef396175c33b6130d85eb1f0b2415f1db67674191097915a74479486315caa141f77a2f2478da5d2d8d6c03
║  cb87a68772bc20078ac4dd567d15cf73f07dc3efb781706c91b69759215cc0f396e2300a2f5ea20aeba94cda17821d9272b69857cd2785cf45c388bda08b6fa7
║  849fbb4283bc4da9d260008a8f28945f4e20b0695a49a61642c4c15e8648fbd3dd7665577c770c345048031dcf3a59b61f197bc28fbf8cb18ae2472807f313ab
║  9774469f2265316f4e463fe79885ad7b5a76c29ae2936f72ba49f76c2bf7b81b1e9d92594ac6783645b73535c2fcd6ad062e81c19b53c8cb53ec487eef714353
║  ade527b75c0424f4a38192c25b658526a89465ceb7d302eb5255fb8863e40d757dd091949147da1403563f5c39a1059c7ed42fccb616712be7d68df1df871529
║  4d9ce3e8502d7525c3dd3f33e7d66866a422c39a0d038e0e8d2ddbfd3e0e9e71cb91e031c1515dd82d8d4f053e7d43d68980c4cb69debafb8e3095aa41760c88
║  62e6474a8185989fa0a4daebfeff0a0b2f3241467b8589bfd6e5f8111230536a767c97d5e13538484bbae0108190a1e0e7070fc2c6ee356774b7beff00000000
║  0000000000000000000000020e1b252b31363c
╚═══ 1 ═══╝
*)
