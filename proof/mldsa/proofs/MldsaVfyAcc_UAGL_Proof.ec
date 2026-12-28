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
