(* ML-DSA.Sign_internal (FIPS 204, Algorithm 7) as a function of the secret
   key k, of mu (u) and of rnd (r), one attempt after the other.

   gA, gS1, gS2, gT0, gR   the matrix, s1, s2, t0, rho''
   gy, gw, gct, gc, gz, gr, gt, gh   the values of attempt n: y, w, c~, c, z,
                w - c s2, c t0, the hint
   gacc         attempt n passes the four tests
   gfst         n is the first attempt that does
   gsig         the signature of attempt n
   hbp, sgE     hintBitPack and sigEncode
   gres         the result with at most N attempts
   sign_derand_*  the procedure of the specification computes gres           *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib MldsaKeyEnc_UAGL_Proof MldsaMem_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* The packed hint: B i j says that coefficient j of polynomial i is 1        *)

op hbi (B : int -> int -> bool) (i : int) (s : W8.t list * int) (j : int) : W8.t list * int =
  if B i j then (put s.`1 s.`2 (W8.of_int j), s.`2 + 1) else s.

op hbo (w : int) (B : int -> int -> bool) (s : W8.t list * int) (i : int) : W8.t list * int =
  let t = foldl (hbi B i) s (iota_ 0 256) in (put t.`1 (w + i) (W8.of_int t.`2), t.`2).

op hbp (k w : int) (B : int -> int -> bool) : W8.t list =
  (foldl (hbo w B) (mkseq (fun _ => W8.zero) (k + w), 0) (iota_ 0 k)).`1.

lemma foldl_S (f : 'a -> int -> 'a) (z : 'a) (n : int) : 0 <= n =>
  foldl f z (iota_ 0 (n + 1)) = f (foldl f z (iota_ 0 n)) n.
proof. by move=> hn; rewrite iotaSr // -cats1 foldl_cat. qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

abbrev kv_87 (v : MLDSA87.PolyKVec.polykvec) (i : int) : poly = MLDSA87.KArray."_.[_]" v i.
abbrev lv_87 (v : MLDSA87.PolyLVec.polylvec) (i : int) : poly = MLDSA87.LArray."_.[_]" v i.

phoare hintBitPack_87 (H : MLDSA87.PolyKVec.polykvec) :
  [ MLDSA87.HintPackUnpack.hintBitPack : arg = H ==> res = hbp 8 75 (fun i j => (kv_87 H i).[j] = Zq.one) ] = 1%r.
proof.
proc; pose B := fun i j => (kv_87 H i).[j] = Zq.one.
while (h = H /\ 0 <= i <= 8 /\ (y, index) = foldl (hbo 75 B) (mkseq (fun _ => W8.zero) (8 + 75), 0) (iota_ 0 i)) (8 - i).
+ move=> z; wp.
  while (h = H /\ 0 <= i < 8 /\ 0 <= j <= 256 /\ 8 - i = z /\
    (y, index) = foldl (hbi B i) (foldl (hbo 75 B) (mkseq (fun _ =>
        W8.zero) (8 + 75), 0) (iota_ 0 i)) (iota_ 0 j)) (256 - j).
  + move=> z2; auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 /=; rewrite foldl_S 1:/# -h6 /hbi /= /B /=.
    by case: ((kv_87 H i{hr}).[j{hr}] = Zq.one) => hh /=; smt().
  auto => &hr [#] -> h1 h2 h3 h4 h5; rewrite (iota0 0 0) //=; split; first by smt().
  move=> idx j y; split; first by smt().
  move=> h6 [#] h7 h8 h9 h10 h11 h12; have hj : j = 256 by smt().
  rewrite foldl_S 1:/# -h3; move: h12; rewrite hj -h3 => h12; rewrite /hbo /= -h12 /=; smt().
auto => &hr -> /=; rewrite (iota0 0 0) //=; split => // i idx y; split; first by smt().
move=> h1 [#] h2 h3; have -> : i = 8 by smt().
by move=> h4; rewrite /hbp /= -/B -h4.
qed.

op sgE_87 (ct : MLDSA87.BytesCT.t) (z : MLDSA87.PolyLVec.polylvec) (h : MLDSA87.PolyKVec.polykvec) : MLDSA87.BytesSig.t =
  MLDSA87.BytesSig.of_list (MLDSA87.BytesCT.to_list ct ++
    flatten (mkseq (fun i => MLDSA87.BitPack (lv_87 z i) (Params87.gamma1 - 1) Params87.gamma1) 7) ++
    hbp 8 75 (fun i j => (kv_87 h i).[j] = Zq.one)).

phoare sigEncode_87 (_c : MLDSA87.BytesCT.t) (_z : MLDSA87.PolyLVec.polylvec) (_h : MLDSA87.PolyKVec.polykvec) :
  [ MLDSA87.SigEncDec.sigEncode : arg = (_c, _z, _h) ==> res = sgE_87 _c _z _h ] = 1%r.
proof.
proc; wp; call (hintBitPack_87 _h).
while (z = _z /\ h = _h /\ 0 <= i <= 7 /\ sigbytes = MLDSA87.BytesCT.to_list _c ++
  flatten (mkseq (fun i => MLDSA87.BitPack (lv_87 _z i) (Params87.gamma1 - 1) Params87.gamma1) i)) (7 - i).
+ move=> z0; auto => &hr [#] -> -> h1 h2 -> h3 h4 /=.
  by rewrite mkseqS 1:/# -cats1 flatten_cat flatten_seq1 /= catA; smt().
auto => &hr [#] -> -> ->; rewrite mkseq0 flatten_nil cats0 /=.
move=> i sb; split; first by smt().
by move=> h1 [#] h2 h3; have -> : i = 7 by smt(); move=> -> _ ->; rewrite /sgE_87.
qed.

op [opaque] gA_87 (k : MLDSA87.BytesSK.t) : MLDSA87.PolyMat.polymat = MLDSA87.expandA (skD_87 k).`1.
op [opaque] gS1_87 (k : MLDSA87.BytesSK.t) : MLDSA87.PolyLVec.polylvec = (skD_87 k).`4.
op [opaque] gS2_87 (k : MLDSA87.BytesSK.t) : MLDSA87.PolyKVec.polykvec = (skD_87 k).`5.
op [opaque] gT0_87 (k : MLDSA87.BytesSK.t) : MLDSA87.PolyKVec.polykvec = (skD_87 k).`6.
op [opaque] gR_87 (k : MLDSA87.BytesSK.t) (u : MLDSA87.Bytes64.t) (r : MLDSA87.Bytes32.t) : MLDSA87.Bytes64.t =
  MLDSA87.H_rhopp (skD_87 k).`2 r u.

op [opaque] gy_87 k u r (n : int) : MLDSA87.PolyLVec.polylvec = MLDSA87.expandMask (gR_87 k u r) (n * 7).
op [opaque] gw_87 k u r (n : int) : MLDSA87.PolyKVec.polykvec =
  MLDSA87.PolyKVec.invnttv (MLDSA87.ntt_mulmxv (gA_87 k) (MLDSA87.PolyLVec.nttv (gy_87 k u r n))).
op [opaque] gct_87 k u r (n : int) : MLDSA87.BytesCT.t =
  MLDSA87.H_ct u (MLDSA87.w1Encode (MLDSA87.PolyKVec.polykvec_HighBits (gw_87 k u r n))).
op [opaque] gc_87 k u r (n : int) : poly = (MLDSA87.sampleInBall (gct_87 k u r n)).`1.
op [opaque] gz_87 k u r (n : int) : MLDSA87.PolyLVec.polylvec =
  MLDSA87.PolyLVec.(+) (gy_87 k u r n)
    (MLDSA87.PolyLVec.invnttv (MLDSA87.PolyLVec.ntt_smul (ntt (gc_87 k u r n)) (MLDSA87.PolyLVec.nttv (gS1_87 k)))).
op [opaque] gr_87 k u r (n : int) : MLDSA87.PolyKVec.polykvec =
  MLDSA87.PolyKVec.(-) (gw_87 k u r n)
    (MLDSA87.PolyKVec.invnttv (MLDSA87.PolyKVec.ntt_smul (ntt (gc_87 k u r n)) (MLDSA87.PolyKVec.nttv (gS2_87 k)))).
op [opaque] gt_87 k u r (n : int) : MLDSA87.PolyKVec.polykvec =
  MLDSA87.PolyKVec.invnttv (MLDSA87.PolyKVec.ntt_smul (ntt (gc_87 k u r n)) (MLDSA87.PolyKVec.nttv (gT0_87 k))).
op [opaque] gh_87 k u r (n : int) : MLDSA87.PolyKVec.polykvec =
  MLDSA87.PolyKVec.MakeHint (MLDSA87.PolyKVec.(-) MLDSA87.PolyKVec.zerov (gt_87 k u r n))
    (MLDSA87.PolyKVec.(+) (gr_87 k u r n) (gt_87 k u r n)).

op [opaque] g1_87 k u r n : bool = MLDSA87.PolyLVec.infnorm_lt (gz_87 k u r n) (Params87.gamma1 - Params87.Beta).
op [opaque] g2_87 k u r n : bool =
  MLDSA87.PolyKVec.infnorm_lt (MLDSA87.PolyKVec.polykvec_LowBits (gr_87 k u r n)) (Params87.gamma2 - Params87.Beta).
op [opaque] g3_87 k u r n : bool = MLDSA87.PolyKVec.infnorm_lt (gt_87 k u r n) Params87.gamma2.
op [opaque] g4_87 k u r n : bool = MLDSA87.PolyKVec.hammw (gh_87 k u r n) Params87.w_hint.

op gacc_87 k u r n : bool = g1_87 k u r n /\ g2_87 k u r n /\ g3_87 k u r n /\ g4_87 k u r n.
op gfst_87 k u r (n : int) : bool = 0 <= n /\ (forall j, 0 <= j < n => !gacc_87 k u r j) /\ gacc_87 k u r n.
op [opaque] gsig_87 k u r (n : int) : MLDSA87.BytesSig.t = sgE_87 (gct_87 k u r n) (gz_87 k u r n) (gh_87 k u r n).
op gres_87 k u r (N : int) : MLDSA87.BytesSig.t option =
  let n = find (gacc_87 k u r) (iota_ 0 N) in if n < N then Some (gsig_87 k u r n) else None.

lemma gres_some_87 k u r N n : gfst_87 k u r n => n < N => gres_87 k u r N = Some (gsig_87 k u r n).
proof.
move=> [h1 [h2 h3]] h4; rewrite /gres_87 /=.
have hh : has (gacc_87 k u r) (iota_ 0 N) by apply hasP; exists n; rewrite mem_iota /#.
have hf := nth_find witness _ _ hh; have := hh; rewrite has_find size_iota => hlt.
have h0 := find_ge0 (gacc_87 k u r) (iota_ 0 N); move: hf; rewrite nth_iota 1:/# /= => hf.
have hb : forall j, 0 <= j < find (gacc_87 k u r) (iota_ 0 N) => !gacc_87 k u r j.
+ by move=> j hj; have := before_find witness (gacc_87 k u r) (iota_ 0 N) j hj; rewrite nth_iota 1:/#.
have e : find (gacc_87 k u r) (iota_ 0 N) = n by smt().
by rewrite e h4.
qed.

lemma gres_none_87 k u r N : 0 <= N => (forall j, 0 <= j < N => !gacc_87 k u r j) => gres_87 k u r N = None.
proof.
move=> hN h; rewrite /gres_87 /=; have hh : !has (gacc_87 k u r) (iota_ 0 N).
+ by apply/negP => /hasP [j [/mem_iota hj hh]]; have := h j _; smt().
by move: hh; rewrite has_find size_iota /#.
qed.

lemma gres_ex_87 k u r N s : 0 <= N => gres_87 k u r N = Some s => exists n, n < N /\ gfst_87 k u r n /\ s = gsig_87 k u r n.
proof.
move=> hN h; case: (exists j, 0 <= j < N /\ gacc_87 k u r j) => [[j [hj ha]] | hn]; last first.
+ by move: h; rewrite gres_none_87 //; smt().
have hh : has (gacc_87 k u r) (iota_ 0 N) by apply hasP; exists j; rewrite mem_iota /#.
have hf := nth_find witness _ _ hh; have := hh; rewrite has_find size_iota => hlt.
have h0 := find_ge0 (gacc_87 k u r) (iota_ 0 N); move: hf; rewrite nth_iota 1:/# /= => hf.
exists (find (gacc_87 k u r) (iota_ 0 N)).
have hl : find (gacc_87 k u r) (iota_ 0 N) < N by smt().
split => //; split; last by move: h; rewrite /gres_87 /= hl.
split => //; split => // i hi.
by have := before_find witness (gacc_87 k u r) (iota_ 0 N) i hi; rewrite nth_iota 1:/#.
qed.

equiv sign_derand_sk_87 (sk : MLDSA87.BytesSK.t) (msg : W8.t list) (rn : MLDSA87.Bytes32.t) :
  MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, MLDSA87.MLDSA_XOF_SIB, MLDSA87.SIB_RO).sign_derand ~ Skip.f :
    arg{1} = (sk, msg, rn)
    ==> res{1}.`1 = gres_87 sk (MLDSA87.H_mu (skD_87 sk).`3 msg) rn Params87.kappa_max.
proof.
proc; have [hk0 hk1] := Params87.kappa_max_bnd; pose u := MLDSA87.H_mu (skD_87 sk).`3 msg.
seq 17 0 : (_A{1} = gA_87 sk /\ s1h{1} = MLDSA87.PolyLVec.nttv (gS1_87 sk) /\ s2h{1} = MLDSA87.PolyKVec.nttv (gS2_87 sk) /\
  t0h{1} = MLDSA87.PolyKVec.nttv (gT0_87 sk) /\ mu{1} = u /\ rhopp{1} = gR_87 sk u rn /\ kappa{1} = 0 /\ zh{1} = None).
+ wp; call{1} (MLDSA87.ExpandA_correct (skD_87 sk).`1).
  wp; call{1} (skDecode_87 sk); auto => &1 &2 [#] -> -> -> /=.
  by rewrite /gA_87 /gS1_87 /gS2_87 /gT0_87 /gR_87 /u.
seq 1 0 : ((zh{1} = None => forall j, 0 <= j < Params87.kappa_max => !gacc_87 sk u rn j) /\
    (zh{1} <> None => exists n, n < Params87.kappa_max /\ gfst_87 sk u rn n /\ ct{1} = gct_87 sk u rn n /\
       zh{1} = Some (gz_87 sk u rn n, gh_87 sk u rn n))); last first.
+ if{1}; last by auto => &1 &2 [#] h1 h2 h3 /=; rewrite gres_none_87 1:/#; smt().
  exists* ct{1}, zh{1}; elim* => c0 z0 n; wp; call{1} (sigEncode_87 c0 (oget z0).`1 (oget z0).`2).
  auto => &1 &2 [#] -> -> h1 h2 h3 /=; have [#] h4 h5 h6 h7 := h2 h3.
  by rewrite h3 /= (gres_some_87 _ _ _ _ n) // h7 /= h6 /gsig_87.
while{1} (_A{1} = gA_87 sk /\ s1h{1} = MLDSA87.PolyLVec.nttv (gS1_87 sk) /\ s2h{1} = MLDSA87.PolyKVec.nttv (gS2_87 sk) /\
  t0h{1} = MLDSA87.PolyKVec.nttv (gT0_87 sk) /\ mu{1} = u /\ rhopp{1} = gR_87 sk u rn /\
      0 <= kappa{1} <= Params87.kappa_max /\
  (zh{1} = None => forall j, 0 <= j < kappa{1} => !gacc_87 sk u rn j) /\
  (zh{1} <> None => exists n, n < Params87.kappa_max /\ gfst_87 sk u rn n /\ ct{1} = gct_87 sk u rn n /\
     zh{1} = Some (gz_87 sk u rn n, gh_87 sk u rn n))) (Params87.kappa_max - kappa{1}); last first.
+ by auto => &1 &2 [#] -> -> -> -> -> -> -> -> /=; split; smt().
move=> _ v; exists* kappa; elim* => n n0; inline 4.
wp; call (MLDSA87.SampleInBall_correct (gct_87 sk u rn n)).
wp; call (MLDSA87.ExpandMask_correct (gR_87 sk u rn) (n * 7)).
auto => &hr [#] <- -> -> -> -> -> -> h1 h2 h3 h4 h5 h6 h7 /=.
split => // _ y ->; have ey : MLDSA87.expandMask (gR_87 sk u rn) (n * 7) = gy_87 sk u rn n by rewrite /gy_87.
have ew : MLDSA87.PolyKVec.invnttv (MLDSA87.ntt_mulmxv (gA_87 sk) (MLDSA87.PolyLVec.nttv (gy_87 sk u rn n)))
  = gw_87 sk u rn n by rewrite /gw_87.
have ect : MLDSA87.H_ct u (MLDSA87.w1Encode (MLDSA87.PolyKVec.polykvec_HighBits (gw_87 sk u rn n)))
  = gct_87 sk u rn n by rewrite /gct_87.
rewrite ey ew ect /= => _ ->.
have -> : (MLDSA87.sampleInBall (gct_87 sk u rn n)).`1 = gc_87 sk u rn n by rewrite /gc_87.
have -> : MLDSA87.PolyLVec.(+) (gy_87 sk u rn n)
    (MLDSA87.PolyLVec.invnttv (MLDSA87.PolyLVec.ntt_smul (ntt (gc_87 sk u rn n)) (MLDSA87.PolyLVec.nttv (gS1_87 sk))))
  = gz_87 sk u rn n by rewrite /gz_87.
have -> : MLDSA87.PolyKVec.(-) (gw_87 sk u rn n)
    (MLDSA87.PolyKVec.invnttv (MLDSA87.PolyKVec.ntt_smul (ntt (gc_87 sk u rn n)) (MLDSA87.PolyKVec.nttv (gS2_87 sk))))
  = gr_87 sk u rn n by rewrite /gr_87.
have -> : MLDSA87.PolyKVec.invnttv (MLDSA87.PolyKVec.ntt_smul (ntt (gc_87 sk u rn n)) (MLDSA87.PolyKVec.nttv (gT0_87 sk)))
  = gt_87 sk u rn n by rewrite /gt_87.
have -> : MLDSA87.PolyKVec.MakeHint (MLDSA87.PolyKVec.(-) MLDSA87.PolyKVec.zerov (gt_87 sk u rn n))
    (MLDSA87.PolyKVec.(+) (gr_87 sk u rn n) (gt_87 sk u rn n)) = gh_87 sk u rn n by rewrite /gh_87.
have e1 : MLDSA87.zfail_idx (gz_87 sk u rn n) = None <=> g1_87 sk u rn n by rewrite MLDSA87.zfail_idx_None /g1_87.
have e2 : MLDSA87.r0fail_idx (MLDSA87.PolyKVec.polykvec_LowBits (gr_87 sk u rn n)) = None <=> g2_87 sk u rn n
  by rewrite MLDSA87.r0fail_idx_None /g2_87.
have e3 : MLDSA87.PolyKVec.infnorm_lt (gt_87 sk u rn n) MLDSA87.gamma2 = g3_87 sk u rn n by rewrite /g3_87.
have e4 : MLDSA87.hintfail_idx (gh_87 sk u rn n) = None <=> g4_87 sk u rn n by rewrite MLDSA87.hintfail_idx_None /g4_87.
have hz : zh{hr} = None by smt().
have hb := h3 hz; have hs : 0 <= n + 1 <= Params87.kappa_max /\ Params87.kappa_max - (n + 1) < v by smt().
rewrite hz /= e1 e2 e3 e4; case: (gacc_87 sk u rn n) => ha.
+ have hf : gfst_87 sk u rn n by smt().
  move: ha; rewrite /gacc_87 => -[-> [-> [-> ->]]] /=.
  by split; [split; [smt() | exists n; smt()] | smt()].
have hq : forall j, 0 <= j < n + 1 => !gacc_87 sk u rn j by smt().
have hn : !(g3_87 sk u rn n /\ g4_87 sk u rn n) \/ !g1_87 sk u rn n \/ !g2_87 sk u rn n by move: ha; rewrite /gacc_87 /#.
have hA : (0 <= n + 1 <= Params87.kappa_max /\ forall j, 0 <= j < n + 1 => !gacc_87 sk u rn j) /\
  Params87.kappa_max - (n + 1) < v by split; [split; [smt() | apply hq] | smt()].
case: (g1_87 sk u rn n) => c1 /=; last by apply hA.
case: (g2_87 sk u rn n) => c2 /=; last by apply hA.
by rewrite (_ : (g3_87 sk u rn n /\ g4_87 sk u rn n) = false) 1:/#; apply hA.
qed.

lemma sign_derand_87 (sk : MLDSA87.BytesSK.t) (msg : W8.t list) (rn : MLDSA87.Bytes32.t) :
  phoare [ MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, MLDSA87.MLDSA_XOF_SIB, MLDSA87.SIB_RO).sign_derand :
    arg = (sk, msg, rn)
    ==> res.`1 = gres_87 sk (MLDSA87.H_mu (skD_87 sk).`3 msg) rn Params87.kappa_max ] = 1%r.
proof.
bypr => &m /= h; have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
by byequiv (sign_derand_sk_87 sk msg rn) => //; move: h => /#.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

abbrev kv_65 (v : MLDSA65.PolyKVec.polykvec) (i : int) : poly = MLDSA65.KArray."_.[_]" v i.
abbrev lv_65 (v : MLDSA65.PolyLVec.polylvec) (i : int) : poly = MLDSA65.LArray."_.[_]" v i.

phoare hintBitPack_65 (H : MLDSA65.PolyKVec.polykvec) :
  [ MLDSA65.HintPackUnpack.hintBitPack : arg = H ==> res = hbp 6 55 (fun i j => (kv_65 H i).[j] = Zq.one) ] = 1%r.
proof.
proc; pose B := fun i j => (kv_65 H i).[j] = Zq.one.
while (h = H /\ 0 <= i <= 6 /\ (y, index) = foldl (hbo 55 B) (mkseq (fun _ => W8.zero) (6 + 55), 0) (iota_ 0 i)) (6 - i).
+ move=> z; wp.
  while (h = H /\ 0 <= i < 6 /\ 0 <= j <= 256 /\ 6 - i = z /\
    (y, index) = foldl (hbi B i) (foldl (hbo 55 B) (mkseq (fun _ =>
        W8.zero) (6 + 55), 0) (iota_ 0 i)) (iota_ 0 j)) (256 - j).
  + move=> z2; auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 /=; rewrite foldl_S 1:/# -h6 /hbi /= /B /=.
    by case: ((kv_65 H i{hr}).[j{hr}] = Zq.one) => hh /=; smt().
  auto => &hr [#] -> h1 h2 h3 h4 h5; rewrite (iota0 0 0) //=; split; first by smt().
  move=> idx j y; split; first by smt().
  move=> h6 [#] h7 h8 h9 h10 h11 h12; have hj : j = 256 by smt().
  rewrite foldl_S 1:/# -h3; move: h12; rewrite hj -h3 => h12; rewrite /hbo /= -h12 /=; smt().
auto => &hr -> /=; rewrite (iota0 0 0) //=; split => // i idx y; split; first by smt().
move=> h1 [#] h2 h3; have -> : i = 6 by smt().
by move=> h4; rewrite /hbp /= -/B -h4.
qed.

op sgE_65 (ct : MLDSA65.BytesCT.t) (z : MLDSA65.PolyLVec.polylvec) (h : MLDSA65.PolyKVec.polykvec) : MLDSA65.BytesSig.t =
  MLDSA65.BytesSig.of_list (MLDSA65.BytesCT.to_list ct ++
    flatten (mkseq (fun i => MLDSA65.BitPack (lv_65 z i) (Params65.gamma1 - 1) Params65.gamma1) 5) ++
    hbp 6 55 (fun i j => (kv_65 h i).[j] = Zq.one)).

phoare sigEncode_65 (_c : MLDSA65.BytesCT.t) (_z : MLDSA65.PolyLVec.polylvec) (_h : MLDSA65.PolyKVec.polykvec) :
  [ MLDSA65.SigEncDec.sigEncode : arg = (_c, _z, _h) ==> res = sgE_65 _c _z _h ] = 1%r.
proof.
proc; wp; call (hintBitPack_65 _h).
while (z = _z /\ h = _h /\ 0 <= i <= 5 /\ sigbytes = MLDSA65.BytesCT.to_list _c ++
  flatten (mkseq (fun i => MLDSA65.BitPack (lv_65 _z i) (Params65.gamma1 - 1) Params65.gamma1) i)) (5 - i).
+ move=> z0; auto => &hr [#] -> -> h1 h2 -> h3 h4 /=.
  by rewrite mkseqS 1:/# -cats1 flatten_cat flatten_seq1 /= catA; smt().
auto => &hr [#] -> -> ->; rewrite mkseq0 flatten_nil cats0 /=.
move=> i sb; split; first by smt().
by move=> h1 [#] h2 h3; have -> : i = 5 by smt(); move=> -> _ ->; rewrite /sgE_65.
qed.

op [opaque] gA_65 (k : MLDSA65.BytesSK.t) : MLDSA65.PolyMat.polymat = MLDSA65.expandA (skD_65 k).`1.
op [opaque] gS1_65 (k : MLDSA65.BytesSK.t) : MLDSA65.PolyLVec.polylvec = (skD_65 k).`4.
op [opaque] gS2_65 (k : MLDSA65.BytesSK.t) : MLDSA65.PolyKVec.polykvec = (skD_65 k).`5.
op [opaque] gT0_65 (k : MLDSA65.BytesSK.t) : MLDSA65.PolyKVec.polykvec = (skD_65 k).`6.
op [opaque] gR_65 (k : MLDSA65.BytesSK.t) (u : MLDSA65.Bytes64.t) (r : MLDSA65.Bytes32.t) : MLDSA65.Bytes64.t =
  MLDSA65.H_rhopp (skD_65 k).`2 r u.

op [opaque] gy_65 k u r (n : int) : MLDSA65.PolyLVec.polylvec = MLDSA65.expandMask (gR_65 k u r) (n * 5).
op [opaque] gw_65 k u r (n : int) : MLDSA65.PolyKVec.polykvec =
  MLDSA65.PolyKVec.invnttv (MLDSA65.ntt_mulmxv (gA_65 k) (MLDSA65.PolyLVec.nttv (gy_65 k u r n))).
op [opaque] gct_65 k u r (n : int) : MLDSA65.BytesCT.t =
  MLDSA65.H_ct u (MLDSA65.w1Encode (MLDSA65.PolyKVec.polykvec_HighBits (gw_65 k u r n))).
op [opaque] gc_65 k u r (n : int) : poly = (MLDSA65.sampleInBall (gct_65 k u r n)).`1.
op [opaque] gz_65 k u r (n : int) : MLDSA65.PolyLVec.polylvec =
  MLDSA65.PolyLVec.(+) (gy_65 k u r n)
    (MLDSA65.PolyLVec.invnttv (MLDSA65.PolyLVec.ntt_smul (ntt (gc_65 k u r n)) (MLDSA65.PolyLVec.nttv (gS1_65 k)))).
op [opaque] gr_65 k u r (n : int) : MLDSA65.PolyKVec.polykvec =
  MLDSA65.PolyKVec.(-) (gw_65 k u r n)
    (MLDSA65.PolyKVec.invnttv (MLDSA65.PolyKVec.ntt_smul (ntt (gc_65 k u r n)) (MLDSA65.PolyKVec.nttv (gS2_65 k)))).
op [opaque] gt_65 k u r (n : int) : MLDSA65.PolyKVec.polykvec =
  MLDSA65.PolyKVec.invnttv (MLDSA65.PolyKVec.ntt_smul (ntt (gc_65 k u r n)) (MLDSA65.PolyKVec.nttv (gT0_65 k))).
op [opaque] gh_65 k u r (n : int) : MLDSA65.PolyKVec.polykvec =
  MLDSA65.PolyKVec.MakeHint (MLDSA65.PolyKVec.(-) MLDSA65.PolyKVec.zerov (gt_65 k u r n))
    (MLDSA65.PolyKVec.(+) (gr_65 k u r n) (gt_65 k u r n)).

op [opaque] g1_65 k u r n : bool = MLDSA65.PolyLVec.infnorm_lt (gz_65 k u r n) (Params65.gamma1 - Params65.Beta).
op [opaque] g2_65 k u r n : bool =
  MLDSA65.PolyKVec.infnorm_lt (MLDSA65.PolyKVec.polykvec_LowBits (gr_65 k u r n)) (Params65.gamma2 - Params65.Beta).
op [opaque] g3_65 k u r n : bool = MLDSA65.PolyKVec.infnorm_lt (gt_65 k u r n) Params65.gamma2.
op [opaque] g4_65 k u r n : bool = MLDSA65.PolyKVec.hammw (gh_65 k u r n) Params65.w_hint.

op gacc_65 k u r n : bool = g1_65 k u r n /\ g2_65 k u r n /\ g3_65 k u r n /\ g4_65 k u r n.
op gfst_65 k u r (n : int) : bool = 0 <= n /\ (forall j, 0 <= j < n => !gacc_65 k u r j) /\ gacc_65 k u r n.
op [opaque] gsig_65 k u r (n : int) : MLDSA65.BytesSig.t = sgE_65 (gct_65 k u r n) (gz_65 k u r n) (gh_65 k u r n).
op gres_65 k u r (N : int) : MLDSA65.BytesSig.t option =
  let n = find (gacc_65 k u r) (iota_ 0 N) in if n < N then Some (gsig_65 k u r n) else None.

lemma gres_some_65 k u r N n : gfst_65 k u r n => n < N => gres_65 k u r N = Some (gsig_65 k u r n).
proof.
move=> [h1 [h2 h3]] h4; rewrite /gres_65 /=.
have hh : has (gacc_65 k u r) (iota_ 0 N) by apply hasP; exists n; rewrite mem_iota /#.
have hf := nth_find witness _ _ hh; have := hh; rewrite has_find size_iota => hlt.
have h0 := find_ge0 (gacc_65 k u r) (iota_ 0 N); move: hf; rewrite nth_iota 1:/# /= => hf.
have hb : forall j, 0 <= j < find (gacc_65 k u r) (iota_ 0 N) => !gacc_65 k u r j.
+ by move=> j hj; have := before_find witness (gacc_65 k u r) (iota_ 0 N) j hj; rewrite nth_iota 1:/#.
have e : find (gacc_65 k u r) (iota_ 0 N) = n by smt().
by rewrite e h4.
qed.

lemma gres_none_65 k u r N : 0 <= N => (forall j, 0 <= j < N => !gacc_65 k u r j) => gres_65 k u r N = None.
proof.
move=> hN h; rewrite /gres_65 /=; have hh : !has (gacc_65 k u r) (iota_ 0 N).
+ by apply/negP => /hasP [j [/mem_iota hj hh]]; have := h j _; smt().
by move: hh; rewrite has_find size_iota /#.
qed.

lemma gres_ex_65 k u r N s : 0 <= N => gres_65 k u r N = Some s => exists n, n < N /\ gfst_65 k u r n /\ s = gsig_65 k u r n.
proof.
move=> hN h; case: (exists j, 0 <= j < N /\ gacc_65 k u r j) => [[j [hj ha]] | hn]; last first.
+ by move: h; rewrite gres_none_65 //; smt().
have hh : has (gacc_65 k u r) (iota_ 0 N) by apply hasP; exists j; rewrite mem_iota /#.
have hf := nth_find witness _ _ hh; have := hh; rewrite has_find size_iota => hlt.
have h0 := find_ge0 (gacc_65 k u r) (iota_ 0 N); move: hf; rewrite nth_iota 1:/# /= => hf.
exists (find (gacc_65 k u r) (iota_ 0 N)).
have hl : find (gacc_65 k u r) (iota_ 0 N) < N by smt().
split => //; split; last by move: h; rewrite /gres_65 /= hl.
split => //; split => // i hi.
by have := before_find witness (gacc_65 k u r) (iota_ 0 N) i hi; rewrite nth_iota 1:/#.
qed.

equiv sign_derand_sk_65 (sk : MLDSA65.BytesSK.t) (msg : W8.t list) (rn : MLDSA65.Bytes32.t) :
  MLDSA65.MLDSA(MLDSA65.MLDSA_XOFA, MLDSA65.MLDSA_XOFS, MLDSA65.MLDSA_XOF_SIB, MLDSA65.SIB_RO).sign_derand ~ Skip.f :
    arg{1} = (sk, msg, rn)
    ==> res{1}.`1 = gres_65 sk (MLDSA65.H_mu (skD_65 sk).`3 msg) rn Params65.kappa_max.
proof.
proc; have [hk0 hk1] := Params65.kappa_max_bnd; pose u := MLDSA65.H_mu (skD_65 sk).`3 msg.
seq 17 0 : (_A{1} = gA_65 sk /\ s1h{1} = MLDSA65.PolyLVec.nttv (gS1_65 sk) /\ s2h{1} = MLDSA65.PolyKVec.nttv (gS2_65 sk) /\
  t0h{1} = MLDSA65.PolyKVec.nttv (gT0_65 sk) /\ mu{1} = u /\ rhopp{1} = gR_65 sk u rn /\ kappa{1} = 0 /\ zh{1} = None).
+ wp; call{1} (MLDSA65.ExpandA_correct (skD_65 sk).`1).
  wp; call{1} (skDecode_65 sk); auto => &1 &2 [#] -> -> -> /=.
  by rewrite /gA_65 /gS1_65 /gS2_65 /gT0_65 /gR_65 /u.
seq 1 0 : ((zh{1} = None => forall j, 0 <= j < Params65.kappa_max => !gacc_65 sk u rn j) /\
    (zh{1} <> None => exists n, n < Params65.kappa_max /\ gfst_65 sk u rn n /\ ct{1} = gct_65 sk u rn n /\
       zh{1} = Some (gz_65 sk u rn n, gh_65 sk u rn n))); last first.
+ if{1}; last by auto => &1 &2 [#] h1 h2 h3 /=; rewrite gres_none_65 1:/#; smt().
  exists* ct{1}, zh{1}; elim* => c0 z0 n; wp; call{1} (sigEncode_65 c0 (oget z0).`1 (oget z0).`2).
  auto => &1 &2 [#] -> -> h1 h2 h3 /=; have [#] h4 h5 h6 h7 := h2 h3.
  by rewrite h3 /= (gres_some_65 _ _ _ _ n) // h7 /= h6 /gsig_65.
while{1} (_A{1} = gA_65 sk /\ s1h{1} = MLDSA65.PolyLVec.nttv (gS1_65 sk) /\ s2h{1} = MLDSA65.PolyKVec.nttv (gS2_65 sk) /\
  t0h{1} = MLDSA65.PolyKVec.nttv (gT0_65 sk) /\ mu{1} = u /\ rhopp{1} = gR_65 sk u rn /\
      0 <= kappa{1} <= Params65.kappa_max /\
  (zh{1} = None => forall j, 0 <= j < kappa{1} => !gacc_65 sk u rn j) /\
  (zh{1} <> None => exists n, n < Params65.kappa_max /\ gfst_65 sk u rn n /\ ct{1} = gct_65 sk u rn n /\
     zh{1} = Some (gz_65 sk u rn n, gh_65 sk u rn n))) (Params65.kappa_max - kappa{1}); last first.
+ by auto => &1 &2 [#] -> -> -> -> -> -> -> -> /=; split; smt().
move=> _ v; exists* kappa; elim* => n n0; inline 4.
wp; call (MLDSA65.SampleInBall_correct (gct_65 sk u rn n)).
wp; call (MLDSA65.ExpandMask_correct (gR_65 sk u rn) (n * 5)).
auto => &hr [#] <- -> -> -> -> -> -> h1 h2 h3 h4 h5 h6 h7 /=.
split => // _ y ->; have ey : MLDSA65.expandMask (gR_65 sk u rn) (n * 5) = gy_65 sk u rn n by rewrite /gy_65.
have ew : MLDSA65.PolyKVec.invnttv (MLDSA65.ntt_mulmxv (gA_65 sk) (MLDSA65.PolyLVec.nttv (gy_65 sk u rn n)))
  = gw_65 sk u rn n by rewrite /gw_65.
have ect : MLDSA65.H_ct u (MLDSA65.w1Encode (MLDSA65.PolyKVec.polykvec_HighBits (gw_65 sk u rn n)))
  = gct_65 sk u rn n by rewrite /gct_65.
rewrite ey ew ect /= => _ ->.
have -> : (MLDSA65.sampleInBall (gct_65 sk u rn n)).`1 = gc_65 sk u rn n by rewrite /gc_65.
have -> : MLDSA65.PolyLVec.(+) (gy_65 sk u rn n)
    (MLDSA65.PolyLVec.invnttv (MLDSA65.PolyLVec.ntt_smul (ntt (gc_65 sk u rn n)) (MLDSA65.PolyLVec.nttv (gS1_65 sk))))
  = gz_65 sk u rn n by rewrite /gz_65.
have -> : MLDSA65.PolyKVec.(-) (gw_65 sk u rn n)
    (MLDSA65.PolyKVec.invnttv (MLDSA65.PolyKVec.ntt_smul (ntt (gc_65 sk u rn n)) (MLDSA65.PolyKVec.nttv (gS2_65 sk))))
  = gr_65 sk u rn n by rewrite /gr_65.
have -> : MLDSA65.PolyKVec.invnttv (MLDSA65.PolyKVec.ntt_smul (ntt (gc_65 sk u rn n)) (MLDSA65.PolyKVec.nttv (gT0_65 sk)))
  = gt_65 sk u rn n by rewrite /gt_65.
have -> : MLDSA65.PolyKVec.MakeHint (MLDSA65.PolyKVec.(-) MLDSA65.PolyKVec.zerov (gt_65 sk u rn n))
    (MLDSA65.PolyKVec.(+) (gr_65 sk u rn n) (gt_65 sk u rn n)) = gh_65 sk u rn n by rewrite /gh_65.
have e1 : MLDSA65.zfail_idx (gz_65 sk u rn n) = None <=> g1_65 sk u rn n by rewrite MLDSA65.zfail_idx_None /g1_65.
have e2 : MLDSA65.r0fail_idx (MLDSA65.PolyKVec.polykvec_LowBits (gr_65 sk u rn n)) = None <=> g2_65 sk u rn n
  by rewrite MLDSA65.r0fail_idx_None /g2_65.
have e3 : MLDSA65.PolyKVec.infnorm_lt (gt_65 sk u rn n) MLDSA65.gamma2 = g3_65 sk u rn n by rewrite /g3_65.
have e4 : MLDSA65.hintfail_idx (gh_65 sk u rn n) = None <=> g4_65 sk u rn n by rewrite MLDSA65.hintfail_idx_None /g4_65.
have hz : zh{hr} = None by smt().
have hb := h3 hz; have hs : 0 <= n + 1 <= Params65.kappa_max /\ Params65.kappa_max - (n + 1) < v by smt().
rewrite hz /= e1 e2 e3 e4; case: (gacc_65 sk u rn n) => ha.
+ have hf : gfst_65 sk u rn n by smt().
  move: ha; rewrite /gacc_65 => -[-> [-> [-> ->]]] /=.
  by split; [split; [smt() | exists n; smt()] | smt()].
have hq : forall j, 0 <= j < n + 1 => !gacc_65 sk u rn j by smt().
have hn : !(g3_65 sk u rn n /\ g4_65 sk u rn n) \/ !g1_65 sk u rn n \/ !g2_65 sk u rn n by move: ha; rewrite /gacc_65 /#.
have hA : (0 <= n + 1 <= Params65.kappa_max /\ forall j, 0 <= j < n + 1 => !gacc_65 sk u rn j) /\
  Params65.kappa_max - (n + 1) < v by split; [split; [smt() | apply hq] | smt()].
case: (g1_65 sk u rn n) => c1 /=; last by apply hA.
case: (g2_65 sk u rn n) => c2 /=; last by apply hA.
by rewrite (_ : (g3_65 sk u rn n /\ g4_65 sk u rn n) = false) 1:/#; apply hA.
qed.

lemma sign_derand_65 (sk : MLDSA65.BytesSK.t) (msg : W8.t list) (rn : MLDSA65.Bytes32.t) :
  phoare [ MLDSA65.MLDSA(MLDSA65.MLDSA_XOFA, MLDSA65.MLDSA_XOFS, MLDSA65.MLDSA_XOF_SIB, MLDSA65.SIB_RO).sign_derand :
    arg = (sk, msg, rn)
    ==> res.`1 = gres_65 sk (MLDSA65.H_mu (skD_65 sk).`3 msg) rn Params65.kappa_max ] = 1%r.
proof.
bypr => &m /= h; have <- : Pr[Skip.f() @ &m : true] = 1%r by byphoare => //; proc; auto.
by byequiv (sign_derand_sk_65 sk msg rn) => //; move: h => /#.
qed.
