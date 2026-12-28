(*
UAGL ─ MldsaSignSpec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignSpec_UAGL_Proof.ec ◇
║  kapsam ─ 27441 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  90bdb286f919940b82101595924e5f5660efea3468f2b0bfcc7fc3eca2c7ab07976b9b355096e6a32101e8e015ae71a83ca432392ffa79d701ed761773887f0c
║
║  44575b7ec25070c9492161ac57a5de0a67b8f3e6996b26bfa881ac5b00703fdb226c5f6ab389270debab5fa0fb68deae60b003b06e4e07ba04a1621bb4632f09
║  d29b15b1e57a692780710e8322c953ac744f75a1b3ecb4145028cb3e5534d10739ffae3e5edba1928b429ee9b660cc917cb4ea1ef5c0d7820b31b18b7fa63215
║  1a4ed5d48977312cd71df530759671512c802d3a8f704a93b0cf0360fc800c020f26ec51f6df4c7fbe0d3341c6341a0cec53cc6871024e7d238c84ca95743e52
║  c99b9e3f846319b052f6fcdfafc8818bf57e65cd75bb79404dff88d7515871e79f8942d7c9f4446421f752ad3a3c92801d89da257776f824490b3cc5d872d082
║  639d2f088aa36b187a425f4a18f680b9b2c39244eacaf46185199dc3b23a3fe78a79daa944e680bc0c7f51a6607be7a02ac0cd1fb2063e167e2d9ad0f6f059b4
║  9a655cacb66d87ac493a106cc938b855e3dc121069f630c63c1823b060dc27d79dbe85815b899a7c183d50cc2104d4a35a13a174bee211a655588d3dc44be809
║  d334de33a2bcce0f3a490b1ab3fb6e20ae1a7b9f9b5812e53c367afa0c2ca3422a4be87d98b4eb18deb7c39b69625af7e8245204f57c2d977430f27b05cb6daf
║  99af4dac69d7b50c526b264355df32a73289e77c5f9a031fb24b68a6f9a8f2b6b483502b6ee2196298b661ec462abaedd32b6370c5b4887a095ef14307ba7f6c
║  342620ed0c9ad601efabd124e533ab4b0c370f8e830c515e699f6b727b43971c1e474156fb950a51f3bc97dbba898b3b6fbe3c9d4567921a773591b01c46fa75
║  df1274a6d7a52fb76b90f155a3150eaf3bf54fc446bf6a20fe4fb5f51f702cd04eca2d5527543988ecc7c7569ffc835f6ef15741a061eac8690d18e427a842f8
║  e91c53522319582d5b919760e978f11c4e74ec9bfa1f8895d06369d808905341e4e5332993dede0d0083a6e482e47a5e23ce246ed605ecd02a3bfd3c90df9764
║  26aae7708b3d01ff05a0e7aa588ddb0352fd5ac0d039d15fb8582d8dc9b42810eb9097c666cc9be47eecfaf01124024b157fdc99ce9b49df04eca328520520ce
║  d525dbce33fefca92754dbc09f81c1da994739cb513e2af8b673fd889ad487a95e721907e2fd60a2bf89d2df948ca89caaf5dda86d1e9df21f4f2c554e4d4996
║  cd2a6d77fdfc490af337bdf7c2b82857b910df7ecb0d2b86a456c26786fb5195f689670f8c46beeb4459972d1358e1bc72d62c4d22eb6cefd145ffccdf085d96
║  7d7e0ee7f84ef8b315ef22ab0652cfee4fc1aba1aecd772841a6921e0039af19d3df3c644e0a5efdbc257b2163eabeac96961c474e97b283b968d550751151b7
║  eea6d64db96b5a19402f65d84bd27859892ff5c646cc19e837edf56f13285bb68eb877a0588020b60cff2f3771df2bcbfa76e27f8ee638190678a24e1e2de742
║  82d2a34ac922e95d9a48939d13391ee5ddc4c1c0938a9a82cb3558ec84a3d25590f6851d776ab985052a4e16130d50442fc149d869716ad373e4951b4481f31d
║  d4cb1f1d7cbcdc54dca5c5aa76796122cb838bb78002521773d8a595179dbe0a9ba7d483c4ddcbb511519a346e320b997489502329e46df9c7e082bd9d26bf03
║  13e731961c8a70faef4dbcc82d8bde39dbd28c22f93d64fb25fbf8a94ed291d1050e7eea5f3f5cec49329192f43f14ea0538130dc15fdf2d69c281465576e307
║  45ac55e0e6b0693821c8f62705f2fd1081941c10d1c62d24bc2c6a35d0693f0043a5b259bad09c1baed20ab36d2dfdee2d8fc296d24cd62e911323757225caa3
║  fe295a5e93484e2f5d65421d51c421fdc3491ba9877c2a5baa4507f6a7d2118f98cdbcd34e684fdd702682a92ac781b8948876e8fc862255786faf247d69630a
║  f380a8798f439b48fed706f461dcba8d8e24a4b1f01516d306659b6686c5470a4f059d83e500c7067e53518244987eabb6c7612cae82122142cadca0f0427abc
║  a2cd6fd97e963aa75322fce1d98f477e3ce8f565beaf7b4977b8d44d69b2f2d258cd70ba4d0ca50cd36ac6421e84d5737cead789ec2e89b6102f9d8939ce18d6
║  863020af21e469cad108dd477bc9ad329e36c146c94dc300e8b540d44bbe4b21515b019f394ea40a5f09eac47e3abdf4e41729241f2f5d5f64c00e768332fc4a
║  b9afd2b9612b8fb1ff80fa173245ffc00f65fa24afb25445f2bca7e09ca8c6c84dc963cb096c48899bcbea2e581ceb71d4047cf35ac7c57bdc084c7e071ec4b5
║  feee9e4aee81c8a4097e19016858438b2c55f2526f94f0367636fe927631fa7d14bcd9f5d7e68a19f3452457b18b83124ad22f39c70d83f895275b15265ba06f
║  f8acd1d13f294cf2133b96000b29d3cbd44e302bc7ccb65fea59fde140aeb23e61b0039d5a5a0f3632da6a1183472dbb50ae7a3f87a474dba6f963d7de03ca4e
║  7fdd41aa1ecd881fce15f36ffe75d19d93a2dcdcc5c7efb62b833b0d5624663c2d268cba5d4f4f6f88542af78c53a3d795b5332fd2384bf939f3207b1e1f1d92
║  a77b64033462b0bd621423dc052e585e6f4464d47f3515cad671609cfd3c365d3ee2d7bd38a265e7620111f1f6aaf70141439bb18ca00b38dc6aaf7032fc92c5
║  b2d6e8eb6bb2d09f0633af6d3dde34a52ed7c060d2227796c342defb21af53978323ba77430b98b531588050dfaa57a2970a52a6bfac653b5eafdd38a513f5ed
║  14b9aeece2759a6bfe7f875dd78d5249ab7f79cea73286dfcb460284dfef9843ce492264f16a58d6a2f45629a98a50b1c3e1261551af33872e5b5c60ec6f1be7
║  509ad93e63304d416b1a74a0d0bc09c9288084d55c475318ce48410e304e790b712ea767fb1be48081818b694bf4970ca867a2f7125711cfa48158a2ecdb38d6
║  77d427f0fb1af9e97e7f9b9d2dcac4bc651f67a185c2ee044a4128e02596736e7d3dc1e1aff013a200bdbccf04a1796a4f917ba2c7f4586ea7df4acaa092edc2
║  458dc77c3d199c31ac96dc8586bf76328273c3c00c3bc9ceff3cce4b797e291571ce42605a13f63f8d44d19eade8f217147725f273a6c1ea038cc63968dd4b95
║  71728421285ba5b9135164b5c31415a70182e9f169c988f1c0db981df76242cff60fb0a231bdf6bd0f3b65d712c00c7a41206e9d53c236c50eaf389e6d62a872
║  f9e8318322a2e69ae1b182520b9eeae2ee008fc1b2a635168b67a325151199b9a246874b86d5d7eefe37d9d5a36057d8b31ed77c7fe396825e964dba49bead96
║  b16ec55db8d34c307309039a7c4a8ca3044d0af903f422ab7f3bbceedd7bf3cebfe8b0c8bf7bd459f5105bd20905845e9c4dd462960fda11960d8b7e2b8b4bc9
║  5d552912e342c4a93653cd0358b670a63604c554c0c39272fd04e9b06672c2a4de65cd6b7db7d85675533d4437a1e071987ce9d1023d56dcaa34692786583a03
║  d02cfc3ff922c4170a3569815f32611f6ebb02e204ec9ae27215a58a7670ff90f36c741b0b5e28bcd79fae3f6b5a556c7b3ac5039cf2ab8fe66efeb3d2895521
║  d7f87fa8bdce9ebf9f096071eff56a0b100d1628cd9257d0133ee8b7aaec64fbd8fb96852661224edcee378f4346206600c60876819685e239f8f7c24edec220
║  c3ff1d66a5c4fad2f6c2354c5b0a96bc312e620d05ddbde05315be0fb12ca6b1afadc8d00f82b4841286d15fd92a1fc100171dd3e1f18a0e142cfb7ae8c4ba41
║  d4fee8055bfcf9ea0ed0dc49a10f807788ef1cfdcd704df7b22a8f234e4215806d7237050f49ed4f2c8bbd72c06adf78725f8642d004f4a5be8cd2831770fd8c
║  02bfa0b9424b596ae1e1dca35462b485740f1adf6cd2ec39e8cf1247c7462befe91fa35040567961a26767122593675f1df49e825608c859ca1a37b2334d2aeb
║  d5af12765df82391dfa2e7c3502255d9b0f947338c86a5afa6d7b3e3003549bab5635c9dd003ce44ad551961002765d3fcde8f0f60ee03912a98a607f320e323
║  5c5db367ef591dc9b8fd3c12bec820d273acb27c9968329cb0266c42fe227a24943c5e885d5368d098e506e009b6f0bdb38f77d2b471311e0924795f8da03ea6
║  e7869a1a51eeaf386bf52aa8201410813779d1e81083c896c7c1d25bba86787c765d60cac73e9168c0476b17b674fa40960fed5ccfba0b7c94bd17865f4c296d
║  43eb72b773d34f1acb886cc0d3adee281e9417da72b07a39dab1005853bc9f27057b47dc3795ea0a46b09970f673f265931357206b8573bf5d659f2ab08887c5
║  8bbfa6871f067ab053aaa07d5bb2126afceb6072edb6f7747450a113f6f97109730371e6e7f8468bc51e9099b671a7e04acba468db6c69e222c40e146f59892f
║  fefb36d167b29f91952f6f86cebf5d62f1fbb278c4288cb272a8273151811896858adb6dd604392ed660595724696f4d1a7944b5d895c48800ab422c6a3b1d92
║  13ec87da9891db8fba6ae640b7b164b5caa379544ac16ac9629e57cfa58302fb194e28f0ab12c2c53fb095b4835d9c58543e9a3d5f8c9acd582b8e8e21cdc01d
║  6f92de8a6d1d4b22022d75f4bfabd96e08d885ee7ba42362b3e49e508123a5a53864183555f58ecc0dd9df5c341cd2dcbb772e577c086556ce8add2f847f8051
║  3a1559dff2f078405f2d37b13154a76bb94db4364705fdcf1cf6af70e91dd693aa4dc841964191824d9c00d94cc4d9b298c8d719965e7174d357d43a3a568957
║  2f0ff9e8a5c0b9b390a2d372f19739000429b66daff4057c5628809a3d55e94472de821a5945fa24dd118b68936b8a84709fad739f9439f505266542fec92916
║  9b08ea8e39c09a17f9693d9f6bac59bdb9b3737464e52be9b08f1081aa93027b9a5683ab2f489931ce3e7ea8069139267392ff788ab3e4e7dc403de4ea93ca16
║  f85e414e84e6553661af1f676f877c891932dc1895bac6d7bd90e2ce8597a59114422352530016738cc1cd9a94294fb9bf45a2519e4806d916a71580272619a5
║  303540bf24d0b7dab230ac91008cd6032d22d44a5ae5aadf09d91e817be32e4ad410b70f4c7f4676eafdf2526a9bc608e94c4046703e38f999ec69c6f9bfd914
║  1df1eeff77c701438a3a1b735f50639ac5991a96ad6ec0d8e8f9276e62882f364afc43d37df8c8c05ef30068e7a33728dfacff0435753f6a7f4d593dffdf9d6c
║  47e1a8060e7e35d71fcc8187ba25962e1ef3d6f98b69b0a83ff13f9b5fdc2014bc63c8ec1fd6c68a419b6b6a9e18fb3ee8098abc48b31404ffcc0d7ee52b531d
║  b0cdef872020eeab7fc5bf581282de796c81d7c8acb09049a447b11c79b7d4d7cbac4fcefb5b562d881952d8a8812d20b20c5dabf0ca819f11c587d75dc3526a
║  59b180be3c8c8ccbf79c69067aee124efa3a056d8053dfb509f25945c2779db040660d08f5f9274df801f422a416ddda8ba7564853c6bb1f5e056bc93c964703
║  4ee496ae089512f5059fe118b1da80cd2817933aef55d2a43b478adb93f77fcfddfcdab18d369c8fb3b938590c3061eead0e0db01c2a4469063e26ceb25e1b16
║  df2d0943c2a51e98f580e6b912b97e1d22164d74e6917afcc91155d70fbe35202869135471cbe3dccb866149dd89f6de135535c8e8d14472f1eb026ad3be1a11
║  5fec339e87840036a6e32adb4ffa4263e8cfc3d985484ee896eba948cdc5f49f2146f5125835157c01496e88f4a61c5142d920aefc7955508e8038cd990eb04c
║  659e3a984752771b1d8828564d3914e3cf7280994ece9855f5d66fd5d685db0f96d49a85edc065346ad8f7449edf9d810a0931069537c6b507e262ac1ecb745d
║  306dee0bf69c24d1fbe225210227e4cea96de14368ee69ccc59ecae7f713067ee261686538daf128826eccd72c4072414549cd1d58481a3807a85a13dfe86c17
║  4a3c8722e3ddcd61762497d4242e1896f27eea7bf040780c571f1d458a960daa283e1029b228350dab490af682bfceaa60db6963280c5dc4500080ccebfbf509
║  c6171d9fdc555e71dfb330700181faae22b9e1f0790e9a5771a5cecad1c05df84b3802688fe9c92c421d1c79aaf1a7c11fa14406f94be07991fd6b88b72bdb51
║  676e6f275ff1368741c168388e3c14586907a9bb7d05ef79b069c76cf1c616f3ff7676f71a9bf9e68a99e51ffc056b3349dcb86408ba5a1e35718fc2eade006a
║  73193994efe2467227dc59fb25f822060dab2e8ee8303dee098752f9fe1df9d4885124f9f00efc3576d527c13919eb34aff82a4cdb221050f9541fcf0d9feca3
║  73288b57980a4180cfb4c3081d7659fa128d43cd62d7148ac191fde55183b5e9d828edaa08f07f7cb9e73096f8ce761616ef889a21c7ceeec61c90bb154d6d73
║  b8015e40a1b52cc950a8a57ddbda11e1dcb3c9fbfe36b3f62ad5d7c50c316018806513126e285015e6398ab38505c671af2c60603ec849ef7a1bc19d1858afe9
║  468491a7c4d131354c4f5e9cb2c2c7f60d4c4d92d9ec0408103a44476fadc4e50e4f7a9195c6d71bb3bae9394172898fbce2e5244c8ea0acadb4000000000000
║  000000000000000000000006101620272b333a
╚═══ 1 ═══╝
*)
