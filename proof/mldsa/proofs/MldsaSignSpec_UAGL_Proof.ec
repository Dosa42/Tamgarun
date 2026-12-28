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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ca60d61ef430176bddd48130932223b75e71fde43f5d4fcdbe67178a378f9866e5c2b9067e97dfea2a802606b9b8b596f3b6c14b13499177f8068c197a3ec70b
║
║  7a50413d04e217e7d9bca241c762694182dba03abd5fc36c01d0d9cc6d3ba52d58902542c11100c12427a432a4fe261185b8923477829d2eccab8bd71ea7b538
║  c2df51908eac6cda520342f39668d586944c58a16967f1ee3cee4c32634c39dd2b1d936358df15ced93227acf9710bade71db7ca0aa54d739516dc25a07dd4a8
║  b8cc751b6d68a818eedb56e76bf8592e759041728825d351380e1a55bf21dc3a9eda0de251a69bc8bb72904ca93eb475636b2c17b152706df4f3eefe9eb1ddef
║  19f514a0e89a488f6df4c873330eb156f4ac19f849f6dd5f34d05b9fa488c977f3e306996a47453fb903975733ba1d7443d3b4a39c21ab798d32a7c302310d1a
║  459d240d0d69341252f69169e01408926f40862dcf9032ae7aa2121632cf684505e14a27a83f3114aeed92b6f4250b6364a380c6873f3e555cff5e58a8c556a0
║  9937b78821c76e1e780a9442e1a014da8497bd8bd9504861d3ce916f187d4f8a35163866116ee713714262fb0733c4ea1c71f7448c8cc60c0be1056f7fc3cf02
║  f91b5baa8477ed1205d8cd89b8a0c626ec9f15539e47b7b65b2efca6daaa5b440ecf6fdadeac4c677f61e0d33e90134e34fe77c7af778ba4a8814a3a10964eb7
║  3a80bf52a9a187fb24c4b801ec51a53ca06e3481970417af4b86b07d849781ce2ec0b8c9c55b1f60b46379d99b089a543b9d90776f3355e77a57a9c036e680be
║  53cdec8a980c55afbea92370238140a5040ebaf5e173651e06366c5df1b075de4f16050688a7b08e0293082a8bc3a721e014c07152729a50dee532e6bd96d1b4
║  13caec595db26c2719fc46a54dd56e2c18bb745ebae962d3ef2863704b959a6e798787b2e1a9cecc9868c5d031ec3069790a17663203625a618013de81227710
║  acf6593edbdf5112b25f5a0cf92b9b373c5432a605ac6eec3d349e98b412c79d93850603f7f0df4fef4736f8d79c72eba0359a553aaaf311e13efca8e597d10a
║  46dd5df1baa9e1d4339133f02be464e8d4844b5165c13a8dcdabd98d6b5fc6432ab314e5908bad9ebe060e11157ca8531e6a3ed2b149d2c51ebabb79200af62b
║  d53a463d5744d0abbd379a55dd6a08e1948f2ba0baa8183a472ffb53642fa95aabeb7715ebb53026c79bccff7a123ad888a24e9330e296ba33a50f4a3f40e334
║  cc06e96519dee17a50d733a2d4c339da5ce92bcdfcbfc3ca2a32488a5aa4bdc8c37929afc999dbf43bb27655dc083eea33eab54e69757b48b6861e741a13c93b
║  b46b2eb0bf740c9f96c174ac9ad11a65882a715440aa2a41cb42c9ac13f204e8c16d95ef3ad9d23269bc434c00b74e3f4426c3aea6a7002f6d57f7f9b7e13cfd
║  0702981b36f6710c6ec1a0d4ea7f24075865c356764d7348186a5fa429ed52b4d910f82ad73a59ebe8eff141ad6f9fea026d22dead069207de65bfc9d18ede86
║  ec4fdd024a0d287af6a9a3f9709b8e05f01502e0d7fc1da2ffbe8e6050ae2f574fd2021ec296d50ca93dc7abda3b8e01b56b405b70edb8b369e42d816a3534c9
║  40abbe06dcd4ba9aa2b07e00b1d6346492e153096485ac1133bb206d4686f18f88df2fba1fc5d23462020d80594e5f3ee09b5887c7af717746dbfd801d18b948
║  113bb8a6e0688aed12e02d7f9b8cdaaf0c76c9f337ac0f7962c63b0b4806a4b5f630734d3d283485ffab2c6cf1fa89c41ca4947c86fb2c6d27b458686220daa5
║  049ab0153a1f910b4b2620150c5ca792eb1c3acaabcae8cec571365480bbb348030d08f6c5a720874230dc210c9fe33111a61605af5f4e2b130abee6f6b151c9
║  08e7228bce6e413caf15ae201827107cd27bea2ab2983da282595ea2fc3f54421a2c62d74984935f132605bd3f5520a5f6430d60184ac971f9b729c0c6c18cd9
║  447dc439eee81868e44438410b5b1158955e2aaf8a1c846af3902238c00daed58923d3d35cb3fd6e50a58233ceb4a05aa8fd83e704aa180ee2510bd0f8133749
║  29da5d8b5e046800d3ccdc832a7afc2bcac8420fa985281477021c674d8af920cfb5557b3904cedbb2f36690f6a516d998df7bbec2f5eda521e94b834d504686
║  2f49dfee561c004bc1d041d0f8529db997f94dbd891882a1d2b47791f4db5cd0edfe75126ed52e0b6afa219548de1c00256b11d54dff8bae5b1a175c60299143
║  160df18c74faaefda5cc7f0c6576c27fec4a6c6f62c144e243e18dfa440c8a7ceaf7713bc2d8e4ced293283b887911277ecae45ded4aef4d80a092b9d34e9154
║  54d5b697395d149a656f6c61c386893abb7a1208a94f3d6b7575c69968190be7118c3fea60d8df5aa88f9e870c6e1af9233d99287f35ce64d1454d08be477167
║  0e502107ebd5b6d6f0c41eaeff32c8b810fa5aef7bd05a2227de9273d39590fc99b4f2bbeba1aae6455d043a833b2ee099dbaacc4eca0c707d85096b3738f1eb
║  e691789a0507e154ecf0508a7c7ee3f96350d0ac9be8db21afdfb86aac417116c79582e499fec65662c0190aaab898231a1e37076002c11fda454439748bd005
║  3b00aeae5395cb0e32b49a67598d81f2097e0205a5dc87685066e515316daa87af5ee441b124a5061d302013e62db1ef43093e58c7512a84a794f136025f3d53
║  1e38e041b3d071ef5560102f2987fb9fc92cf7f976df6982e517170cedc0fbf2afa3b2a54476974f8f585a63001370b808251db68d2e9548cfdd9fe429e3109d
║  139c49443173376ddb161a94c6f76e0b6c8da8fbed5b24974c05d9753a0e57adac4812fd561b33345af0b4a372e5229e98ef0e5e692c1f836ea43857797e49cb
║  ef5d3cf16aa62b507216bf9e9412bbbf89a4035fbf15fb141bd34d8f68fdd6c6b5d2d372553cc84b14bc6ce912fe45ab37d764eaf5912524516c2e8aef7ce50d
║  6c14bbc8b45925b9fd26bd1869171f40c95b7aca6bbe580a4c18e0ee2296f53e49d5b82b434829a7d965db8267083ae8c5b192165a22f7c6eb142773a487e3d2
║  bb1f1763f6652dcc8022ff25d98e68adc65b38909477ef3796d975eea51d8cba24a90e7c369696a0ca1164f525b767fd868e4fccbe8401f8ca96d0848afb9dd5
║  d67f887f0baed47f1c91a2cda684ae215ccb75ef1e58e2517014c3c29095185d39c4081578548db36c5cb82bd1c4effab72690129aa0085ec600c4afb7e23580
║  d97e452d518a0a1061ae4d63bd9e790d16793ac3363c68e1ffc2e11fcea66e6e910d32ba34d4f0d6f2596ca1a4233eb6097c3c73d1267747573b97b05769de57
║  2374fdbd72bf647b5bbba263f6d612d8575f97b3fc51ae22005dbd6747762f206ef3f095e0c4d444ff14a1f884402eba0b548bbcd9d714948f308ac7032406b7
║  491f9dc2d2301cbb6cd876fa69598bb5ffea8861ec3298c4e4ef9d4c8fa1377da1027499538b11c04e8d80dc098cb6704800f7d1c7d8f05b32840b7e458db35b
║  670286cdceaaeba09acd93fd0436ecb7bc242559f3812fe477094155c5b4df846f4a917a7767dba743cc9dce509eaa498e955373c70abe5ff6f3af597c92abce
║  fedb768a9c49b5ed2391deadc5993a258dd9d0aa51ba1210f00b88a9d385e5da6fa41883088be9093c6ffa340fcf1d92efe58a9b2f72e7bab5568df81d5fc4ff
║  be19adbbb887084965a5c53f0386a81046063ee376d12af407eba3af67e349f25d8a8d49049dc692d4b7be1684006b8f753d37543e29b7a114b6439772b240c5
║  f84c42156f13bcb1e32b254ede86ffbe89d5d2bfd1f4c5546d34ae31ea70937f41cef314b54d8c191df1a2ad34c1794f8466d5b9015a93eaa8ac7047e15b4170
║  d650f474fcbfff135da8512293b1bd16fe5e77c8bd4d245dbd7200165f8afdbc0825846852583ba4c910a57137a8c8a59fc5f06ec7438621406b4efdbbcdea96
║  d9fa3af193099c0d1027f0997fd4d0f39d9fb10e6fad1378930beb6345a0f264ae43ad7ce41cce3dd5731e18ef5751c8dd620bdbb0ba1201812de71828888fd2
║  bfb03c0f10b90e58c677eb2b4f4584ac907f4ccdce309ba0fce9018db0312d36a221c64185e3988ac447c02b46e9caaa200e3749802cb656291e355cf81d46a7
║  0f914332a9d874309b87aa38c9362f054cc01960d31ffb7186f8d22630bf143c8204e8a5f1e53284c1319b8567bd53cb9384a40f4cec2701d5b79f21ab9d69ca
║  a405aa740723d34a6fb911ae74b0767c5542bac12c03591f41d7393405a70cca3b0ab4d150c9dd101fb9689e876faa4fdb29309d01226d954004bfbea16b9d2d
║  84e31c5abccbe6093c32942814f0149c6c5abeac7c2dc9cf3a6c448b05813806327e03fcf4c5c7c7828334f5865ea8504d38b10b5583856197fe8f8d32b79cb7
║  bfa8403d85824a88a9a315ff375fee8ca764905267eb2d796ed41d16287ca8a134993d9d183b88df3ba1b0d92358528aa9ea6fa3d5f4943d5f547e23f88e756e
║  a33446553afac1f2143771893530cbbe16c9b46d8e8b2a2ffe5e847d741aca9d90c4c7eaabd5933613ae1d683f1c29f972ea70f967032383ccf88faf0268aada
║  c66bb20f4ac641f4372c2ec01c969aae3925dd22a47c7697f80d914f303b8c71fdb59aaa2937ecf61617925195b42e0e2e99258674063c22d24b7d775533b1fc
║  1589e15cd509adf92639526b8e23ebea2873e4c87f638b4b5ca82466d058a9caa2bc918a5c0cae970518ce1ba48334a50208456010ffa6f8a52457d4bef5fdb3
║  6c5f3c23d5ac5ebc5b32df021246797c517f41ecbabd59b96d793d24c885e1c12f81bfc50b1a23eaed704f1d6db30b6da398a4f609f709f201b0745a8a3ba8c7
║  044e84ee4023a2f92122de15ef1c107b04c36c5ea6681e0163946ab9f75b84ec17aed7a4aec1f1e3da51a5e11d760fa1235c2c82f75a5fec9f375584b5372b58
║  2d35a56a47a435594ab55779499a56966a38128779c85bac3573fbf49d161de05a11d1e8d3f087050f8d5109335d54b53f8017676a9fd918a7f99a70c0b4540a
║  d8088f8508894d1fd859b1e9968200dbb6d82e36c66dfdabe022b93491ccba19d1463ca8fbdfea20ca259c89700bf0662108c36209c8dbe0dbbd03dfeb781d46
║  774604442c7a998ffcc622f717b7a3286fca732b670735dae7d32fdb5fc81881ebdc7b1e22c955c1ba13242a4747b1b407b0b9b952f23055f8a485c4c915d03d
║  701b4dede49158dd98edccd1ebc0613957c05b86baeb965a1cfa52b1813660519fbe65e04cb6b09213e6a6792a56154b62cb408119d2158e43ad022e9e4a54d1
║  fe4455862255eadf4cfcfc27da5c040f98b515370d74d09a04f96af36b30a43b07490d8d85fdfe7652568d529a0c9838158489cf2291649eb7064d1ed5a1d70c
║  0dcb0e0223a59a2f57b06139a1604e962183eb2255ba29723334c28d8f96a2be93d46c1e9e8110e5e69bf5163d8263addf0296e946a37ff1d41c6d79def15363
║  0aa0b3ee1d053b69b0f0953e2dd8315f346f5fb5c940c9cd38dd8a9cc638cfa289cb1c0a6344b55e0a494468176b1c04fce4692598df0fb8aefdb4d9ceb5fe17
║  9ead9d22b500a5ddf172700417ce7838b2bb07bab758a47d8737b7ddd2eff551dc55ab35d339eaef5658fe770d2231b9c6f8da828a7966a8512a276ffddc38b9
║  0b698b13aa2046201d7a80b622a8756330d52719f8acbaf7e0cae8deacdba868c2662dce596150a0a654cf02c809b0ef781c0d183e77d5b746763ce79947bbcd
║  8b12af1a4e0cf4e1069674b76ec85b4d88504f27136632080e665070de9a683185fbede70fd8bb8f5773d092eacf9ac77706f90b94867ade67b65b18b8315447
║  77b373aa2cac4d59411cfcd1ea3d55b9ca950b91a751f91e649d29f4d49de4e5f6096d6368ca8d685aa7b1db9a8b31c2deea92d0bab3208edf6c4771046dd999
║  b0e655cd69e32a4f7f5097df72d53972f50c942024204dde7d0b50375521764c4e3fd77506fc943f15b473e40c385a0be8a421e102699ead5d3e667cd27da115
║  b097dc6c77332d0157f9688eb065ed6c790ea939b2a5dfa2c12090d229bb855cac09ddf40eb3dfad98679fc8cda25992bafe1b85106bc50bf9f00ee67ea08e19
║  734ac9ccebabbf7275f1ccc6f6ceb877e0c7c2f0b2b044da3710b49e266a98c1cfbdbd8cc715c6e4bff76121c35f5d8a5e2d0ac5dbdee2565ddd459a4bdf7d4a
║  30973cf6aba78fbfaeb2132fe568f13e90b6c6183ef0e35ac667492331522d3a189c275b9dc411612caf32e23b2b25192cfb57cd7af22363294144555f8ee329
║  a0896f21ccc983e62a1d5d21f280090c9c688e81cb4ffd4e54006f9121bc6bb28d4bb8e79fcf8dde710ea328dcea5f455c0ce73d54e68123a2ed57bfd89b69b3
║  63d0a1581753a0ff22984b9b025375de1b77a994e385bc083e284e232032bb459691458bc539ce9bebb38b1d1751dcbc90d46e96b8c10fc2a750a7cb95d49a13
║  124e7dacb1b9bad1f21d4688a5d7ef1f5b7d8898bcc2cddaf21a222330445674989fb0babbcbd6ea12161b5b6d80b2d80217454b4d6e7981929da1bcbfd9fe99
║  9de0ea0000000000000000090f141928303f43
╚═══ 1 ═══╝
*)
