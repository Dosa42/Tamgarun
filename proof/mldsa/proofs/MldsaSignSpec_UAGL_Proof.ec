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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d1a89937a63150ffd0379a5104646a4d99c74223359593354699debc9750b967461c42f0a39ac02997ddf7ce98ce5d1d71240d395671241eb0be938cd7b3f203
║
║  beac28c36f8d352a53263c352d02ec8aa3d04a7342189f54bd6da04156f28aa526537ff378ed8577f636b23480385a12552a72751156c4e127d045620c1c81ca
║  ef572d0eb9664f6f201f783e17fc2da1992169be267f40eb25e15c657a63ea307f9ca3edea87a0a5cb5ccf74103c3fd1c05d92ddd18a0ef750713d3637b44b9f
║  61d87aaa6edec61faa9961f62431fc025bce05a9e2172994b4449241307c37f4951628a992050c449e7b4c35301e68876e5e72a52043b4b6b9b8a98f557372d3
║  e5754a6f6c2a6e00a896c343659cc27f7ad89644e013e772cecaa0dcc1237bee8eb2e0f5a6653c0450d7e71396221d7bf0c1479c12e55b09c99b8a00eae778ef
║  531e7e8ab66ba6f00db0fd5ab25becefd9f99050bb8148c622c489a0826a3c7d21072cd96bca01046b0faa13e670017dcb4e1735805c4c8f564a852052904eae
║  725e9029e216c72ff24208b3a811a01ea66cc891bd44b34d412075173d90ee6feb00e8d877cac049fcd7e52490d3b08e9249cf00fecaad44a123921da6730e70
║  40ad0363eba56bcbb3867e621fbba6971c87be191415b6fa65f3fe661cd6ef8ed8cc7b25905dfc7245313cc88cf8a9480d07e16d6e4ac3b21b81af791e6efb48
║  27ef8f7f118080f2b0ec3534006142a879ff229f0bbc2f1d3ace195992f7f4034df6a047f2b7766a8de3e7cf0e7c1eabf2c2f5607a15f40fbb311c18cee62659
║  74d2ac0f6fe7b34276b13fa92bb58357ddfdf7455f1dd7370fa33780c7adbecdbc4b92c325f928f533191335f1b2e1c787d2983dd79e9c5c227fde27ffbbe729
║  22d3295dbc522b7059a6aa9b35c83e1b63467b44e01f43567df1163876d912c7612653c339b5bd0991a3526c0d38ffa606d72d91300efbb75acd8b5ede12e171
║  45d204864f45ad6b8b21b981257b94b8a1a92d001bd9ef79fcc53d2ed1ae61cf4f2c727a8ac5d14c1c85dd5ac51faa530fd46364e9f6f8bcf424476ab139c835
║  98be59bc7d2210fbf1b789de3ea5498fb544bbcb0552af24c10286a53d6f641f636c0d4e863d6f0559a25235af05b30c1057898792ea1781f213a5ec6e70c0ff
║  ccf40a208d89a99e73e5fc57cb822c563693f8cde85f45c185700f5214fe252a9b9f8783a4a18cbcda79ab3c4ef49021d857ae462c21d73be55b2fb565d6d5d7
║  b653f7743437a64cd9f4faef2374d9a4656d30480cb25f835d49992391bdc0504bd0504741f1b1da8b836be6a8f40996e311139c76b9008955bd903af7b92a54
║  8e04651e3b5cf0903da32433f01f05d1773b1392f3bedb7bdc6ca68b57113792f9a117bea0f802c711cdb9a254c894a2f67120cbd5905fb412931362b6ed0200
║  f5f4b3b1f2d22b4b0783083261ebe8b194ae23784a1c8d1eacb1f2e950346098623bbb0ca1b4ad98dcebe7f96dc552643b1d7ee3c83b5fae7eefe8103998a960
║  594604fd1c1b96f90e4513c7e029cce40bbfc2ffe52f3f9b401532545ef261c50b2867eb189ca9d4065afde278691a299e208214c84021efa36be8deec2158ba
║  3f20a0afd19331d3b2c2ff7ea79125408d776dae14b828c336a4aa0d9f67067d9f8251af7d08b9aba1732f7b04621d39bb6936b630f6f07cd654b6cf964d1db0
║  0539347ddcae12aebf73b22c3b91fc555f6afa94816cf0c7aa68ff989ed955ce38654363828fea4857ffe0d857841e389d259e4dcd386486a54b5c3fb8c936a4
║  12d415b06496618eb1986bcfe9d76a4921e651432ddc5a7abacd5d6406274291ed2aa80d935f1108109c10ec3a0aac3e8a5d87bc9b5d66f7086ffda0c32e146e
║  673bb6762bcb64d9c0a0bece1012bad7402df95dfc7041fd82c11f140cdf5dd044bdf90c3513a76568b22b0cfaf149298af130342af313b01b6951f493548627
║  4ea47de9b7067f70e6066111dd670cd9d7aca088d19e4a6a6d496bd46fb084b1b0aff18504e1952ac4af05bc133b5016263ffeb7da3221247af310d8d2041afe
║  2bfb96986ccdfe5ce9d04203d618cc7182ba47113c4da6cc36afd843546fb25eec805499cc94ec1ac771be6fd482d1153eadb00a370bf704be6cfa215bcff4bb
║  00365220be3f9ba92605357704241fb41c06ba79a18f360a93dd22c669d6c78b523f4e7e6422f37913b57d02c0a5f026a245aeb5b2e3362e3fdb98b8c6dcf10c
║  aaae81ac6962277909c8cb00de13b5a1b3e6e7f6ec7a37cf17a38ec33ac0561c1547ffa27f7f4a5adb89390f5ccb5056d6867b232fab40bd072d32cfd571ff35
║  9f585d132dde49a2a7feb6bd9355bac243b8237f9ccccd8a762daddb1b84f4cd09f08f98ba3dd4dd82b963ea441effb00cd1c1633dcdc9c0e2e095e9dc845feb
║  629b1665278e9d1267d58d3e3bd3c14ee19d75c98354c8b78fd477a46d41afc93327485d5a8233fc3e369f2419f502fe9a02c320369a2a2eb2208cd9f0668a7f
║  e1847a9384fead34e7368349d2c548c8986162661054978de99befd35a76313e47a5825f98544f779eb816889f7a51c55e0cf098a4c2ca209e0d1a729a1cf170
║  992d9da70b573c61a346354fecbf4d0f481455401cce4c4a563cf2eceef0ef771f80dcfb6a08ce4cf11b472926bee7fcda3fe9ac7f34d9775b51d5ff9f822319
║  86ce7c1d70693fd66346a0ab11109ec33d0d2c805469aeb5d864c3e908a0a0e7572e71dfecedac04440aa8fef28ee9114778941624b85bb4d17f74b981bbb455
║  96c50d4c030588b7ad6994353f277346d2fffef08f9e374c5032c8561a30764623f272974f5fc553409de7d89493b7fc3fc8a30f37128f3341d35af6472d7087
║  d517e29753e69021fcb1eda818339ed5d0eef5aee36c6cbf24477884210fd613518c6a0953b088cc57ec12dce9fa549470794f0780d3731db6b5dee70e723b83
║  2209af872120186ae4fe4362525ab4dae10bd7791006deb0fe5da2ba3b39ac41aaadd2fdaafa55533d3b40e42b515eaddf6cbbe35820f935126900ff86fca511
║  af6be8344ac2ea657b21c400c8043a445d5697306d198595f2e90e9d109f8faafbe671f379fdca2272b6085714ef192ab585b8a1750c458ae18a2b5fa06d47d6
║  858cb2cf36b136ca0e5f8339b2304a5b2617fb6513f573c2e4cce41e4b09ea3a008e420a0809431e96b8f9148293c925af5a84ab9abfed509f87faf4c2f62bf7
║  f33f3c683f780da9994939167ac31e804c5d57749e76da82f324ccdc78cb48bba99ff3c00cbb0ddd88f7c1cb881ebfb75c8dafaf613ae2db7fdc9060420f99d5
║  dd26a2fbe718817f7accd61b6a895f717000fc4d3532e1f3d34807fae14bb574368375ae67a06cd3e4386b85adc93a7f69654adc8e04337eb8b99fe30fe14602
║  f7fa77227a2a04fc42771d89748cdbc9f02033086afee12f576438fb6b120493fc3f235361ef9beb31ccf099c0e2f709b646c1ed92e2acad0061f2e8d7168d9c
║  a2ff06956684a373a54c56cbad306b7873c4ef3cd3d16edd5c83fcc575e703156b48d8728059623b7df30837c89a95cae0dcba68ae3552b1dc93dcbb095498ab
║  9fce7b007f7fc7f766123042b6d4d9a9230269243db829ff49af22f44575bec4830fb5ecaf8bc534a9987f0435e72455fb6de859731c83b0020c8aebfbddaedf
║  b6e5a5bd451cac32028f2debd2240e16b82a29d9006b002a7b45746bd3ebacc1edd02876e328ca1502f8582473591df1bf1142d885983712ec0bece8ef7599ba
║  b81bacd6bfe1dcf594fa8c8f82bd8d88eca6acc4818334db66f560a3c23e0747f4e862427b80bf4a26e0f0f1d49da510059ab801d457fedf4fad9ae5aa93e390
║  ac785c30599ec7d8b36f57c0a156043fe389707843c8970ae76b25e038c204b060477101fe2392edba906e94c3a40bc6cc4e0ef6a9b0d6c94998108ac014899d
║  7d8bb2097b9564a03ed4d146fd53a09c75480fafa218e94e640dca77d37a40b1c16aa29fcfb3ecf2cc81ddea1e8a9d7438d67f7ec9578fded29aa28141aaa2a4
║  bbc6bf052131d3da7303ecb15ec8fc150c15befd0ac637f582d4081308a59c5e23a705f790b41fc28ed8111369256e6568a2903a5a4c6d6e6e6e7aa6314034da
║  8e21729e981ab3a9922098e77849254e7bb4564e845139b095cff59c1f5b092e49a77004b83604083e1dc7690afaab67d63a17ae6e144f5018bf342aa81c23fd
║  df252a28d5c5a8d34504f6b0fe072ef97c5872db15d8efec5177fa2bc570a42c8c449a6d434d0b44c99c275c20dded335a0884c2c1a5125144bc4e9d21d532b1
║  c407b2832a4429117638aea801c5494c5d5b0a2cfc462c1e5adc19d02a1533be082979494e968c004a45e1f5c56d71ae262c3d57a26d71627e64a8c19ddce6dc
║  25a7c4b4de031c8a17f2dd9c0e6d4bf47a77ae0495900831fe0f5cac9abc478ddfb2234d0d95ec9a8a59d832517d14f3b208155f3f4fc281889796ec8fb61a3f
║  3610c9a3e0f73676b425ce54345858185861fff9251bc1f8d47251a8d24b0cb353c960b61a1e99bdbb4547f832b77902f9a224ead3dcee3547a51893898cfe23
║  5ad4c671b4a4910e85cb1226219644d9f81efb4677ff59df3e608eb8fb768e8b39e28ac79c2febf7e78394e762e2b3e5031b5303ce2101ce0581e5d6b8142130
║  e34b9b8a0b08bb1831c0a7433692a5fd40f5a8c867aba0e1895d93d0d58caae17f8716a1d6d3e7c40d98166514ebe000f97c9e54546653b845d32514700f1ebf
║  47fc601d4971ce600c9e4eafe194f527d31afc395585e053745b39bd21b62d86dc83117538f7d36cf8f93a9798c6e431e6ecf9107f8cdaf71c94676e3de2abb2
║  732418f79710ce82ce556d3a8f1ee739db0e862ff553cc869550488bcbad4b368f7d09b64b4360ae594b01cd32921f417c87f31ddd3a363c05470b0a596e1ddd
║  f16f9e1597027a8b4d6eace7904eff25425caea47588d3c065eb6dc0bf1612dc4c4dea68aa8979150ae98a4f945388ce7470579773b93cf7a3d186093a363faf
║  ef6adc6d07aa692f60e1da3eca86fb75c5497ae9bf98297dd9ab06b8e0aebe549ca032d23c94335808dafa6c6c9d9a2eb99924a14a7dbebe3a1649d6fa4eb7ce
║  5203ce8604c492c1fd65b7ba71de3ee1efd9a91faca2935f933461a5d2f3701584b2853277289d2cb493ae1b13af323ca272ef9ff72603793416898232e30e03
║  a18e7e1e116b09400bec205736010933151cddb505dd3aa54900541cd9c4d6dc3de62a759e6415d41cf109f50d48ba0b87179dad4e24ee69eea706f6bc50fe5c
║  15156580704ac0e0447a9ad5b5072d1acc7c96d9699dfd897ff450d5fbbc6972fa0edda29901cb18e2357eeea3ae5ef1be56324b31bd410241a9af6911ff1f04
║  e60b27bd3d238820ef510cb3bbe2f686dcdb96c6aa54c39d7a9ff67059bd9386d8575ed4513119a51016b67580c919142b9c42bf6f170795e7cccd05f354d019
║  f5010e4e467b1a0d2979006a5b27b267609edc16ce7b4f3fd78d2cf447d6e55bf801b56786f6f793f5227d05113f89387da17b630a847aaf6aa02f8dfbe1b78e
║  1ed3fb26293a1cfef836f0aced05234deece972430c9a0112d836be490d8d02c41c6076d4ef381aa34b29d3a35ff5d891235c12745520ba978555582db8f2776
║  aaab163cb310ed882e41cef8f103a562589914abff09b16a0b5236b51bb9a67b247f604278ea0a4d45283f803fba5ad022e0491debadf100eaa9ea2160cc954a
║  58c54dd81bf07765abca713787471239df508c7d00100d1cac921e077e8254fcfafd6aa956c079b04670bfb349d29daeb2ec4527e89421e9076bf7425d1070fb
║  c6bed92b366df8f6172764123eca83a2d3ea722d65a583172463cd6035873a88d87fe51a95ffd2489b553f2dd7c0a065f126e7602bf6fb96e6d9dfad0a3ab9d2
║  fb91beaa769469fb5b9cffa509d0fb6bde4a1af4d38ec47c6de2a3aff25adbd0b7ca19673f2ec4f4e37c7d4c4e2b353d2efd21e6a624c9acbef0064e47884bfd
║  df773a1560150069eab7c052ba9d78befa2a615b93b7aee89ae01e572d944fb004c9824236147120403f73426a270194e93cb4c1194c42f449425fd73e3e5c4a
║  5665486b25b00683024115a4ac935d875741fc1fd5fcd490d1e5ce0a76b9f5f1f47c2b1cfc6a15aaa5b037f3a551debf69f5da190eff7965391ec0d02c3b0d86
║  26545d83d0ce9eae75d97e601b34c89a5f1534b79acb470399c0ba870bcaaa1fbd876dea690cc966704e75c9e0cc32a5103f1151d809609ddb99e0dd566a0672
║  e3df4c13e8816f5e0ae5467345d7735b6d822c8e425e11186b9970d25a267d7f37d7c77a4ee583354c6ccdcd1c0d90fdb593832690ca584d190b414e0bee010c
║  607f90c1825cb3309fac8705133e89964aa81ba892dab2e7d9f00ae3c69168b6185b21c60e56667bb69835717da921f042dc7c6914c38eac96f8dd6d7d2bd7be
║  0a123358819598fa2a466066b8c4e4000e12152e3e767990bef4114a9babccdf11222a353c4e55686ec3dbf0f97ba6cbedff001926384fcee3f002315b646777
║  8a9a9dcad5d80000000000080f1a202d323a46
╚═══ 1 ═══╝
*)
