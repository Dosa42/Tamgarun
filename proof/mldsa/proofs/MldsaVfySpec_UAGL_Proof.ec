(*
UAGL ─ MldsaVfySpec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* ML-DSA.Verify_internal (FIPS 204, Algorithm 8) as a function of the public
   key k, of the signature s and of mu (u).

   hcn, hrok, hok   the counters of a packed hint and the conditions on it
   hrow, hbu        the polynomials of the hint, HintBitUnpack
   hA, hT           the matrix and t1
   hc, hz, hh       c~, z and the hint in the signature
   hw, hw1          w'_Approx and w1'
   vrc              the return value: 0, or the reason for the rejection
   verify_*         the procedure of the specification returns vrc = 0       *)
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

(* ------------------------------------------------------------------------- *)
(* The packed hint: w bytes for the positions, k counters                     *)

op byt (y : W8.t list) (t : int) : int = to_uint (nth witness y t).
op hcn (w : int) (y : W8.t list) (i : int) : int = if i < 0 then 0 else byt y (w + i).

op hrok (w : int) (y : W8.t list) (i : int) : bool = hcn w y (i - 1) <= hcn w y i <= w /\
  forall t, hcn w y (i - 1) < t < hcn w y i => byt y (t - 1) < byt y t.

op hok (k w : int) (y : W8.t list) : bool = (forall i, 0 <= i < k => hrok w y i) /\
  forall t, hcn w y (k - 1) <= t < w => byt y t = 0.

(* ones at the positions a..b-1                                               *)
op hpr (y : W8.t list) (a b : int) : poly =
  Array256.init (fun j => if exists t, a <= t < b /\ byt y t = j then Zq.one else Zq.zero).

op hrow (w : int) (y : W8.t list) (i : int) : poly = hpr y (hcn w y (i - 1)) (hcn w y i).

lemma byt_b y t : 0 <= byt y t < 256.
proof. by rewrite /byt; have := W8.to_uint_cmp (nth witness y t); smt(). qed.

lemma hcn_0 w y i : 0 <= i => hcn w y i = byt y (w + i).
proof. by rewrite /hcn => h; rewrite ifF /#. qed.

lemma hpr_0 y a : hpr y a a = Array256.init (fun _ => Zq.zero).
proof. by apply Array256.ext_eq => j hj; rewrite !Array256.initiE //= ifF //; smt(). qed.

lemma hpr_S y a b : a <= b => (hpr y a b).[byt y b <- Zq.one] = hpr y a (b + 1).
proof.
move=> h; have hb := byt_b y b; apply Array256.ext_eq => j hj; rewrite get_setE 1:/# !Array256.initiE //=.
case: (j = byt y b) => hh; first by rewrite ifT //; exists b; smt().
by congr; rewrite eq_iff; split => -[t ht]; exists t; smt().
qed.

lemma vret (a b : bool) : (a && b) = ((if !a then -3 else if b then 0 else -1) = 0).
proof. by case: a; case: b. qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

op hbu_87 (y : W8.t list) : MLDSA87.PolyKVec.polykvec option =
  if hok 8 75 y then Some (MLDSA87.KArray.init (hrow 75 y)) else None.

phoare hintBitUnpack_f_87 (_y : W8.t list) :
  [ MLDSA87.HintPackUnpack.hintBitUnpack : arg = _y ==> res = hbu_87 _y ] = 1%r.
proof.
conseq hintBitUnpack_87_ll (: arg = _y ==> res = hbu_87 _y) => //.
proc.
while (y = _y /\ 0 <= index /\ (error => !hok 8 75 _y) /\
  (!error => (forall i, 0 <= i < 8 => hrok 75 _y i) /\ hcn 75 _y 7 <= index <= 75 /\
     (forall t, hcn 75 _y 7 <= t < index => byt _y t = 0) /\ h = MLDSA87.KArray.init (hrow 75 _y))).
+ auto => &hr [#] -> h1 h2 h3 h4 h5 /=; have [#] h6 h7 h8 h9 h10 := h3 h5.
  rewrite h5 /= -/(byt _y index{hr}); split => h11 /=.
  + split; first by apply h1.
    by rewrite /hok; apply/negP => -[_ hh]; have := hh index{hr} _; smt().
  have h12 : index{hr} < 75 by apply h4.
  split; first by smt().
  split; first by apply h6.
  split; first by smt().
  by split; [smt() | apply h10].
while (y = _y /\ 0 <= i <= 8 /\ 0 <= index /\ (error => !hok 8 75 _y) /\
  (!error => index = hcn 75 _y (i - 1) /\ index <= 75 /\ (forall i', 0 <= i' < i => hrok 75 _y i') /\
     (forall i', 0 <= i' < i => MLDSA87.KArray."_.[_]" h i' = hrow 75 _y i'))); last first.
+ auto => &hr -> /=; split; first by rewrite /hcn /=; smt().
  move=> err h i idx hn [#] h1 h2 h3 h4 h5; split.
  + split; first by apply h3.
    split; first by apply h4.
    move=> he; have [#] h6 h7 h8 h9 := h5 he; have e : i = 8 by smt().
    move: h6 h8 h9; rewrite e /= => h6 h8 h9; rewrite -h6; split; first by apply h8.
    split; first by smt().
    split; first by smt().
    by apply MLDSA87.KArray.ext_eq => j hj; rewrite h9 // MLDSA87.KArray.initiE.
  move=> er2 id2 hn2 [#] g1 g2 g3; rewrite /hbu_87; case: (er2) => he /=; first by rewrite (g2 he).
  have [#] g4 g5 g6 g7 -> := g3 he; have e : id2 = 75 by smt().
  by rewrite ifT //; split; [apply g4 | move=> t ht; apply g7; rewrite e].
seq 1 : (y = _y /\ 0 <= i < 8 /\ 0 <= index /\ !error /\ index = hcn 75 _y (i - 1) /\ index <= 75 /\
     (forall i', 0 <= i' < i => hrok 75 _y i') /\
     (forall i', 0 <= i' < i => MLDSA87.KArray."_.[_]" h i' = hrow 75 _y i') /\
     MLDSA87.KArray."_.[_]" h i = hpr _y index index).
+ auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 /=; have [#] h8 h9 h10 h11 := h5 h7.
  rewrite h7 /= h8 -h8 h9 /=; split; first by smt().
  split; first by apply h3.
  split; first by apply h10.
  split; first by move=> i' hi'; rewrite MLDSA87.KArray.get_setE 1:/# ifF 1:/# h11.
  by rewrite MLDSA87.KArray.get_setE 1:/# /= hpr_0.
if.
+ auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 /=; split; first by smt().
  split => //; apply/negP => -[hh _]; have := hh i{hr} _; first by smt().
  by move: h10; rewrite /hrok -/(byt _y (75 + i{hr})) -h5 (hcn_0 _ _ i{hr}) 1:/# /#.
wp; while (y = _y /\ 0 <= i < 8 /\ _first = hcn 75 _y (i - 1) /\ _first <= index <= hcn 75 _y i /\ 0 <= _first /\
     hcn 75 _y i <= 75 /\
     (error => !hok 8 75 _y) /\ (forall i', 0 <= i' < i => hrok 75 _y i') /\
     (forall i', 0 <= i' < i => MLDSA87.KArray."_.[_]" h i' = hrow 75 _y i') /\
     (!error => (forall t, _first < t < index => byt _y (t - 1) < byt _y t) /\
        MLDSA87.KArray."_.[_]" h i = hpr _y _first index)).
+ auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 /=; have [h14 h15] := h11 h13.
  move: h12; rewrite -/(byt _y (75 + i{hr})) -/(byt _y index{hr}) -/(byt _y (index{hr} - 1)) -(hcn_0 _ _ i{hr}) 1:/# => h12.
  split => h16 /=.
  + have hh : !hok 8 75 _y by apply/negP => -[hh _]; have := hh i{hr} _; [smt() | rewrite /hrok; smt()].
    by rewrite hh h1 h2 h4 h5 h6 h7 h3 /=; split; [apply h9 | apply h10].
  rewrite h13 h1 h2 h6 h7 /=; split; first by apply h3.
  split; first by smt().
  split; first by apply h9.
  split; first by move=> i' hi'; rewrite MLDSA87.KArray.get_setE 1:/# ifF 1:/# h10.
  split; first by smt().
  by rewrite MLDSA87.KArray.get_setE 1:/# /= h15 hpr_S 1:/#.
auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 /=; rewrite h4 /=.
move: h10; rewrite -/(byt _y (75 + i{hr})) -(hcn_0 _ _ i{hr}) 1:/# => h10; split; first by smt().
move=> err h idx hn [#] _ _ g3 g4 g5 g6 g7 g8 g9 g10 g11; case: (err) => he /=.
+ by split; [smt() | split; [smt() | apply g8]].
have [g12 g13] := g11 he; have e : idx = hcn 75 _y i{hr} by smt().
split; first by smt().
split; first by smt().
rewrite e g7 /=; split => i' hi'.
+ case: (i' = i{hr}) => [-> | hne]; last by apply g9; smt().
  by rewrite /hrok -g3 -e g4 e g7 /= -e; apply g12.
case: (i' = i{hr}) => [-> | hne]; last by apply g10; smt().
by rewrite g13 e /hrow g3.
qed.

op [opaque] hc_87 (s : MLDSA87.BytesSig.t) : MLDSA87.BytesCT.t = MLDSA87.BytesCT.init (fun i =>
    MLDSA87.BytesSig."_.[_]" s i).
op [opaque] hz_87 (s : MLDSA87.BytesSig.t) : MLDSA87.PolyLVec.polylvec = MLDSA87.LArray.init (fun i =>
  MLDSA87.BitUnpack (take 640 (drop (64 + 640 * i) (MLDSA87.BytesSig.to_list s))) (Params87.gamma1 - 1) Params87.gamma1).
op [opaque] hh_87 (s : MLDSA87.BytesSig.t) : MLDSA87.PolyKVec.polykvec option =
  hbu_87 (take 83 (drop 4544 (MLDSA87.BytesSig.to_list s))).

phoare sigDecode_87 (_s : MLDSA87.BytesSig.t) :
  [ MLDSA87.SigEncDec.sigDecode : arg = _s ==> res = (hc_87 _s, hz_87 _s, hh_87 _s) ] = 1%r.
proof.
proc; call (hintBitUnpack_f_87 (take 83 (drop 4544 (MLDSA87.BytesSig.to_list _s)))).
while (sigma = _s /\ 0 <= i <= 7 /\ (forall j, 0 <= j < i =>
    MLDSA87.LArray."_.[_]" z j = MLDSA87.LArray."_.[_]" (hz_87 _s) j)) (7 - i).
+ move=> v; auto => &hr [#] -> h1 h2 h3 h4 h5 /=; split; last by smt().
  split; first by smt().
  move=> j hj; rewrite MLDSA87.LArray.get_setE 1:/#; case: (j = i{hr}) => [-> | hne]; last by apply h3; smt().
  rewrite /hz_87 MLDSA87.LArray.initiE 1:/# /=.
  have hc : forall (l1 l2 : W8.t list), l1 = l2 => MLDSA87.BitUnpack l1 (Params87.gamma1 - 1) Params87.gamma1 =
    MLDSA87.BitUnpack l2 (Params87.gamma1 - 1) Params87.gamma1 by move=> l1 l2 ->.
  apply hc; rewrite (_ : n * MLDSA87.gamma1_bits %/ 8 = 640) // (_ : MLDSA87.lambda %/ 4 = 64) //.
  apply (eq_from_nth witness).
  + by rewrite size_mkseq size_take // size_drop 1:/# MLDSA87.BytesSig.size_to_list /#.
  move=> t; rewrite size_mkseq => ht; rewrite nth_mkseq 1:/# /= nth_take // 1:/# nth_drop 1,2:/#.
  by rewrite MLDSA87.BytesSig.get_to_list; congr; smt().
auto => &hr -> /=; split; first by smt().
move=> i z; split; first by smt().
move=> h1 [#] h2 h3 h4; split; first by done.
move=> _ r ->; split; first by rewrite /hc_87.
by split; [apply MLDSA87.LArray.ext_eq => j hj; apply h4; smt() | rewrite /hh_87].
qed.

hoare sigDecode_h_87 (_s : MLDSA87.BytesSig.t) :
  MLDSA87.SigEncDec.sigDecode : arg = _s ==> res = (hc_87 _s, hz_87 _s, hh_87 _s).
proof. by conseq (sigDecode_87 _s). qed.

hoare pkDecode_h_87 (k : MLDSA87.BytesPK.t) : MLDSA87.PkEncDec.pkDecode : arg = k ==> res = pkD_87 k.
proof. by conseq (pkDecode_87 k). qed.

op [opaque] hA_87 (k : MLDSA87.BytesPK.t) : MLDSA87.PolyMat.polymat = MLDSA87.expandA (pkD_87 k).`1.
op [opaque] hT_87 (k : MLDSA87.BytesPK.t) : MLDSA87.PolyKVec.polykvec = (pkD_87 k).`2.
op [opaque] hcp_87 (s : MLDSA87.BytesSig.t) : poly = (MLDSA87.sampleInBall (hc_87 s)).`1.
op [opaque] hw_87 k s : MLDSA87.PolyKVec.polykvec = MLDSA87.PolyKVec.invnttv
  (MLDSA87.PolyKVec.(-) (MLDSA87.ntt_mulmxv (hA_87 k) (MLDSA87.PolyLVec.nttv (hz_87 s)))
     (MLDSA87.PolyKVec.ntt_smul (ntt (hcp_87 s)) (MLDSA87.PolyKVec.nttv (MLDSA87.PolyKVec.smul (hT_87 k) (incoeff 8192))))).
op [opaque] hw1_87 k s : MLDSA87.PolyKVec.polykvec = MLDSA87.PolyKVec.UseHint (oget (hh_87 s)) (hw_87 k s).

(* the return value                                                           *)
op vrc_87 (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (u : MLDSA87.Bytes64.t) : int =
  if hh_87 s = None then -2 else
  if !MLDSA87.PolyLVec.infnorm_lt (hz_87 s) (Params87.gamma1 - Params87.Beta) then -3 else
  if hc_87 s = MLDSA87.H_ct u (MLDSA87.w1Encode (hw1_87 k s)) then 0 else -1.

phoare verify_87 (k : MLDSA87.BytesPK.t) (s : MLDSA87.BytesSig.t) (msg : W8.t list) :
  [ MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, MLDSA87.MLDSA_XOF_SIB, MLDSA87.SIB_RO).verify :
      arg = (k, s, msg) ==> res = (vrc_87 k s (MLDSA87.H_mu (MLDSA87.H_tr k) msg) = 0) ] = 1%r.
proof.
proc.
seq 4 : (pk = k /\ sigma = s /\ m = msg /\ !rb /\ rho = (pkD_87 k).`1 /\ t1 = (pkD_87 k).`2 /\ ct = hc_87 s /\
    z = hz_87 s /\ h = hh_87 s) => //.
+ call (sigDecode_87 s); by call (pkDecode_87 k); auto => &hr [#] -> -> ->.
+ if; last first.
  + auto => &hr [#] _ _ _ h1 _ _ _ _ h2 h3; have e : hh_87 s = None by smt().
    by rewrite /vrc_87 e /= h1.
  wp; call (MLDSA87.SampleInBall_correct (hc_87 s)); wp; call (MLDSA87.ExpandA_correct (pkD_87 k).`1).
  auto => &hr [#] -> _ -> h1 -> -> -> -> -> h3 /= r1 -> r2 -> /=.
  rewrite /vrc_87 h3 /= /hw1_87 /hw_87 /hA_87 /hT_87 /hcp_87 /=.
  by apply vret.
by hoare; call (sigDecode_h_87 s); call (pkDecode_h_87 k); auto => &hr [#] -> -> ->.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

op hbu_65 (y : W8.t list) : MLDSA65.PolyKVec.polykvec option =
  if hok 6 55 y then Some (MLDSA65.KArray.init (hrow 55 y)) else None.

phoare hintBitUnpack_f_65 (_y : W8.t list) :
  [ MLDSA65.HintPackUnpack.hintBitUnpack : arg = _y ==> res = hbu_65 _y ] = 1%r.
proof.
conseq hintBitUnpack_65_ll (: arg = _y ==> res = hbu_65 _y) => //.
proc.
while (y = _y /\ 0 <= index /\ (error => !hok 6 55 _y) /\
  (!error => (forall i, 0 <= i < 6 => hrok 55 _y i) /\ hcn 55 _y 5 <= index <= 55 /\
     (forall t, hcn 55 _y 5 <= t < index => byt _y t = 0) /\ h = MLDSA65.KArray.init (hrow 55 _y))).
+ auto => &hr [#] -> h1 h2 h3 h4 h5 /=; have [#] h6 h7 h8 h9 h10 := h3 h5.
  rewrite h5 /= -/(byt _y index{hr}); split => h11 /=.
  + split; first by apply h1.
    by rewrite /hok; apply/negP => -[_ hh]; have := hh index{hr} _; smt().
  have h12 : index{hr} < 55 by apply h4.
  split; first by smt().
  split; first by apply h6.
  split; first by smt().
  by split; [smt() | apply h10].
while (y = _y /\ 0 <= i <= 6 /\ 0 <= index /\ (error => !hok 6 55 _y) /\
  (!error => index = hcn 55 _y (i - 1) /\ index <= 55 /\ (forall i', 0 <= i' < i => hrok 55 _y i') /\
     (forall i', 0 <= i' < i => MLDSA65.KArray."_.[_]" h i' = hrow 55 _y i'))); last first.
+ auto => &hr -> /=; split; first by rewrite /hcn /=; smt().
  move=> err h i idx hn [#] h1 h2 h3 h4 h5; split.
  + split; first by apply h3.
    split; first by apply h4.
    move=> he; have [#] h6 h7 h8 h9 := h5 he; have e : i = 6 by smt().
    move: h6 h8 h9; rewrite e /= => h6 h8 h9; rewrite -h6; split; first by apply h8.
    split; first by smt().
    split; first by smt().
    by apply MLDSA65.KArray.ext_eq => j hj; rewrite h9 // MLDSA65.KArray.initiE.
  move=> er2 id2 hn2 [#] g1 g2 g3; rewrite /hbu_65; case: (er2) => he /=; first by rewrite (g2 he).
  have [#] g4 g5 g6 g7 -> := g3 he; have e : id2 = 55 by smt().
  by rewrite ifT //; split; [apply g4 | move=> t ht; apply g7; rewrite e].
seq 1 : (y = _y /\ 0 <= i < 6 /\ 0 <= index /\ !error /\ index = hcn 55 _y (i - 1) /\ index <= 55 /\
     (forall i', 0 <= i' < i => hrok 55 _y i') /\
     (forall i', 0 <= i' < i => MLDSA65.KArray."_.[_]" h i' = hrow 55 _y i') /\
     MLDSA65.KArray."_.[_]" h i = hpr _y index index).
+ auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 /=; have [#] h8 h9 h10 h11 := h5 h7.
  rewrite h7 /= h8 -h8 h9 /=; split; first by smt().
  split; first by apply h3.
  split; first by apply h10.
  split; first by move=> i' hi'; rewrite MLDSA65.KArray.get_setE 1:/# ifF 1:/# h11.
  by rewrite MLDSA65.KArray.get_setE 1:/# /= hpr_0.
if.
+ auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 /=; split; first by smt().
  split => //; apply/negP => -[hh _]; have := hh i{hr} _; first by smt().
  by move: h10; rewrite /hrok -/(byt _y (55 + i{hr})) -h5 (hcn_0 _ _ i{hr}) 1:/# /#.
wp; while (y = _y /\ 0 <= i < 6 /\ _first = hcn 55 _y (i - 1) /\ _first <= index <= hcn 55 _y i /\ 0 <= _first /\
     hcn 55 _y i <= 55 /\
     (error => !hok 6 55 _y) /\ (forall i', 0 <= i' < i => hrok 55 _y i') /\
     (forall i', 0 <= i' < i => MLDSA65.KArray."_.[_]" h i' = hrow 55 _y i') /\
     (!error => (forall t, _first < t < index => byt _y (t - 1) < byt _y t) /\
        MLDSA65.KArray."_.[_]" h i = hpr _y _first index)).
+ auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 /=; have [h14 h15] := h11 h13.
  move: h12; rewrite -/(byt _y (55 + i{hr})) -/(byt _y index{hr}) -/(byt _y (index{hr} - 1)) -(hcn_0 _ _ i{hr}) 1:/# => h12.
  split => h16 /=.
  + have hh : !hok 6 55 _y by apply/negP => -[hh _]; have := hh i{hr} _; [smt() | rewrite /hrok; smt()].
    by rewrite hh h1 h2 h4 h5 h6 h7 h3 /=; split; [apply h9 | apply h10].
  rewrite h13 h1 h2 h6 h7 /=; split; first by apply h3.
  split; first by smt().
  split; first by apply h9.
  split; first by move=> i' hi'; rewrite MLDSA65.KArray.get_setE 1:/# ifF 1:/# h10.
  split; first by smt().
  by rewrite MLDSA65.KArray.get_setE 1:/# /= h15 hpr_S 1:/#.
auto => &hr [#] -> h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 /=; rewrite h4 /=.
move: h10; rewrite -/(byt _y (55 + i{hr})) -(hcn_0 _ _ i{hr}) 1:/# => h10; split; first by smt().
move=> err h idx hn [#] _ _ g3 g4 g5 g6 g7 g8 g9 g10 g11; case: (err) => he /=.
+ by split; [smt() | split; [smt() | apply g8]].
have [g12 g13] := g11 he; have e : idx = hcn 55 _y i{hr} by smt().
split; first by smt().
split; first by smt().
rewrite e g7 /=; split => i' hi'.
+ case: (i' = i{hr}) => [-> | hne]; last by apply g9; smt().
  by rewrite /hrok -g3 -e g4 e g7 /= -e; apply g12.
case: (i' = i{hr}) => [-> | hne]; last by apply g10; smt().
by rewrite g13 e /hrow g3.
qed.

op [opaque] hc_65 (s : MLDSA65.BytesSig.t) : MLDSA65.BytesCT.t = MLDSA65.BytesCT.init (fun i =>
    MLDSA65.BytesSig."_.[_]" s i).
op [opaque] hz_65 (s : MLDSA65.BytesSig.t) : MLDSA65.PolyLVec.polylvec = MLDSA65.LArray.init (fun i =>
  MLDSA65.BitUnpack (take 640 (drop (48 + 640 * i) (MLDSA65.BytesSig.to_list s))) (Params65.gamma1 - 1) Params65.gamma1).
op [opaque] hh_65 (s : MLDSA65.BytesSig.t) : MLDSA65.PolyKVec.polykvec option =
  hbu_65 (take 61 (drop 3248 (MLDSA65.BytesSig.to_list s))).

phoare sigDecode_65 (_s : MLDSA65.BytesSig.t) :
  [ MLDSA65.SigEncDec.sigDecode : arg = _s ==> res = (hc_65 _s, hz_65 _s, hh_65 _s) ] = 1%r.
proof.
proc; call (hintBitUnpack_f_65 (take 61 (drop 3248 (MLDSA65.BytesSig.to_list _s)))).
while (sigma = _s /\ 0 <= i <= 5 /\ (forall j, 0 <= j < i =>
    MLDSA65.LArray."_.[_]" z j = MLDSA65.LArray."_.[_]" (hz_65 _s) j)) (5 - i).
+ move=> v; auto => &hr [#] -> h1 h2 h3 h4 h5 /=; split; last by smt().
  split; first by smt().
  move=> j hj; rewrite MLDSA65.LArray.get_setE 1:/#; case: (j = i{hr}) => [-> | hne]; last by apply h3; smt().
  rewrite /hz_65 MLDSA65.LArray.initiE 1:/# /=.
  have hc : forall (l1 l2 : W8.t list), l1 = l2 => MLDSA65.BitUnpack l1 (Params65.gamma1 - 1) Params65.gamma1 =
    MLDSA65.BitUnpack l2 (Params65.gamma1 - 1) Params65.gamma1 by move=> l1 l2 ->.
  apply hc; rewrite (_ : n * MLDSA65.gamma1_bits %/ 8 = 640) // (_ : MLDSA65.lambda %/ 4 = 48) //.
  apply (eq_from_nth witness).
  + by rewrite size_mkseq size_take // size_drop 1:/# MLDSA65.BytesSig.size_to_list /#.
  move=> t; rewrite size_mkseq => ht; rewrite nth_mkseq 1:/# /= nth_take // 1:/# nth_drop 1,2:/#.
  by rewrite MLDSA65.BytesSig.get_to_list; congr; smt().
auto => &hr -> /=; split; first by smt().
move=> i z; split; first by smt().
move=> h1 [#] h2 h3 h4; split; first by done.
move=> _ r ->; split; first by rewrite /hc_65.
by split; [apply MLDSA65.LArray.ext_eq => j hj; apply h4; smt() | rewrite /hh_65].
qed.

hoare sigDecode_h_65 (_s : MLDSA65.BytesSig.t) :
  MLDSA65.SigEncDec.sigDecode : arg = _s ==> res = (hc_65 _s, hz_65 _s, hh_65 _s).
proof. by conseq (sigDecode_65 _s). qed.

hoare pkDecode_h_65 (k : MLDSA65.BytesPK.t) : MLDSA65.PkEncDec.pkDecode : arg = k ==> res = pkD_65 k.
proof. by conseq (pkDecode_65 k). qed.

op [opaque] hA_65 (k : MLDSA65.BytesPK.t) : MLDSA65.PolyMat.polymat = MLDSA65.expandA (pkD_65 k).`1.
op [opaque] hT_65 (k : MLDSA65.BytesPK.t) : MLDSA65.PolyKVec.polykvec = (pkD_65 k).`2.
op [opaque] hcp_65 (s : MLDSA65.BytesSig.t) : poly = (MLDSA65.sampleInBall (hc_65 s)).`1.
op [opaque] hw_65 k s : MLDSA65.PolyKVec.polykvec = MLDSA65.PolyKVec.invnttv
  (MLDSA65.PolyKVec.(-) (MLDSA65.ntt_mulmxv (hA_65 k) (MLDSA65.PolyLVec.nttv (hz_65 s)))
     (MLDSA65.PolyKVec.ntt_smul (ntt (hcp_65 s)) (MLDSA65.PolyKVec.nttv (MLDSA65.PolyKVec.smul (hT_65 k) (incoeff 8192))))).
op [opaque] hw1_65 k s : MLDSA65.PolyKVec.polykvec = MLDSA65.PolyKVec.UseHint (oget (hh_65 s)) (hw_65 k s).

(* the return value                                                           *)
op vrc_65 (k : MLDSA65.BytesPK.t) (s : MLDSA65.BytesSig.t) (u : MLDSA65.Bytes64.t) : int =
  if hh_65 s = None then -2 else
  if !MLDSA65.PolyLVec.infnorm_lt (hz_65 s) (Params65.gamma1 - Params65.Beta) then -3 else
  if hc_65 s = MLDSA65.H_ct u (MLDSA65.w1Encode (hw1_65 k s)) then 0 else -1.

phoare verify_65 (k : MLDSA65.BytesPK.t) (s : MLDSA65.BytesSig.t) (msg : W8.t list) :
  [ MLDSA65.MLDSA(MLDSA65.MLDSA_XOFA, MLDSA65.MLDSA_XOFS, MLDSA65.MLDSA_XOF_SIB, MLDSA65.SIB_RO).verify :
      arg = (k, s, msg) ==> res = (vrc_65 k s (MLDSA65.H_mu (MLDSA65.H_tr k) msg) = 0) ] = 1%r.
proof.
proc.
seq 4 : (pk = k /\ sigma = s /\ m = msg /\ !rb /\ rho = (pkD_65 k).`1 /\ t1 = (pkD_65 k).`2 /\ ct = hc_65 s /\
    z = hz_65 s /\ h = hh_65 s) => //.
+ call (sigDecode_65 s); by call (pkDecode_65 k); auto => &hr [#] -> -> ->.
+ if; last first.
  + auto => &hr [#] _ _ _ h1 _ _ _ _ h2 h3; have e : hh_65 s = None by smt().
    by rewrite /vrc_65 e /= h1.
  wp; call (MLDSA65.SampleInBall_correct (hc_65 s)); wp; call (MLDSA65.ExpandA_correct (pkD_65 k).`1).
  auto => &hr [#] -> _ -> h1 -> -> -> -> -> h3 /= r1 -> r2 -> /=.
  rewrite /vrc_65 h3 /= /hw1_65 /hw_65 /hA_65 /hT_65 /hcp_65 /=.
  by apply vret.
by hoare; call (sigDecode_h_65 s); call (pkDecode_h_65 k); auto => &hr [#] -> -> ->.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaVfySpec_UAGL_Proof.ec ◇
║  kapsam ─ 21785 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  9de6ff670a7b0834bc455df79b13ad2fad7eef043c4f3eff915287ccc0e2507e6c13decc6c3d2d3e288ffd32d0a4db0d3ab92d06b930266fc71891639524700a
║
║  ec9807ef2bce06762761e8589ff5bd4222948e2e409645b1b9de5077080bac4371cc5eb25eb0d3444e1bd8f99a5fd83e1691c8a70efab235881a4b7320da1460
║  2c0f1d20c4c26d60e22f48cbeaa273c3f27e26c54dd13c81eb16fd1a599a06c67d70aa3f8a361715ddfad36576f2d9ab9c2db8815e6c0dbda0deaee3f46c11b2
║  0820250a72c864c92c4ae8229525d215100945e3f004c65c8f82984e0e6906921da114140cf3d864413ed0d6012d6b6a3788ed53ec5a330cf1e6a09b185754ec
║  4b346b3dfbc7194134cf3002f1b5131526945bf4f234e14fa8a36ca41394fdcac1c8399715d32bfca1b6a0b7dcd6ff3e491700bf61ac9663678f401980cdb187
║  b01a848c4b61ce8ec13e311103177e9461890003dffcfcb307b695c692b94c394b8d17b33f25d242fec69585bf2956a03a1258d159fc1e0c8cade3de40aa6222
║  b650740c9160b31f444d62cd568a1ce6cb9f39d3fdd731cfea59e0b3f5fef57354bbe51bc74835e0bbb3294e7b8463fb61026b76657e3254ad27aadad7b310a4
║  ea4cfa3b24e446a27e7ac0ec206f34b6d064ff90b5799ff046713772064c28f3c46f149aee348267fd3ff19815b44e2988637aa92dfddc3b990af6e3861e5761
║  2dd3b27801c67dfc9cab82219415a645718a6d6e1a8628c3ebb6525d1b50a0950ada052305b98694fa01cee6db06a1b73b5a0cdcd7c1f1553e49d8c6cf2cb652
║  0c243dd281cbb4f44b0f77a1caa2aabdc1a2a05e27492edf5001bfebeb2c6ed021a3e31fe663e7c31ae33af619348e0b7066ca9ab1ccb09232b4f76a81d9dfce
║  effa73c440977dac8d534d26500aa6d58a9cb7289112c6277964d794c53becb2eded2609c934574f29246b4cfb75196089cd0db30415acb81db41d0296e913cd
║  294710ef00cc1f083470435565ceab3edac236575e7923a0223d1b0df61c5ea66d0fa8e72f081851e1757bc87a63ba9e7e4206b82e01bc37c8702465e96ae49a
║  267d7aaa9056a9919e738dfed78ca996be1c0840dd70fd3c7b5f989b820619b5b2f4d8751a9183b1b080a0e6a960065fe24444c98ddaaf03d6b90a55ed1c5f17
║  d0c402fb8ff684e1cd3eef903172c36bf50be8d0d63ea108e86d2661eea5be5379a4701ee93fbf565a7d14cd647df356968e3f9427d33189adb05d6a5a8be14b
║  dd704501fee7b4137824b1d09b577d2f737fe1d436dbfce1f4c3a4196f58933cb22ed605e0e8819c296547a7fe58dbafe530b7e3dfdc0f87e2693414ebe33946
║  4fcf620f9e7ba41379ea46c1242da0dffa37732135d8b490afd33bdcb3e5642572a6a14186ceb474a57e8d8c706fde6f3730e42aae5a1dbc135aa0a7ac4c1792
║  125cdc7ac96a6952d0f244d23c4e579b5a069b79609b51fa5237d1551aebfd899a5267002dfd9fa2134d38ed4ddde7777c2b08c2df7d763021a9b2c4970d4394
║  c732fad30b02dcb8c691834466366fab53a7dc25369a82bdc9df7a535559cc94138dd62ee4f2a348e877c075d36d07fb0584dad4a48c2524332f2cf0af9ff04b
║  818b4322fd009ba1d29138c718dc2673e446c8063d6090f393ac0a13152d5524815f242c2668bd80c1ebaf2e4e55b7568889f42bf18cbec9a87c9ea0cfdce59c
║  26d45823c84425b39df8e83766a84ab9e2ba08b2d43e7c9a5dceffd5aa038da902926352f2d9ff451ee4946e9371018a7d12367aab999296888f3e64c3a6a0b8
║  39a7f1aab20e4b4ed4e7279b94ebe1cfe250acdb367dc24f7d202bf895e7931b324524a99837422ef61eaec95e6180a70b856feefa59bae021c55008357b3c5d
║  8b58e30fb8423b0e8408dccc5bc25eceabe3c6f877d576a31c35f2cd043dea54aa5c9b13212c3c753bdb0d71f1d7de6f1ea1818713217da4e88354bd8232a774
║  2849a1dfa2ee5542ae7a83be13684f56bac02c43dc076d14d192c927f387148edee278b47b0b575994a421918a05a15307092f689b5374c19d3d15ad04978760
║  3facc04854c8f68995304334406f108eaf72642c2fed1c7c408831501d9a29d932d7adba970f6bc493d5b6b28a65da93181d7d3b331942281a8d801fd9e7d725
║  9a108b3e8401edbb9ae92f13bbfb7094edf47523dc1bea3db0aa535ccd89da6cd7d8013d12f81b878814067a9e68998bfc2dd74117c3e1b0f7a10618b25105dc
║  1f900961cf2fe8f4a49e4f73c6f9f0d1520148ffe1af66d3d124a0e2d273da101456014f78b6bfa5470b8bce08772e8e713ae711bed2b81605f2ee37c489970a
║  0bc64e55e8d2c2e871500e086661132e5cdd17eeda3b691e5dd66ee5ee939b8b0b4bb226aed3ca2ed52c9b7e3cee45df8fbf706f2fccddfded600cfea43dd6f7
║  d97e8c246c23487c3573df1eefb92183ada43d75df8aadec820053201a1b6469fc0fa19664ca228d162ab32cdea5a455b06573d9f926931dfa777fe32a766f0c
║  eea8e875da79d8d269d7630ad92690365b4f39ea0b3f98ea0f27714e3d7f800dffeb134d3731c426f0e4aeeeb2f7f5c1064106baf9ca60c9831989507f0c1e72
║  d9857f504b9208de1a4dbd03b7043125959c66f9f147a5d483a56687885f6dd48bc196fcebacb157b64a835bab1272c86cd0f051d6284d961a51a6037b25b824
║  bb5e29ff21966a4f91315f6895d25e42c67c618bf0a87222001825407aee5995c66f969a023cb4d5bd2bb8b90df181f44cc77de567e57a539e02b454ab61c50f
║  1c867da78605e0fb8df7351cec98df4cb83013b8d85228f1e544ff57cb92311f6abe4f929debc5794a58f3787018be8014e18c907e8103c5f54feff464f69539
║  6a0be5715cfcdfd34fb896d615a1b05c0c9ad4b2341198f3cd88823690f50128d962b924868e54b41f22abe0fd2e8d855afcfe8dfc5c2c63b231fa83551ddfbc
║  702bd7581231cdeff890f39a962b0411db0d141f8d8c31f3d80573bb9910ec8f4427a9c56974eb2bd4b6fb9465b97852de6fc91270530997aec06ea88b75c8e8
║  75df4af797ea58ff84a7bec6f68d8d25db06cfd0827579e68fbe8b12e37fb43e1b0d1e363e4368025c18f8fe5e012e8e6818d0f2ffd6de47414d1fd85e526e5b
║  8d165f6fad5f63d6d82070cd2fad5d26893b64e746a03a509c4ed289595b5c6a6d1db1511959487d106bd9ab142d8e205d557b4685234628c6421e00a820be29
║  4361bdbe171f1b5edd8dfd5d9029831f59e2bcb18cadcd475bb20872340c823e8ba6a6843306e9be618f14eb0e1aac7c33dbe034ba398381a956df43bd899ffa
║  a383b0a891ca329c5117512f4631799a764a509b0b304776bd2b9e2a9365cea95862b42b4d0651eaece8866c2c4e15310aad226f4b21a21853cac1f892948c39
║  7ddcc10e8e43f263871af976e979c0a251bb64850492f212d6f8d4bdaebf2c3e02efc3c1dea76bb6114a4bb885fde369d30173dfe9a7f0457376f389e9dead4e
║  b398ef155d59afe78e4825ec76e8e640cf5b69b40496abf2c3d5939080cb6602bca8faa0c58ec60b3a98ae947218792afdfd1a7872ff91ee901428f121d608f8
║  1bbff6a6053d4d4f22098d4284724c9847f9570b17b13fb68e5a071f5c1736b381671795b207749f0cafa64b6f1f3873193ae282bfa8e18ac097b5149136b5f6
║  ed3601b627d1f73875d035317419b3779c1305429075bc6890831ec1a2728afec27bfc9f5dbebfba459454bbfa61633a62f1532948b8b4d10c5c45ff0f38be75
║  baf737d7a5057bce9f5ae1ec37186b7a9134af6519d6ecdd5a06d9045bd26316e69d98c1d8ef33a4c88083b0851e90f1dd3250352851bf458107571422283b92
║  22ae41847e0743573662841ced5e4d7b41cdd2bb8e7a49cf59be37a3e5d31056378060f483beb8185176fc10f3fdd7aeeb99934515913a81fd6b70216ade1ddd
║  dc41375d641a260c3c9401ca7978faad872a08b0a1d5c2599662bce1fbec7e3a9be18380f927aa0579d227bd68911ed9135531231890f61e0321da529a1bf586
║  f2cc49a63840ed93f1405a4b2a7045dc25a895a4984b775f53df1c5328a90e43b186e59d4019aafad32168205d80dfac122bd7c3bf5171ec8e5098771cb06168
║  1a33bdda144e229b26d9376e87c33e4f96456562ca78a6d1f8ce2d22a41756001580b4d6d469f2e2c350a52832bc5dbc7880ff34bd7ce787b6790dc553134b4f
║  28418ad66a550ac9d81a2c96eed1da7e48122e4b17713db3b80ab42e93a7ce5acaca237ec0b83f9bdeb39195d9027cc93e0bc680c6f511485a73200be3a8472b
║  f7b071c537c1005ccda98cfe13d5965b391fe8fe701ae144c7663b4d49d01c39b623ee45b073c89a8a1b36b56c33fe0d6de4afab75b8532b991002bcb3ced47c
║  088b43bbd22e4a9c8ea5b46767d81fac14f0ae3b6b4a361c432dfc4a1b442aa4d4522d22183737e5f156aff24c220a06726640236e7d80782ec4f33d6fed4235
║  9e4258de2741155efced268045c7dd2d266b09762d67cfaff4a22065424932b79186b523607b094e169dad7fdd9ee1bc341fbbfedfecee57d17d59f51a1c3ebc
║  c63994c894e1bc33e42a5213197a33edfc5048320263ea527514a1161e80b3e3451fc2bf455f470a033378784c210308fbab0bf25e59295499eee75bbf969c6b
║  d2d182a0fede6a78b5048b271a8e64a3bcf2533f589176d05be354f54275df306ea89c2e7d7a1d6f5d4b9c17da8fd20dfaea09dce715840acbb32613548b39c6
║  3e943c07f1ea240d074593137a2aefa26f99b93c29d8665bd0c1d5c3d663c9e94136d75ee6aa0465384be87e360347af711a27a29ba49e9ad9f0c192b71e7cbc
║  72b84680b76c8a61dc8c47bb0111174aa2df3f3ed06cc5360a3e119ef78021242501ba029ebd15bb1a0ede83e0a4153d194b33d03dde4f98b206776b8b3b456f
║  321c3022083f724c9b1e2794b87068a1a379e7980633f561f266618a545b24c1935294762545e5afc9411ecb555e3f126cb19d5310f8fa48c3c6c27bc89449d0
║  2eb712900a12bd0f6883459888f945242145a50655ee0ab39338f7ce0860fed8c76a6cc1d94af327020b9590fc2a4fbe1f86a26066d403f0590f90ccdef98d0f
║  3505309912fb0fb328a0018ee9561cebf0fb690c617923050a393dafeaa4507287ef11b45724391111bfab089081f134360281ff2bb25d4a6a51c877cb75dbaf
║  a90c5970ef995ba3bb835a61070dd1756c3f8882ef947888ec36d7ec5f2c549179d2281fdc742a2c538db47fd51d41158f272d4f9e7c9402485766254443cc67
║  30163ea2bde8642e45828ed257e6160067fff31b6f9cfa76fb8fae4cc5b99fb7b2c14181ae3a1243b5ce285d63c5ae87f1957e5807e068c56e38669484d566d4
║  f49379eea835dc40707365c316487b21035e4f2f0f4942afb5dc33369ccca18e68f2a6953b0b0e1b328046874081ad1d2ededbc35d1fb6a8c960584cbbdbed52
║  de27d7e2e5acc8d23df43b24d28789e1adc0411f50c7722f4b63da7248c6caa73a520e8baedd83253ac3883da4079138ddaaa4899e1373844ccbb20867632cca
║  14172d648a8ee29b169fafa601d553a78188f44d618b920c3cd91735cb90f2d4ccf759124cdaad64b558755fecbed1a0a27fb05daf6db28932dfc5731219544b
║  516a46f2d7932354b55d4225ecfa57125d0301ea492bb8269e7dd8ec8e6a1c274f7daebf414263a7900fff69d6ab6a96d0a3dd536935b8cf3f843ae002be2fe8
║  3aaaaf573397da150dba671bde3a70146b9b58c8ec49a3e0282f91687eb8c1de52536e129452e21ad0b3133c36dd643962b3302211b27b6d2409ffabf25a4d6c
║  faa94ba55662da789fba0790e11a565694c7add7354ba4ddf99ce17a922b5a129c6d83625683e88a0a54c9f491e9a0940667ba5128efeec60ed7a3bf93ea654f
║  f56c54c30ee5dba5e7bc28430ea5ee891116da1230b7645b519821e72a8a015a3014bdbb2d3b463573837aa3660d00c141748bc818a5e9f679ba6c59c9428a22
║  fd21493ddc7198a916e837bbf0944bb1817195ebf6dbbff162b78d56711bf42a3c01e6d0967d66454c2c8e25d74280cd5a99639ac3fd5162cf9d529980535e8c
║  a0358eb050f52c58337a6d13e2dc605d3c0538e8c16178799a436636230d6eb91538bf1bc243a69fdecce3da7ae7769ec3a84c47e5c9199d8b85176ae48b1d0e
║  89708e9ebda5264143488c88ca5f69a0187c4d5486460f2d7dd37d1f8ab309c45f677f3fb458955ca17990214d8a9881520b5d36f30af088904962e5ecf02e85
║  7cb78a3940248337e1d7237180e09959f0639888ecb614ccef6c89cc8ad0f5651ca9bb00b5f3eeb8887b2fb76143a513f8a848339bcc873b3ed1ee0b0391a741
║  abec12e9a98a9e91442c38f87630c007bd9e90c68dc20a65cf78d27696201336caa08cf1bd8fd3fa2f887072dd4e8b5995bd02fbb96bf85097cbc8b75e2ac4f4
║  9cafb2e5154d7f8292939da1c2e0e7000f22235491a7a9c8de0c103e5f808a9496bd0149bec0ce387579babcc3007b9396b2bdf45f8997a3adf4000000000000
║  0000000000000000000000040f1922272d343a
╚═══ 1 ═══╝
*)
