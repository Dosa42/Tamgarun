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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3e95bd0ff421ee0b95f4dcf4e2efa3084e992c4c0febb7388d121b85ed9d9413cdd6d0ea53aefd9a29f72dc03e3dbb78df963e33791995abf1c64ccd40c15e01
║
║  5cafa7aabcdef857a9da25df3dd6835e32d1a64a8ecb6dc9cdcaa9bbdfc21ef504c75a3340304c087f873c501263f84e30fa2f82195e9ed0d6c32ba5fd3c90d6
║  7e44df7c627962b60df35565402e94abe2d27edacaeeec5987d515c501e509f597c6f5103917d846590243fe691fcfdccb9e44a01027c0ef3e18cec1ac943513
║  d7b1aec107805d0af38f839f30d2f5f51bf6d7098b7e6ed0e38451c1a1f49281ff98188a20366185fa4020aa8d0512e04cca9f6cc80cf6e45c1e261f562af923
║  d1f7316161e220d1ae226cccc5b88e2f5920d7dafc1a940ad96ccb84afdcd6b8c347108fefe01538617defcb7fa6521e82b51cce6854791caa5ecc6366e3d47f
║  f3d5780b4e3c70c31f14850aee8573c93d73830a903d20053494e043db42a187d0bfccc5a0d6c0d5506fe905aec2739efaf00b1ffdb47a2d26782c6440bb63a2
║  00e76a1a6f28049029d24965ac58b3fbdd835cf49047ff9a5d68e41a2a6f48c5dfaaeb81ae09f9f7ff67d4120f0d732f4386fd556f866e8255d2cfb79dff0a71
║  e501f724a8fe7a02f1a56e5f8e838a4eda394cf844935fa5c7c0ee9f6f8dd5661fac6460cc929857574d323f67a9a019096c564aa00fb6faf122df29eb188248
║  7747c27e8dab2cf317992843f59e1beebf6b43ff5b1098241695b14df8dd3e867cb910df74a7ba6b77d74ef67cc26df06d15605ff8b58a43218abe47b40a0eee
║  5a55112cb9e07e9f34cb21dc21eed5cad1c8eaac85ca0a78971cbab503dd219dd76d2740af4308653fbe2cedcdaf3b997d92bbee78263d53a5736b272c8fa70e
║  db88ad250da1f97930af91c824292e976ff868a3e5a5f6c6a527c49f60696b54de295c4fff3a915cd01c357e2ab74b2628f8a1532f0ed047f85918b4a0785b43
║  4a5f85da450bf5cc7a55927d097d0aa3c7bfeda8175d229476c736b0986be92c7f639bfa9d438fff9cda63ef279da656fa59c5c5a50e0266f5123d5ff1ae9305
║  fa8c9c88cd6b2ac003c1616915ac5d3c46ac2c0b96d941432abca7cfc2aabeda3828b5382c9ab7e71bee8b5da018d6ac3755593e70e8e3a80097932380d0622c
║  bf0bb9a6f02f38f52da40fdbc7d53aa740d4634031c330ddba8873f54bda0001e698db1d9f4e09efa06580f2670f167bbf570892abe91dee2ad870afdbe1b1ce
║  18e292c0734182d1e55e598da8e2e4cafa48f08a2894456eb8349c8c678eeaab0bda8c43c2fd351469d6b181a9848515d05f7755c1fe878054676ee40ca5107a
║  eff6305d8846c1f51d88fb4bcabfd02e6c602910b34bceac01df2f85ab3231f327b5e9ff514be527fb797aec0aa81948fc63386d5f89092e6bda4dad302fc8cf
║  5a4fcbe13675bf5b534e05c88cee63771c2ac0ac4152cb58b6651f3785cfc8062a09f45c509a68f4af6182113b566b5d58ca4b81ebc2df13d68472cf14d30b28
║  a44aec94406073cfd283e5b28b511a33f3eb8cd28d06b4493ac257b14ea8c4898f4c1a6f8799882111b112cf45a6e56d740518df8587318d467fb799b59165b7
║  9c488de2ba1abd9c52674518f0a5b0d880e6b5000c7d6fb112943f00d8fbfc0bf6e3d2f043e22754173c3de43ad173b126a44dfa3f17912149389df859b56a1c
║  74a621f1c4ace5d6f55f993a0d009c9aeff211d0662ae127dacb52e78194a2148e31bab983ea0bba685ae6f9c2abcbd0f1032b7d32037a477de4ebd7c8ec44e9
║  20f719d2e22b3eb0201a70dbeb1a243ae2403ee7abae41106cf4accfafa58d0a638ff7f6fff0a9afe36cbc0d353b714d6da186f5a0e7b51d457cf09a766cf6e8
║  1ee9fb77aae15a118d1182b04e2443f58882f56c49ba1bdac455e0fad275614f1a4c35feaeaa42fb5ae50d2bb5a9e8b54706219147a232bd8c640ac61333974d
║  fcd2a714739a8e2068dbb3890c6a431b2944aec1edfc5ed6331dcf05f7547f053a46ef4acb6547a428a507665a064c0cdc41929dd41372ba30e6295e1891360b
║  0412efcc511f84893554fa8088bc7cb9be7e0c9143a681b888e59441896314b0918a1bc1f240c0d7389276f3dfb126af159bba87ed4456f8c62d0e9c77b75fb3
║  02b4b550903fc90f218b46d0c27974a85242bd8b094a992deddf59aa94ff6e47bf31a78c6ca900f9eab5beaa67f8f838a6f13361b0e61f423dd1742f0ad47798
║  3838259f69e2343d9c7cc2edde199a1f718c4a87884d00482d98301832b2dd5ce7fdcb048a091c36404a1138315d2f38299d486c90cb2ee0e22e8c79d5c08d22
║  eec1f07003c85c97a6e6858073899727cc477782c7ceb78366ee9eccd6d2cc4b46335da05eba2d8f6aa06cede7ce9790b384326f4fd8c0840ba51a4b62d642b9
║  1a32a72b0cef20f914994a7fa708a5f4d17b443461a6c570304fff95cff7582c23bcc2da470a142732b62a864f59dd57cb89b247690b6a917ec3e0255dd4055c
║  5782515dcbd0761675659345163b94bb9b7ff6143ffb8622219274966e32ac086f31b6054ff17f13df1887865780cac6fe5ea43dcf0dc2890daef36b9c8845b6
║  3b395c9eabf7b1c4cd8279affbec6f133835d034d68e24b889399273b5e0efc944c4c1ecb5288e8ed5f2be67ad2b8a2b8e12c6eb3744154e86a3c10b8b19dd2e
║  d7f4a34d082d0b1699471cd94bef6843faf673d6c505e309de363ffa3a8a0e02bf99a3a5d5065f9c3eae8aa8c25591815cd5e008152830bdb84032141e85f702
║  ba0a9b3092e8296fff2b2ae4f524a86a04c04d5bfbbab22161d35b785c28823d0e4445e4178ee922dc7c6545bc7d38c5778816723425c43c02533e2ce077a23d
║  9bd95b3c6f3d184be3cea6dce1ba061c28ec7f9d1c8c72ef2af4720aef9c6dfdae8c756e2d7d465436429437ed052cd7067608d2931c011921213da26a3efb36
║  b7e7541a8e62951633d81a212a9009e5d75c3195fada618835ee5bfdd0ddb71f880d5ee85edf9bc6de32975aa2ae583718b310e3bf739aaf71795434f68ba205
║  531a9c784e62c01444f51e4f12a9c8f46d3b15962d7c702eff96c20e915f54b8e4133330f04a073c085921dad51c2dd3ba5214f26c9fbc515fa358ca81475b10
║  3edaddc4d019bc44e285507e9a8ebcefeb16c0e3a590868d7b25aee36dc610917eb38979573d8f8347d98afe5ca29a90f52da7e098b5a264bdf73f3cb7fce49d
║  e1a71382baf3b8cbe4e2c66dd9492f4a63a5968ba508f1745c7ebd2ccadec652c8c68ce85f73a4ec43ec687a9200ea9d2262060d87cb3f5deea665ad99be8d8b
║  7cc517855ec0d59a342678c5eb5c52d96d27039c58d424d8708ed108924911dcb594f0f272fac9e8f2354335ec3502638c9e1c151cd774630c71f396b52bb15b
║  f9c17e54438e04a380d75e6311bf20c47b0741658a00d90fe8e5010bc34f24d91f9d17ef1eb02b58ffb68f381e7cc8dca46d28a74ee9974944c9db2be432ee3d
║  becdb8a80f28c5fa3666f300c5c4fdd8db4be6610fc9d5d9ea07a3bf3df3e52c2048621f86541c6a7c5a38806ace5943d0fae93d481129a071a56a2711dedb22
║  7d43f0eceffd3c5dedff250c51bf123eeeee15a5a79dce11fc8d9edd29f3a51b0637ff7585ae293863a3c1b891ad52f9f873ccd318a68bce168f0920891c061e
║  04ca21b5476dad2a01816e1259782106d441e6368f72ca59826b8861bc58298f3334dd62f07c475089714c388f133b0aa44f1887eb7ee064bca71251f7866036
║  a95145f11da0cc96fa93792a4ef9543b1aa0f1ca1d290ef529a37ad1a7a3a1bab07e51d50fb100039982196afc54623477761235e55666b57cbbe62c1391c936
║  ffcc84e6f382aed0095cecb4e0c57dbef77fe4ba3dc73e7d793e6a76f86cb783e1e5084b8ef42fdda61b5243a8f037a520d2092a8a2558e66fbc85130346bb7c
║  16d66ec2bfeba8587fd94bbb6888a4b56df6f5193298f5104c0f35a8f816a28839cef913824cd5fc95f34713fff56d41ae03a1f181048686c0645aaab9e6caf1
║  b59d6eb68dab10c3e12405e2ad556833acb6e0b7e529b5d6fa49ffc25338a225c8529d61fa859883acf464ccb930c7d4cc29bcaa1fd6256728b738262727d780
║  4a2920c323276a21f23f681c795e8f96c440393cf9b387bf3e20406cdbf93b1e27703ff0ba5ca994641504aa98454bbd897674b9ce6edb38ccf175e409c20c27
║  8a1467a8199ab3530605b837c31a4db59664f13b8295eb610a1fc229d45508db15b9880f7cf35573d6082f6aa7193805b712a3951f1ebcd7caf3dfbe85691d19
║  8617866c087f3206bade33297025f8963f17505b388909c720e8812ddf7d9216d9ffe94abd4c506229fb2e680797bd388c450bf6dbcb91ce489e2d4346166cf2
║  e243c8fedfa56eb3fd8d263a6867d44862b9c82d8dc7b5c1549aecf5f3ddae7c809ee678939828573899a15c561b828179dcd509a395608eb01d318e7202fc69
║  e9c5960f4fd2dcdaaef2c4f1f91f20dfdb3a118858993cce6abd44b48b6b680b6d23af5f5f1064dd6f847cdf8fc37619a640908432fa56a2b8112eda5c6ccffc
║  b0b1bb471ec79d8b0116314f6f1f95a02abb5b8e155a88c4f5f05f452b411501db35981d75f654f4b9b132b14f7d5c73ab000ea719fdca8d9d274347de8751d5
║  d6137bf6fa3bb0d60cf20b8ea5d0bafab2e383779066fb8ac902d5f07d62a256586d8db0f653e809991f6d6a9b7622544154053dc6c8e1694cfe87545448cba4
║  4a630e848454c84d8d5775f74645cb959f0c92d55a09c5059e29be4c2d1f78b87b7e0f209f52aa6d2615fbd53ed3673858d6eee1fe421c3a6135ba0317c84cf6
║  9062a7965e3bd8f4868fa805ab6c42ebd9b1f19343537876376fdad3037dc8b5715521c532dfcb00f3ddc8fc913fdee7871350a11e4ce1eb0322b01289801cf1
║  98a0b509d0d0a1f2eb051e99747d09da53d186b0dbab9c5a3d1d448bc936a12b1653af8fa391f8e088d63b23bb58651fb161b875a3b11cec12b7edc191c1e54b
║  b3341751a1a561ae1937079799f4e906bad53fd3fd971937806e25592d2d5d5992566356c9a0693239e6cfb70258b74cb08e03a6073b9757babd578ad789632e
║  0c6eefad96c01428049eb93af1eea73f30f64bbbc80000d4bb5d891877a8cdae6d80e6ca9404dea46573e9046dfb6690c30714a17fb411e2e2dd1e268cf50c92
║  58311e9fe458929e4a479e83cca2bb9a03473d5a84efcf6df5592005ea796abdc087be25acbf37e9f6bbf67396e12e48d486a79d9c23e23e699f376f020a6946
║  cc5b57419b31a6661a2786dcac0ec5c513aac9238e947016c89c45f05b30194138fdf09e8acf07c3cdce4bf98214a701d22c41f6c514afc12cf638ae58f01aec
║  43d867d3a23f5075381321b56630038ea32cc591c87530e85f6d7559dfa83bd965fec1af551274b484085b125818ec5bac33e769cb91a5396803e4fa7383213b
║  73c9341c87c8c279f04d89f9482c1c22e2269a76db3693a2505cc3bb125044b89ac6b3b3669b19422c1d626413a4de6374d8fb1ab93e2cf71358ade3bc5a878c
║  73d06fc439789d29a9ea5b58ddff504d763c2b7452a188ff45c6fdb65780660e56e4a420a97dc1e0a5a6b4a0ed04f21fa4b44cc069991d77d3b4d7afc19a3efc
║  a70e88f7900c4b0f6b76d8e7541ba2ec33c81d6bdb106029b93d933ecebfeb4d02951cc6e6a340b3b4a5d13dcb35032ff5a4df26a016c8f52d0b66df4d63004d
║  b1feb751dd28156e3b760d395a958e0c10d5c912bd9c4b3a05df7fb82e94141375f3258fc63fa4ddfd9a397020047d83fdb971393b8c017c0dcce6a049d1b7a9
║  529da55a389a279865f777713b95b05c1b181b26299e5d3b324a55fd8658e478c5fc55ee53c9d2504f0f9e197ccb6cff6391812527f81bf9fe6a1853e893b40c
║  32230da650d8d902544d8be2c81e4bd1937373de45012c23aa56dd31b0bb4793de460d077f5ba56983bba02c1ea7f8d23444003901c8adc2c488d941d79bc0c9
║  76cb79078273258be3a0ee23cce63d514b0451dd0d8fb1835b00467965a4ceea914e5fe7dc64e9bf7d86d6871a01d9002e9c4be403e8eb728ccf15304ea4aa10
║  3ac4074898d8026c12b36e473a3f280b4ed2b2a0303047254be794b8583f3453daddc97b86855c8890b5893e792f94c460475bc8e9072758e379a0094bb6ed0a
║  a4d3285f0ea192bedf91e142adb380b9226746299d21663b9cbd6cb025a1d9a8995f3a385e006901388b3dbf76e6e8afd7512dd8511523bb2e579ac9152df8a3
║  a07a02cce7cb5d77d8dc44e156f2094c8f5fb8ff40e8817bec45cb52f9b140254667e47b65809e05c9c63384a900fbfd8d66dd729fba0627fd24d4eefccc0e13
║  df0577e1fe9b8dd35931ece34619e695e2715f07f08e35c7ee1b647f5f877b32642b189708ee503c20080c3d0cb1daf0412cf4c766db2321349e4e8c328afd97
║  092d4e516467b1b8d3e30dd5ed1f56cedce0e50888bfd9e3e9eefb3864777e90d1e6162e4d828d949bcce6ec01242a4f7a9bb5d7e4fd0e4486a0cf0000000000
║  00000000000000000000000a0d131b222c363b
╚═══ 1 ═══╝
*)
