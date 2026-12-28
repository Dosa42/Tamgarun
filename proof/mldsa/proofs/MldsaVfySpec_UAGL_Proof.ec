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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  15bf23772cc2e526401553c65a4b236a418f3c0b9edf9ebf91d1565181d63ee49f232bd3f80b0349282f9bbd73a5f95658a04bd891a4e67ecbb1cf4fa6e5e106
║
║  8127a41c2707a47d06cb41439d1fa4f10f287a838b03a2edbc371fce3aaa90243ebc76a7fd521a79d2eb3e1f8468f0b10f14cb082909cae4aaba4bd638cc6395
║  8f3d86c4b7aca44bc7c68aaf3f13cddb61612aa7df52ea6c74c741b47dd04dfb4d7974d082e712aa7c2d3379dacaba506c6460f9ed3d589cf977c9f4e7dbc231
║  619a822e8249bc6e176751f58b484aa9c37c663990ffbd070e06c819a6486444d00ac4b9773034cbd00f3952d7a2c2a9f6c25e356bb90810eeed0462e7a70559
║  453fe06084e9b8cb54ff86480ad1e01ca747f298e58f982cc8e20140a53fd8da8f8c6d60d35da82050cacd603368c3187f301c633411589f9363e95712355eac
║  2c21b1771f3dc3efea1df3ec6ffa199d753688e2461c955d628d7c08f867c38dc4b48eb4dc777ec6ff1648931577ef060201fb43304c28e6443f37135718cadd
║  b44d00dd60478b17ba8a40c638caa8c3aafe2f4b33e0723301aa80324169d4d5b277f687f77a9be1f041bd377b06ed52a67bae32966ac3c0f1591a5fa006c019
║  0e0d5d88975256ee9842190c4d44f06a13e0c5a0f76a9c11f8d85786f0328f83c933104cca090f985d09f50c1420fc670c9ec219980b5d132d47d87a238c75a2
║  5cd464eb790b5140132bb4bbffe2999e2b00f1bfd2be3ab6bc6271955b5702c89a97239b696b67e2058e81dcf82b2268d434d304330498311d77e3f564aa1496
║  b3b5efd06ec056ec82d27ecd22f5aca11df121d73320b71efef2d14bbc56b27e206c5bdfe05b0f8341a8ce1f22a1ff8fd926931b406ab045db02d356f099b32e
║  2cf73fffdc40f9d3b12a35c8dac136e1f5d92f34e62ab5b4f19359a2331b0d87150ab3b07dd0957470486f8ff772e68ce9ae3e30c85c2cde7cf092ba6b4e64c7
║  3248a60da9656ce4ba028a46d76f6810e0a2a7201fe101d541fdc71ef53e7d36637a138a2bf85d84ff7e3d16233f144828eca994ab792d7a27af42d047cca4fb
║  ba2414980c8215efd505b9575da3c500d42c168fa85c78bde1d19ab85b4da2f3c0bc0dfbbf67b6f71652c89b93e38c826e094daac9a0319f301c6f027e5849bf
║  3ca3497b4cf976e57d0198b24e96d7cb77d1147a8f1d693b6a771822b2ff73b06933bc693b0a359a047e015bd071d7fb43567fbc534479831987612126e7c45d
║  17148b7d87c8f44e24ed3b2807bfc1e7b60f6af7819f7ccbc23a223212317f48defc6839a1cd7a4a45ecdf141964846a2f712e59d2205ce22fb3fe4ec6dedd76
║  140695ec4f2ad70d200ff2d799fe305a4f48a01b73129dec121ac6d34a886a30a4b7912622bc13b20cbb02283b6cccbba39d1b3f45984620ad35d90d12b048eb
║  455a4458bb344d2e0145c9d482eb723b267e782e7a0560b6589d0ec5767a8bb50063c599aef9d841e1b79b65fd19f94de5dcc31d3856b1a55b73a4e9d73044e7
║  2ae09deb9ac53a0389a96802b7ba15119dd10096eae29638828e8a5963c81620df39eb873e41f5530a1cc7799c5e5a78acc1419cbddf5167a6102884c1138110
║  6d5ebc0bf442c766a6a9f43c4a7fa074486c962206d3827048bc0c9e46724e8444ee1cd0aac80281c0bcdcfa4057a18ff91cf6655653cb8472a8b49d73ea38f3
║  eba4aef06f050e7d593b1cddaf9dd30a258cf450fcea4dadf0be803b889d70f2d56fb7e24d77d74d8d9beff1e856a7c8117073ee525bfa2578ffe1e641350a6f
║  a876c4b6ef90dacad6afe3b78f14bc027c8ff5e5c5a94d551e93ff70e26aff1af6f5ac56e8695de4d08e4ab273d609e9d6f73538edeee72c32c84ee86e24adf3
║  7a8c06e9473d75157cba7b7c5ab519ecb9b19ac40eee816ec4e53c2500aaa11b883e69b17c11c4e768a2b40d1abd9b1ac53631d6bda7dc77fe68f848dd3953e9
║  1b83d43c6b1209848d1ff0588c3cef60f5a8983d2a692dc3b5a2f6028cb2fe9bd893e964e081c659524b5915093f1f2e793ace122ea3073975f591a2b7484ed0
║  06bbe6045d13016296b20b53132af1b3bbc6c6b572d4665885320c41547332b071f84e8752f7d08fd9e5904d3059fd0beca3e4b47f76cf42a0501fc384b0c883
║  81b38aa4f196ba1d5752178c891b9ceade49f665e893716176d2645b802c1785067729ec23396b11f555b83954384d3160557e4f97cc58ce02c7f7c2ae4b8e3b
║  a3826b1646e2b3d99b7b46e8c3d4a5724789cd33b1258245ee50c00e651aa847fa1fcdba9d8d64d566f7190a7fa3707dd434455dcc65d80f81c68ecbbf4b1f5d
║  5a3e5de455e0a404ecc45f96b17c17c7e878e703d5ab823b2234c6a6dbc9d3ff38356a362a7cbed60f33f3599ec218b151019937384db0da299afff282cb6ff4
║  d618a87dd39de1f06929dc199a7394130a6ffc508b4cecb7e99566908f2113d67eea1c38ce7b629c96ea6bc232d8bba5aa49b815f75a0e0c8a5e7108e9b92295
║  7948eb2d3d414329016662ebf81261841cda4c33c983b4fcbaea8f832d71380b5e0747ea8b58f2bb94b9b1805f06ed65308270da84a512f1f902209c78b6a3a5
║  3a25fdc73233d95cbb74a539a126933680cfe9dd5712de168d538ea297d93ee9a99937920c92ab05a439650a8923cd930f1f3898b321e605d46eb0845e03afd2
║  32fccafa09c410caad8ae046ef55cbfdb288983c60d5d3787763ef14db6963b7780e71e6a860baa7568d72cb316b5574f94cfce33d2db098662057d34a67f386
║  92a11e708674ca8ffc03259dec12b709deca528cd8ad8011c2d9ad6d43018a712687aa49b3a9d14838fcc5f4b57b954359203baec5b78da7162f5795efd223ad
║  310fd151000f8dcdc1b2a43e55741ebe0ad5a0ac1a1e7ed70670655bc61b206e35e4b36bdead8bd954a64b4a204062cad56ecf476e47ba4333d5b812bb67b294
║  11347226db06f8cd392f519c4123a20117a54b019ad21f8f2a922fee317fb9f5143517c01758498b75fc6c7946fa8f96f4385faa0fd1571d54ee0fc7c05b87eb
║  e88b9b6a0b0d2ea9e7ab3fbb15999148ebee20a9b49428fbe2709c17d7f64134343e261d5df7698e84d54a6dceb03171fbb279007dd4c17d3488987501b12fe3
║  a315d93a02d2f4073853947e9ee0b68b0790e21c17477eaa278c992d593bb15cdc1c5e6e04b241ecc263c941282167aca6b33ebaf2244f1880452ea6b978d85d
║  3266da387aee6c6e042d4d594217ad8ac8f3bb77284dde359deb395ac440dd6064549942c18fb41d551acbf186e45920e231baa9a9e5f8cccd53335fafd35475
║  d8521803d5e75f476a59a453a7936d382491ad504294206b25e9a0577f264c409402e85b6cf48bbe8b8292149a47635131298f3a9844a3c5557696c1516ac335
║  ac9c6bdb1681b533dc92c5db05534f8263025bd245f4eb932fec2bfe593b8c76847fb88ae87b6481afcf4c1426aada279434d61eb72645ca476996c2e3bcdc16
║  c73979ee1690bd07d16bb5ccc08498e6ab1200637793009b7e533bcc1f9dd3deffe54f4c7e7cee2019cdb479cb89f33f9375d21851d8a54820028bb42916e9db
║  feff70df686bea8833608c7e48d63733a86160cb4a5fe780d8dff3e8b3be73c2e568dda7b886edc16e71383c4be5fc24377db9eb5b8fb14cc02848c9bde144cb
║  eb0992c666853c6e85f4ec95731ea0bc2598233bc19635b11dca0be64429cc57cf852d8eddf4bc4bb87c7e7563e17fc7cf32416b1e1398d0479ee3a252f6d4a1
║  7ad4c0a586b5f440e66f47332a2acef0d50dd5aace443be1bae8a5bc989dd49747784d19c2a6b1cffbe24ce0ec72274a1a2cac7e17812b136ad2f3ef36705200
║  87b5db8046a398775aa01c815d650665ecf1b41cc2406958bbd594f25fa5004cd712298a6d39dacdeaebf41c1e5733e2870845185ee859767e4335af6ab6b5cc
║  8730c78c3a63321a33dfa4c1b911871bfd2b63f58d6a32371a34f34d944d054ad2be7e316f6e0a83344ec0b8be38e30ce5661399180b00ba3bc7005acf6b4b0f
║  c812d1efdd51cc2cfce0c12597e2bdc50e9d40d00ae1484dfad532bd252a6fb9096e34c68c3a322f477464f63255ae90fe316239287d7e99568cafc31f70f082
║  2a0149377d0b4b241fb1554d21ecf30ab61694a9ae02be94c946ad7fd1dde65a35cad38aa66fa193a979b8deaf36a53b48a902bb26aea3445f61744b658430dc
║  ac80024dbbaa7782153b9c00ad8764561e97340a0a037020e9db5771340b821afc73493ba832d67228c70cb65321cbcc3d4f590c67617d688f198f7fc58add8d
║  e3daa24c7a5262f6e6dd116ff6e81170832bd15d585895c2131b6affddc59713256dd921ccd1b559c72dc8c67203d1f3366ef351b7eab78df2914313df5f8893
║  9b331d4cfaa3cc7f7e7dc7f16a058d794c6bdc1574c5a1fdac1fbcf54eb8b68a3094319944ae441e85bd82e24633580b53d6a1175a07ace4656ffb67d015fa30
║  1c7baa8b9a19ac2886600359d997bb18b21b5f6df2c27df93c5921946d4d15789149024497fc85b20e0cb739124819bdec34f2177ba9cfc0c5cb167acd054878
║  b4cacef8d68c10b9018edc3a4797164ca0cfe8c99a2cb0a2df6fbc49bc722e6a31e96fe56247411325f31ba27302e66146f8198f27cac90390e57d425cbc09e5
║  ee1874e5fa12bfef52aa5c0d532bd1cccff6e7061d56b60090fdb3def2474b161e266189c9e3af8c2c1a452b520c9e1d6018d6fe6f0d8d3f3f91c3e52261e72c
║  2f63a1ffdb83d07c21c98beedb5e17873aeb90d2f321f83afa6d9ef9a236e7b951b21e97327995b4ddca76b1503638f1613c62f1c566860e15af9aacba48e72c
║  ef88339023902797f0673ee26ed0c67e1e6b9212b18d276d234027de79be0f1521b3fd338beb46434c0bba9bd626c3941f0e3d2fde4864fa0333c9956de8fa34
║  29631d5e0fb702049ffbd415e285d5244f0135cbb056f6c764cc11759f43c47271c0e7dcc4c1864a3e8e596f8ec8588c2a209f39de7115b05e34f408471c4ff4
║  64b29ae95c234599b2abd06122a6b6494c3bb8125b4a305c459abfa35def4932a16728bf68d9b19c3b23950cc015a04ac70a8d8cb8435813e3a4c1cb8e2cbc45
║  d83d1a61863e796030041d4d767b273412c4a62fd5d04d52111ff60f31fd8ac6f84888fe382cccbeed2802acb76e2c164366e32001868723feedb08012cd754d
║  9950c743ebc07baf6bd679aad985e87f1f1542be2fd0133bb6cd26f3558b5d518f0882b21d02ed119941f088c9257195273966be9f1688b14a3fb6481f790ddb
║  e3ac438e41bf1d27c68ddcb2faf689538d1ec477d995e11953873a81732ec6bb4ca140cf1ee8e339e6d992e20a374c4a63ea769d1edd4b6e34aff1ffb98487b1
║  2a07d279a47e8d476c4e41a92ba3789f6a17d1aa002cb0d38d2336a3db7475dac6d594d042022d52ecb5a5476704efebcf2aa841f9ead1c746a532c56b224668
║  b8f844d1975e00c7c2e6bea3124a4d11a633fe619172e4f88932b86950eac00ceccc5721d949c3ec6a6d363ad6fc294087f0f9e0dd4ec309b6ecdfc855e4b275
║  9735e9a9e7aa3ef5c9acc70ec9ae589d0d57cd442bec38c654627c44230f57d7f54d8af6100f14a64ab90cf995651ebee3b7289ac75381c5e8ebf910bab8b1ab
║  eb837170a13cbf1a81fbc2e67fa1c99dd5c11bdc119eed4b289cb93a5cc30d27dbc37a91a32ba93b2477b7584cbbfb7f3ff5dcd7e370975ea3c2876c4b1e08db
║  b4e9a9dc53b4c54dde6bdc30a8d41a9adbad254b0da33dc389ee3c8f6b9d44e43a6b22b34572dab112c0f66d8b77232115e4d11934a840e33fe567130554ded5
║  20e8947ff5d2dac3b4d71f73a4438f90142b0b4a6bfc366fc6e0bda053c863dceccdf85f08775b898d906c2d73e03547584164b54157e33225455cce96faf7ba
║  389c047d12c97343e5ca606cf803188f2a8321ae05088f261d4beb037dcb14c1543f7b6741538d07bb1a63fe82a61ccf8e299fae36e17bc66ada53def04c7b10
║  fddff4a684b09c59272469c90be5ec74f201f1b5b93a1335e37240665ce07b66d849be91240bb20d3cee4047a2f755b03003832e79ee914ae887fe0032546d44
║  6457a2509424c2b80349eed13c24b02310708f61d8938fb756d4a5046dc3a1415d07b25b868e0d482b8208f59f61c83b54618b56d3cd18ab5b69d5faeb388b15
║  396fa9e380a83d52815793bd4a6c544fcf73826970f60c7c514659deb2e9da8c844f625929cc837e62160d0f7ba5224a5d105b7c4397268c6181c5f18e8a6f6b
║  79d58cdd2faec2ce0182ed65490003e4ac9dd2a38524e787048bb767f9c3f2e7270f11f4885ceb9ccfc16cfff93f371dc9725dd8e4d93740c2d2e74bfa0c84fd
║  7666c16a86946e111124e12468a948f52ecdb412409405f1132015990e0c15b587cdac1ba5eb219f14cb9b76620d3b705376e3f249532c505c8d85d6d6d3e995
║  070a40585fb3c3e2021a1e27444e5d768fa0c8da1241b9c0d40005596d7377a8aac1cee9091b48bac2cfe21e5963aab50c24273f7c859ca8bfd9dbec6a7680c3
║  c5e2000000000000000000081419242b303c42
╚═══ 1 ═══╝
*)
