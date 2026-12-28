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
