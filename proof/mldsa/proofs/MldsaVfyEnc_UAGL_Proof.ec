(*
UAGL ─ MldsaVfyEnc_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* sigDecode inverts sigEncode (FIPS 204, Algorithms 26 and 27).

   cn         the number of ones in the rows before i and in j places of row i
   hinv       the state of HintBitPack after j places of row i
   hbp_ok     HintBitUnpack accepts the packed hint and returns it
   sgDE_*     sigDecode (sigEncode (c~, z, h)) = (c~, z, h)                    *)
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
require import MldsaSignW_UAGL_Proof MldsaVfySpec_UAGL_Proof.
(*---*) import StdBigop.Bigint.

(* ------------------------------------------------------------------------- *)
(* HintBitUnpack inverts HintBitPack                                          *)

(* the number of ones in the rows before i and in the first j places of row i *)
op cn (B : int -> int -> bool) (i j : int) : int =
  BIA.bigi predT (fun i' => count (B i') (iota_ 0 256)) 0 i + count (B i) (iota_ 0 j).

lemma cn_j B i j : 0 <= j => cn B i (j + 1) = cn B i j + b2i (B i j).
proof. by move=> hj; rewrite /cn iotaSr // -cats1 count_cat /=; ring. qed.

lemma cn_i B i : 0 <= i => cn B i 256 = cn B (i + 1) 0.
proof. by move=> hi; rewrite /cn (iota0 0 0) //= BIA.big_int_recr //= /predT. qed.

lemma cn_00 B : cn B 0 0 = 0.
proof. by rewrite /cn (iota0 0 0) //= BIA.big_geq. qed.

lemma cn_le_j B i j j' : 0 <= j <= j' => cn B i j <= cn B i j'.
proof.
move=> [h0 h1]; rewrite /cn (_ : j' = j + (j' - j)) 1:/# iota_add 1,2:/# count_cat.
by have := count_ge0 (B i) (iota_ (0 + j) (j' - j)); smt().
qed.

lemma cn_le_i B i i' : 0 <= i <= i' => cn B i 0 <= cn B i' 0.
proof.
move=> [h0 h1]; have : 0 <= i' - i by smt().
have {2}-> : i' = i + (i' - i) by ring.
elim: (i' - i) => [| d hd ih]; first by rewrite addz0.
by rewrite addzA -cn_i 1:/#; have := cn_le_j B (i + d) 0 256 _; smt().
qed.

lemma byt_put l n (x t : int) : 0 <= n < size l => 0 <= x < 256 =>
    byt (put l n (W8.of_int x)) t = if t = n then x else byt l t.
proof.
move=> hn hx; rewrite /byt nth_put // (eq_sym n t); case: (t = n) => _ //.
by rewrite W8.of_uintK /= pmod_small.
qed.

(* the state after j places of row i                                          *)
op hinv (B : int -> int -> bool) (k w : int) (s : W8.t list * int) (i j : int) : bool =
  size s.`1 = k + w /\ s.`2 = cn B i j /\
  (forall i', 0 <= i' < i => byt s.`1 (w + i') = cn B (i' + 1) 0) /\
  (forall i' t, 0 <= i' < i => cn B i' 0 < t < cn B (i' + 1) 0 => byt s.`1 (t - 1) < byt s.`1 t) /\
  (forall i' j', 0 <= i' < i => 0 <= j' < 256 => (B i' j' <=> exists t, cn B i' 0 <= t < cn B (i' + 1) 0 /\
      byt s.`1 t = j')) /\
  (forall t, cn B i 0 < t < cn B i j => byt s.`1 (t - 1) < byt s.`1 t) /\
  (forall t, cn B i 0 <= t < cn B i j => byt s.`1 t < j) /\
  (forall j', 0 <= j' < j => (B i j' <=> exists t, cn B i 0 <= t < cn B i j /\ byt s.`1 t = j')) /\
  (forall t, cn B i j <= t < w => byt s.`1 t = 0).

lemma hinv_j B k w s i j : 0 < k => 0 <= w < 256 => cn B k 0 <= w => 0 <= i < k => 0 <= j < 256 =>
  hinv B k w s i j => hinv B k w (hbi B i s j) i (j + 1).
proof.
case: s => l n hk hw hB hi hj; rewrite /hinv /= => [#] h1 h2 h3 h4 h5 h6 h7 h8 h9.
have c0 := cn_le_j B i 0 j _; first by smt().
have c1 := cn_le_j B i (j + 1) 256 _; first by smt().
have c2 := cn_le_i B (i + 1) k _; first by smt().
have c3 := cn_i B i _; first by smt().
have c4 := cn_j B i j _; first by smt().
have c5 := cn_00 B; have c6 := cn_le_i B 0 i _; first by smt().
have c7 : forall i', 0 <= i' < i => cn B (i' + 1) 0 <= cn B i 0 by move=> i' hi'; apply cn_le_i; smt().
rewrite /hbi /=; case: (B i j) => hb; last first.
+ move: c4; rewrite hb /b2i /= => c4; rewrite c4 /=; do 5! (split => //).
  split; first by apply h6.
  split; first by move=> t ht; have := h7 t ht; smt().
  split; last by apply h9.
  move=> j' hj'; case: (j' = j) => [-> | hne]; last by apply h8; smt().
  by rewrite hb /=; apply/negP => -[t [ht he]]; have := h7 t ht; smt().
move: c4; rewrite hb /b2i /= => c4; have hn : n < w by smt().
have hp : forall t, byt (put l n (W8.of_int j)) t = if t = n then j else byt l t.
+ by move=> t; apply byt_put; smt().
split; first by rewrite size_put.
split; first by smt().
split; first by move=> i' hi'; rewrite hp ifF 1:/# h3.
split; first by move=> i' t hi' ht; have := c7 i' hi'; rewrite !hp => ?; rewrite !ifF 1,2:/#; apply (h4 i').
split.
+ move=> i' j' hi' hj'; rewrite (h5 i' j' hi' hj'); have hc := c7 i' hi'.
  by split => -[t [ht he]]; exists t; split => //; move: he; rewrite hp ifF 1:/#.
split.
+ move=> t ht; rewrite !hp (ifF (t - 1 = n)) 1:/#; case: (t = n) => [-> | hne]; last by apply h6; smt().
  by apply h7; smt().
split; first by move=> t ht; rewrite hp; case: (t = n) => hne; [smt() | have := h7 t _; smt()].
split; last by move=> t ht; rewrite hp ifF 1:/# h9 /#.
move=> j' hj'; case: (j' = j) => [-> | hne].
+ by rewrite hb /=; exists n; rewrite hp /= /#.
rewrite h8 1:/#; split => -[t [ht he]]; exists t; first by rewrite hp ifF; smt().
move: he; rewrite hp; case: (t = n) => hh he; first by smt().
by smt().
qed.

lemma hinv_row B k w s i : 0 < k => 0 <= w < 256 => cn B k 0 <= w => 0 <= i < k =>
  hinv B k w s i 0 => hinv B k w (hbo w B s i) (i + 1) 0.
proof.
move=> hk hw hB hi h0.
have : forall j, 0 <= j => j <= 256 => hinv B k w (foldl (hbi B i) s (iota_ 0 j)) i j.
+ elim => [| j hj ih] hj'; first by rewrite iota0.
  by rewrite foldl_S //; apply hinv_j => //; smt().
move=> /(_ 256 _ _) //; rewrite /hbo; case: (foldl (hbi B i) s (iota_ 0 256)) => l n.
rewrite /hinv /= => [#] h1 h2 h3 h4 h5 h6 h7 h8 h9.
have c3 := cn_i B i _; first by smt().
have c2 := cn_le_i B (i + 1) k _; first by smt().
have c5 := cn_00 B; have c6 := cn_le_i B 0 i _; first by smt().
have c8 := cn_le_j B i 0 256 _; first by done.
have c7 : forall i', 0 <= i' < i => cn B (i' + 1) 0 <= cn B i 0 by move=> i' hi'; apply cn_le_i; smt().
have hp : forall t, byt (put l (w + i) (W8.of_int n)) t = if t = w + i then n else byt l t.
+ by move=> t; apply byt_put; smt().
split; first by rewrite size_put.
split; first by rewrite h2 c3.
split.
+ move=> i' hi'; rewrite hp; case: (i' = i) => [-> | hne]; first by rewrite /= h2 c3.
  by rewrite ifF 1:/#; apply h3; smt().
split.
+ move=> i' t hi' ht; case: (i' = i) => [e | hne].
  + by rewrite !hp !ifF 1,2:/#; apply h6; smt().
  by have := c7 i' _; [smt() | move=> ?; rewrite !hp !ifF 1,2:/#; apply (h4 i'); smt()].
split.
+ move=> i' j' hi' hj'; case: (i' = i) => [-> | hne].
  + by rewrite -c3 (h8 j') 1:/#; split => -[t [ht he]]; exists t; split => //; move: he; rewrite hp ifF 1:/#.
  by have hc := c7 i' _; [smt() | rewrite (h5 i' j') 1,2:/#; split => -[t [ht he]]; exists t; split =>
      //; move: he; rewrite hp ifF 1:/#].
split; first by smt().
split; first by smt().
split; first by smt().
by move=> t ht; rewrite hp ifF 1:/#; apply h9; smt().
qed.

lemma hbp_inv B k w : 0 < k => 0 <= w < 256 => cn B k 0 <= w =>
  hinv B k w (foldl (hbo w B) (mkseq (fun _ => W8.zero) (k + w), 0) (iota_ 0 k)) k 0.
proof.
move=> hk hw hB; have : forall i, 0 <= i => i <= k => hinv B k w (foldl (hbo w B) (mkseq (fun _ =>
    W8.zero) (k + w), 0) (iota_ 0 i)) i 0.
+ elim => [_ | i hi ih hi']; last by rewrite foldl_S //; apply hinv_row => //; smt().
  rewrite (iota0 0 0) //= /hinv /= cn_00 size_mkseq; do 7! (split; first by smt()).
  split; first by smt().
  by move=> t ht; rewrite /byt nth_mkseq 1:/#.
by move=> /(_ k _ _) //; smt().
qed.

(* the packed hint passes the tests and gives the ones back                   *)
lemma hbp_ok B k w : 0 < k => 0 <= w < 256 => cn B k 0 <= w =>
  size (hbp k w B) = k + w /\ hok k w (hbp k w B) /\ forall i, 0 <= i < k =>
      hrow w (hbp k w B) i = Array256.init (fun j => if B i j then Zq.one else Zq.zero).
proof.
move=> hk hw hB; have := hbp_inv B k w hk hw hB; rewrite /hbp; case: (foldl _ _ _) => y n; rewrite /hinv /= =>
    [#] h1 h2 h3 h4 h5 _ _ _ h9.
have hc : forall i, 0 <= i <= k => hcn w y (i - 1) = cn B i 0.
+ move=> i hi; case: (i = 0) => [-> | hne]; first by rewrite /hcn /= cn_00.
  by rewrite hcn_0 1:/# h3 1:/#.
have hc' : forall i, 0 <= i < k => hcn w y i = cn B (i + 1) 0 by move=> i hi; rewrite -(hc (i + 1)) /#.
split; first by apply h1.
split.
+ rewrite /hok; split => [i hi | t ht]; last by apply h9; rewrite -hc /#.
  rewrite /hrok hc 1:/# hc' //; split; last by move=> t ht; apply (h4 i).
  by split => [| _]; [apply cn_le_i => /# | have := cn_le_i B (i + 1) k _; smt()].
move=> i hi; rewrite /hrow /hpr hc 1:/# hc' //; apply Array256.ext_eq => j hj; rewrite !Array256.initiE //=.
by rewrite (h5 i j hi hj).
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

lemma cnE_87 (h : MLDSA87.PolyKVec.polykvec) :
  (forall i j, 0 <= i < 8 => 0 <= j < 256 => (kv_87 h i).[j] = Zq.zero \/ (kv_87 h i).[j] = Zq.one) =>
  cn (fun i j => (kv_87 h i).[j] = Zq.one) 8 0 = vweight 8 (kv_87 h).
proof.
move=> hb; rewrite /cn (iota0 0 0) //= /vweight /weight; apply BIA.eq_big_int => i hi /=; apply eq_in_count =>
    j /mem_iota hj /=.
by case: (hb i j hi _) => [/# | -> | ->] //; smt(ZModpRing.oner_neq0).
qed.

lemma hbuE_87 (h : MLDSA87.PolyKVec.polykvec) :
  (forall i j, 0 <= i < 8 => 0 <= j < 256 => (kv_87 h i).[j] = Zq.zero \/ (kv_87 h i).[j] = Zq.one) =>
  vweight 8 (kv_87 h) <= 75 => hbu_87 (hbp 8 75 (fun i j => (kv_87 h i).[j] = Zq.one)) = Some h.
proof.
move=> hb hw; pose B := fun i j => (kv_87 h i).[j] = Zq.one.
have hc : cn B 8 0 <= 75 by rewrite /B cnE_87.
have [_ [h1 h2]] := hbp_ok B 8 75 _ _ hc => //.
rewrite /hbu_87 h1 /=; apply MLDSA87.KArray.ext_eq => i hi; rewrite MLDSA87.KArray.initiE // h2 //.
apply Array256.ext_eq => j hj; rewrite Array256.initiE //= /B /=.
by case: (hb i j hi hj) => ->; smt(ZModpRing.oner_neq0).
qed.

lemma sgDE_87 ct (z : MLDSA87.PolyLVec.polylvec) (h : MLDSA87.PolyKVec.polykvec) :
  (forall i j, 0 <= i < 7 => 0 <= j < 256 => -524287 <= crepr (lv_87 z i).[j] <= 524288) =>
  (forall i j, 0 <= i < 8 => 0 <= j < 256 => (kv_87 h i).[j] = Zq.zero \/ (kv_87 h i).[j] = Zq.one) =>
  vweight 8 (kv_87 h) <= 75 =>
  hc_87 (sgE_87 ct z h) = ct /\ hz_87 (sgE_87 ct z h) = z /\ hh_87 (sgE_87 ct z h) = Some h.
proof.
move=> hz hb hw; pose F := fun i => MLDSA87.BitPack (lv_87 z i) (Params87.gamma1 - 1) Params87.gamma1.
have sF : forall i, size (F i) = 640 by move=> i; rewrite /F MLDSA87.size_BitPack.
have sZ : forall n, 0 <= n => size (flatten (mkseq F n)) = 640 * n.
+ by elim => [| n hn ih]; [rewrite mkseq0 | rewrite mkseqS // -cats1 flatten_cat flatten_seq1 size_cat ih sF; ring].
have sH : size (hbp 8 75 (fun i j => (kv_87 h i).[j] = Zq.one)) = 83.
+ by have [-> _] := hbp_ok (fun i j => (kv_87 h i).[j] = Zq.one) 8 75 _ _ _ => //; rewrite cnE_87.
have sC : size (MLDSA87.BytesCT.to_list ct) = 64 by rewrite MLDSA87.BytesCT.size_to_list.
have e : MLDSA87.BytesSig.to_list (sgE_87 ct z h) =
  MLDSA87.BytesCT.to_list ct ++ flatten (mkseq F 7) ++ hbp 8 75 (fun i j => (kv_87 h i).[j] = Zq.one).
+ by rewrite /sgE_87 MLDSA87.BytesSig.of_listK // !size_cat sH sC sZ.
split.
+ apply MLDSA87.BytesCT.ext_eq => i hi; rewrite /hc_87 MLDSA87.BytesCT.initiE 1:/# /=.
  rewrite -MLDSA87.BytesSig.get_to_list e -catA nth_cat sC ifT 1:/#.
  by rewrite MLDSA87.BytesCT.get_to_list.
split; last first.
+ rewrite /hh_87 e drop_size_cat; first by rewrite size_cat sC sZ.
  by rewrite take_oversize 1:sH // hbuE_87.
apply MLDSA87.LArray.ext_eq => i hi; rewrite /hz_87 MLDSA87.LArray.initiE //=.
have -> : take 640 (drop (64 + 640 * i) (MLDSA87.BytesSig.to_list (sgE_87 ct z h))) = F i.
+ by rewrite e /mkseq (slice F (iota_ 0 7)) ?size_iota // nth_iota.
have g1 : Params87.gamma1 = 524288 by rewrite /Params87.gamma1 (_ : Params87.gamma1_log = 19) // (_ : 2 ^ 19 = 524288).
by rewrite /F g1 MLDSA87.BitPackK // => j hj; have := hz i j hi hj; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

lemma cnE_65 (h : MLDSA65.PolyKVec.polykvec) :
  (forall i j, 0 <= i < 6 => 0 <= j < 256 => (kv_65 h i).[j] = Zq.zero \/ (kv_65 h i).[j] = Zq.one) =>
  cn (fun i j => (kv_65 h i).[j] = Zq.one) 6 0 = vweight 6 (kv_65 h).
proof.
move=> hb; rewrite /cn (iota0 0 0) //= /vweight /weight; apply BIA.eq_big_int => i hi /=; apply eq_in_count =>
    j /mem_iota hj /=.
by case: (hb i j hi _) => [/# | -> | ->] //; smt(ZModpRing.oner_neq0).
qed.

lemma hbuE_65 (h : MLDSA65.PolyKVec.polykvec) :
  (forall i j, 0 <= i < 6 => 0 <= j < 256 => (kv_65 h i).[j] = Zq.zero \/ (kv_65 h i).[j] = Zq.one) =>
  vweight 6 (kv_65 h) <= 55 => hbu_65 (hbp 6 55 (fun i j => (kv_65 h i).[j] = Zq.one)) = Some h.
proof.
move=> hb hw; pose B := fun i j => (kv_65 h i).[j] = Zq.one.
have hc : cn B 6 0 <= 55 by rewrite /B cnE_65.
have [_ [h1 h2]] := hbp_ok B 6 55 _ _ hc => //.
rewrite /hbu_65 h1 /=; apply MLDSA65.KArray.ext_eq => i hi; rewrite MLDSA65.KArray.initiE // h2 //.
apply Array256.ext_eq => j hj; rewrite Array256.initiE //= /B /=.
by case: (hb i j hi hj) => ->; smt(ZModpRing.oner_neq0).
qed.

lemma sgDE_65 ct (z : MLDSA65.PolyLVec.polylvec) (h : MLDSA65.PolyKVec.polykvec) :
  (forall i j, 0 <= i < 5 => 0 <= j < 256 => -524287 <= crepr (lv_65 z i).[j] <= 524288) =>
  (forall i j, 0 <= i < 6 => 0 <= j < 256 => (kv_65 h i).[j] = Zq.zero \/ (kv_65 h i).[j] = Zq.one) =>
  vweight 6 (kv_65 h) <= 55 =>
  hc_65 (sgE_65 ct z h) = ct /\ hz_65 (sgE_65 ct z h) = z /\ hh_65 (sgE_65 ct z h) = Some h.
proof.
move=> hz hb hw; pose F := fun i => MLDSA65.BitPack (lv_65 z i) (Params65.gamma1 - 1) Params65.gamma1.
have sF : forall i, size (F i) = 640 by move=> i; rewrite /F MLDSA65.size_BitPack.
have sZ : forall n, 0 <= n => size (flatten (mkseq F n)) = 640 * n.
+ by elim => [| n hn ih]; [rewrite mkseq0 | rewrite mkseqS // -cats1 flatten_cat flatten_seq1 size_cat ih sF; ring].
have sH : size (hbp 6 55 (fun i j => (kv_65 h i).[j] = Zq.one)) = 61.
+ by have [-> _] := hbp_ok (fun i j => (kv_65 h i).[j] = Zq.one) 6 55 _ _ _ => //; rewrite cnE_65.
have sC : size (MLDSA65.BytesCT.to_list ct) = 48 by rewrite MLDSA65.BytesCT.size_to_list.
have e : MLDSA65.BytesSig.to_list (sgE_65 ct z h) =
  MLDSA65.BytesCT.to_list ct ++ flatten (mkseq F 5) ++ hbp 6 55 (fun i j => (kv_65 h i).[j] = Zq.one).
+ by rewrite /sgE_65 MLDSA65.BytesSig.of_listK // !size_cat sH sC sZ.
split.
+ apply MLDSA65.BytesCT.ext_eq => i hi; rewrite /hc_65 MLDSA65.BytesCT.initiE 1:/# /=.
  rewrite -MLDSA65.BytesSig.get_to_list e -catA nth_cat sC ifT 1:/#.
  by rewrite MLDSA65.BytesCT.get_to_list.
split; last first.
+ rewrite /hh_65 e drop_size_cat; first by rewrite size_cat sC sZ.
  by rewrite take_oversize 1:sH // hbuE_65.
apply MLDSA65.LArray.ext_eq => i hi; rewrite /hz_65 MLDSA65.LArray.initiE //=.
have -> : take 640 (drop (48 + 640 * i) (MLDSA65.BytesSig.to_list (sgE_65 ct z h))) = F i.
+ by rewrite e /mkseq (slice F (iota_ 0 5)) ?size_iota // nth_iota.
have g1 : Params65.gamma1 = 524288 by rewrite /Params65.gamma1 (_ : Params65.gamma1_log = 19) // (_ : 2 ^ 19 = 524288).
by rewrite /F g1 MLDSA65.BitPackK // => j hj; have := hz i j hi hj; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaVfyEnc_UAGL_Proof.ec ◇
║  kapsam ─ 16310 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0128f475c503c074d44db8b80e4f3036fb5cd90bc52d5627f47567193d090c5b2d48eb96c6e7f7e502c7e49486365e1fbad403cb96bd0ffed6b3759ecb6a2509
║
║  0bb445922bc250c538b545b4e17f34fa6cd510cdc66bd8cb7c608d954dfeef4b4f0aebce64060faba01db12be343f9fd1909ee0d174c9e895f3bb9b2d3de5cc0
║  d4cc9449f70c799aeb00aab28a86b751e4aaad2c8c59babfd430f6af976558509a782195d67297494ee54b6d1f07a06cbf32c1016aa6406dd3dacf71b3a75e12
║  d455cace8f880a03c5b1efc8f8ee74d08ce8925ecbd712ee6dc9cb898d9a381f06a3cb0ac83ab2b4c96f2556257d8cd8f961c3071f9cc0b7120e633baba6d784
║  70469880a580c10215c5b498df0c71552a811b40f003d8b99ebb5b1d671454d83f4ee3a202807a48df276e6233da4b52f256374d052a56a53f21350bda7df601
║  8b4a0cffd05a23a4116201ca8bb46a9e3c1197792347e16571145a2f88f0c4b0023e6d8bee7b924b2a2fed43adae413a363729833d3678d7f5a1f9d1485ad179
║  d6512e8f08f0889b1e8a818de377e8a24e6029b8780134b9463d3ae4a9c99f898768bbd8e4446fbf26338e91abb26429c394dfc9d2fe8cc860d1491dce37164b
║  8a2eeb85ecb67ef7d748dc9c965ae42053230cada8e233b0d49fa7f43ef0a0df656abff4249cb97c4d1e18a31dc190b4c954fccf54fa6b7b9072ec455a00fd22
║  f5148aa6b0097e1fadcc165dc96e1fed1f3ee24c990d3d152c0fa40ed91850e5c40bef57044d89f49fa1057b64fba712985aef27a50f8b19e82de8c4ca3cfdb9
║  2d8509a1088dec2b9a901b3761de21c6a5b1b034cbd7b3cc3f367d4ecc07b0476aebf8e7a06fcb0d85af26c17ce7848c7ed14a5579ca01f6e3f5fd305ac140b0
║  f28c65979c9b0ceeffee494d65e46558a909c5579fabe7f8746d13ad9865504331797b7eb451b1ff903623bef1598642b7a2a3075983d7d4b9c49f6aee857745
║  83751a9a161e789a4a6dbb2a1d492110cec93ad99c30e5acd02f887bae5cff6e17a5bad905f53b59cb1b150b8654822bdf6519a19418eebef3c7b1dd99c3f130
║  2b9c49435c4f04f741adc7272507ede18bca3ff4d39d37a4cab770eca027d0a518f55504fb24d3eb510e3492defd59c3af932aa017419308ea49278efc90cbc3
║  6681c79a4da178036c7508a16fed25094e12ed84faab68385ee3369aea8fb45badd39c3c89310f5cf3d3bc3c636a2206fda2868f39423410545a30d2b50d3040
║  4b44e89a81fa769ebbcd8e7fd2412904edb2d56ad37efb333a455d75be7970f0d0801152981d2e23082c588fcbd776f0df96ea8fe2495d356e67780b8756eb4b
║  da86e4f7e643bd7eb957a502e955d41195cd601ba2e223406c55426e4a0c7e67efa11cbaa665bc9faab2be057747dcb0009ff4d076f41c256a9e3835f93a7532
║  c9d0ea3515b0c2bccd73932333aa08a9da49208920b6721cdec641e0f8715ce7d78fe7b2ed904359ae78ed1df532136f22f0a45eee0c46dc8e5a5a27889b260b
║  ac1838a02f6e4fa70153871d0e04cf965d3cec4282f90e102a6ed6b25d2cae4865211090dc2957f98029b81183fade6fd2b5beac6393e7fd0e033b0bf5d45e5c
║  51118f012e3e5627b50578d2d427dfad6b5230a6a58818fc9e916b9810b934259f32e6ce7a52a8489b462daec9d2653eae75623dc703d1a07ea1a247fcee98d8
║  253ce5fa2adc59eba0b2de3d20c6a1d206ad1aaebe1c42fb43574d9501da150eecbc62fea92c47ba01becf76ed00052a8022246d30963d652f5f55d0f5b0cfd8
║  979fa017eb85cc5b6396de56fad83f80a61ffbb0d0742513d4323469796363c6e0faa1cc821b78e13a694d06a69249992fd9754badc8d04a479fda6fde828975
║  c42b94ca181a947993cd37cd5830f200f10764486041379e9878ab88155b666729c2955e7ea757631b6e30e3bd451da719b41c9e4dd6190f223862c1debadc64
║  19dec2f2bd6333fa47e51474bb7bf5b4aa83eb38351faab495a0d411d0cd1e184d6d76c10427be184bb9c222b1cc140918d8e5edc6205d34d470ca792735a8e0
║  cabf362262d65d26587100ba5b3178166e95cf8e5815e82263cb36fffdd620d798b87310d3bf6d168e0ce0be1855939b87e6a395c6554bb54b3731c752649daa
║  6cc84053a3d2c182531f22a9ccf7d6da6f804aa5be9354a018e9857e5144f318243aa49cc33b8c72ace5e90cfcc0dc06d76e64cb765a919a5f51941710424346
║  f7b48746756b5a403d092b9a3a67fcc8a2a6c4fbde05bcbbc0aa0f4ef79aef45c5be540a7857a154b93188113d3b2ed7eb3a5dd07a2d3fb4fe88842b50947f23
║  3db2defeb6ffec3ce5c34e4280dd7bacc52e1f2649770819dae76f6854f5d6841c430faf6e2fd2fcd9ea0746dda8f4d95a4e25e78e1e1a8c815eefcc30d89e24
║  2e645a268d5d8d9e47118e41927294896ba5806a13b40bbd71724fd42a62713f5e580bf82bac8ba49c8a246317390ebc5cf5f4b1b5c3a33663e40c424165681a
║  de8a0c68958567c9ca706a67394e1e25a1cc66689ee76adae87876f5f88dbb94cd104e6b37071bd797db76e6b6cc83b50cdf1da2cf84afd446f31775aa8d435a
║  22c51fcc6814b16c484aef32837c99e92f49471abb50c29cd818f57c5368517ab7dd027f55ad1cbbbaaf7883ec9c1c221a1e9a61a0ffb1cc16895157c3ff0446
║  aeb3d79a8fcc02eafdf67e85a715946066e94263e5456ce9ee9fb4c1f1ec19947e2706609ed3e606df4230307bf787a66ba5fef741ca35635604caeac6b8c5bb
║  9f3cb49c47919166312ca572b163a4873d1c97c8260f6a6aceba07b3cd1a74ae134888a32dbb4b608d3e50828edd98d245aa028998c05b7292f670de39cda48f
║  9b171a90cb3a45d9c0d84c2e8f5eefac42142a53e324003faf552b7144a15e9f3345c043a70039ce4a2332f96b2c6a39a269515145c65b17a08c30fab020721b
║  00b7ad97ea56e816732b33eed62ab7e40b390935ee31666b284846ba7e543d038c98f082519eb3edfce55cd22c541181c1e968ccd2bbe0cc75d9629afd828aaf
║  62d38810e9a74c27419c4783bf6965f2a8437e9b8522f94460a79c473f9e61eed96f51458cc32139aef8d7c139f1490053c9cc4938fff88719203acf0f0ec4e0
║  bf17bc5348e3f52dab37d49cd49f55fa6193acc0ee2001643ae4c67bd6be677b028547887315b8f8069fc78918af9db12c992099126a02d9b8f7280d5972b349
║  e088842184f713dbbc7483ba10f9382609603b485b00c4cce3cef85e09c3774ec5b5d2827ba5e3bd6fbcc2a951b3e3a09c240cd640fbfa852558c1304cb4076f
║  96040fb05b1b178dc1a7eaa67b31563c0acbfab6bd7a214ce732b5a2f83b6d38da7c008e73ef4e881ded4bbcc5532461cdc4de89f06b16a26ce3b377aaefa137
║  29683b23600122ec6565b22f519b62ceff083308bd2bf3bcb4a220ff6a07a201607ca4c118f03bf097a37ae4a6de28cd884e664a2cd28eef5d478b4aad881cbe
║  da70675e27d5108ed86d33e91a29ee3d956e34af59f43378ec37e35a2e161e03c27d1be49d24ba3d9adbe0c286fb4f1e42ff8eb6beff3936965a679b81f5caaa
║  91094708ce1fad71d63d9bd25894b56f6618ecb8f8b97d453fcad8676d068c0bdacce2ca8b7e00864e14da108efd95c005f87953f8d82c107a505d3781643eb0
║  59e483a6aa60ce0a81b04239b918ae3acdebaa3d802da1cbac744094d7340596d6641b018887fe84d7d8eb597c8bedc47b1c45992cb4608fd12f181d9a274f17
║  88f4dac036f82398d7b12a12183c22fd91d5f7308bf3ca9cf765d7a63f3a77d147772b9266c5a5aa9268a1e862d67a6066fec4a2af44feea8b26ab936de828a2
║  82cfc869578214344892b760e59eee91e44dbc89f5aa99f1689526a8342d7cf1bb692506c852335c1f3a67a4a5eafbb2bfe840648d5416c8318e480dace5f1ee
║  1f3ad97dc3b3ad661cebe336d7bf9a01eb9f2a8260c88e15daf70537ddcd91767af5d4843ee7d120515cc053857c8daf69f3f64af7eb4af5f1b545e99bfa2234
║  4244c18c6d9ba1f7d7556e86e1790eed00f86e2395ff09567a39e21cc33be810fb88ccf5b78bb5e751cd7ed2f195f152d5ffdd48d1f6aa00de18420b4bd34870
║  ac11b2f0768580908cb257bc5495864d47e541ba56f5eddad82809a7a7f2863963c45fc7e16dc920fbee66f9b8fc0bd2a9d462abb170310fb74910178d188d64
║  769e31ce057fb3b2fe19f287cba6b4d6b9fe408a998dfc697b7d5e43d3a40dd0714b5115b83e7b0baa10aef503a56997b5e31e2567b9a6ea78a4f9e31504d442
║  2f198a97fff53f721e65f9910b79117f731584f47240d60e09fbf04f02badb501889cdd3a75c7d1bd3d4fe206b9ee3e1f62fd6f60b40bae7eda9a7f2c7a44156
║  d8fd02150c75afa1826da97d1646c4d802cef20676339b42f688c4b46be0d355a7f71787ae1b5635b61b895fbf9c0be5f15a68c07bb3705bb1f2ad8baee18db7
║  6d2af3cb2492a04fb12382e0073ffe9f380be606a7b3e3e2c04620cd34c2b7e23fa500d4ceb2ffd40ad552b25fad77ce9c9b4e38c23df473f391cc41a159c20b
║  f6b7da99a76ded980217b7aae48b6f886f34670457d088c89ba262d395bc2bc6662971326d0cd843d5e512443115337e1062906b7c1db699c70af404a43756ca
║  6156391fb6cdc465521266ad84a88801070731f964e573bcae9ecbfab6bf1495135e29bd4a6c924beb942c8da64c96388d7871c372f021e5bb1041e020646db8
║  0204c72f22f0b5b75b56c226f6ab1e25d654d0fb36c25c0b6a32f022284940c11163079227658838596f235138bc257f1e1adef622e4a56d27adef77e062d559
║  8484187c2693852051fcb879f3061004c0ced76e484effa70751cff9df5f2894290e843620e13cb3fae87f3113f8cc4acb07d9ff193f6f1dd84180bc7b6a5c6c
║  69ddaeceb0b85cb742218338711b0f973d4dc66f56c208ed46b8cae156e270777395e86319ae01468db854f8a60c8bd38afb3b122e1c16f6d25a4c6180daac6c
║  0fcf9644878463a7585e307c5bfd6d0ec951b7d2b64f10c3bb72e208dad9cbaab9233202247d156b4543a9164dc9a4ff90bad11197e63c942fcf9236655a9433
║  b02e4f2dcb6a08c698fe1fb1899545a10bd8d4c0999afb7837ff1e4b736a1f11d6366431ee7d02b702dc0298ed145932535f6c52d4f52b0cca154c4fa6f29f5c
║  7e428bd63c4aaba85cdb2b956eeea076acbe6ece233734dde716c3f3874de29c21c6ef1735e901eb09af4877cb576d1747a3a0b63cee8cec0b3f31f2abb8acd1
║  9751e28e2d1b5a6416977d5bed7edcd968874d400c308198714bb5647a3b36f0ee9c9396fff0371d97b6ae7ad1d09dc8f00cd2989fd665fc9835d631a6044789
║  ec3503d05516106eb3026fa4edbf9bc1316e8b82c8462602dffe17bd3998e4a2a124979991f3a92aae6e06d5e73c091bf234f4dd9520172b074cac519ffaa81a
║  a956d6129a317de2c14a41168e90f153721940282fcb2186d7ee91c6988030532dee1e3b1ba87fa33f97eb257d100f9a043c1705cb858478c86fa8df41aa425c
║  52554ac526abcf7bba092c4332cf07c1a012dc56aaa809c25e6da16993fe8a4d93b207d0410b33b08019d7956b15cbff559df1db05a43295c480653d23b4d1ba
║  97f6a2a6723e4d2e7a3afa5c8d84f71989d6dfce5a3ecf0348acb7ae56fc2c13fe4876acc8b0e52ed4dd27ba9ebfcb7aedabe23367c745f95f62341731570f4d
║  3b0978b5d639edc359664e7dbb69718f093967f14a685ea6f39a509fcb1a6d3e817914fcc2b0b71342d02b277162d2290fee25e5f66a501f6dcab347d9eb233f
║  5c6fd9f74710223bdd58e04764da99c0a1bd0b875f2dc68bfce9cfb5314bd410e493b4e03758b9420bc3de541918d918d34f5ea8ed561f4517e7036ba32d6427
║  91e6fdaece3adf80686b2e22fb5efb26535ad8904b7b260805bfad96a1b6509aa97466eea455b450ce6cbb50a06d00524600a9b5b10378ff649cbeeec75e80da
║  9b3aa261033b1b6b5953e4844a324c29040a3aec185cd8b9d54fd715751b1936c44aa3c6133223747742dcfa02e85e3cc96336962e15b3f46139dc42bd4e7512
║  ba16e802bc8c9537902efb6c58efdf0553d5a6eefc815b01c823c8a5e47085674a0444cd2bc37de40ada7e80c89ca3ba48ea2319d2fa167cbfb7237731ac579e
║  a398ab12e07662af7e8ce0207b70e40b8e375d51f78954378493f4d04ec5c846f556340646dc3401b1eeea086ea601768de37b7ead3be262862082aa01c8dd6b
║  ee5108cdf80c71eb3da580296cffe41901ce9d86cf8f32768106f0182cc26fe7187c62a3ae2adc34be72f27b2184bd42ee5d2464d461c07e44e216a5645f0024
║  6854c0db152ce57196043ae4a5c3234187b5d33d0b2053d8b0906bf4fc5b1538630a09dc7d4109967a86f5f3ff9e1e522dbf716ccfca3dd854961e72546a4ac2
║  46779b4a5d8b9d0d0e396fc7d5d8dafc09307477e303549fe8fa1b8bbcc1c6d3ed050857637097ee2f3059868a9db1b7eaeff8f9000000000000000000000000
║  0000000000000000000000030710151a212834
╚═══ 1 ═══╝
*)
