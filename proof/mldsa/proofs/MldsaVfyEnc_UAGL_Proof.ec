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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  2254b372d9f76fc3a6c6e7ddb4e3ba4975be8e4be2d68169e09877b79f9d4c9bc68bfa0b117ef42f336f6b73df3acf260382aee35d8d7cf12088ddf3c02de108
║
║  967ac9e905e9eb7a5e8bfe0dbb7830abef4970748f972e902e882e8dabd97468f707f8cbfc953128971cdfcdb0017f60de6be8f495f29bcf8b1db511fde6b07b
║  a380a0c21731e4d5420adddc4894b34a9a822c98af544cf5a2d42c3eb7a3b333c5a47fffa242abab3e57c052c8a3b9add4f458103d83c36412e8c8d9171f15bd
║  d8804442454d30246f651ba84f6cbf7504835a000556baa739977a00bfda5b37326c489ecd8638b799600ff8bd116b2273a7322236f170f9ba1f0523e2b74bab
║  5af2e9f16ee7cb3cfb63af307515c9aa4ab789bc73f1258721c306ee1e8b63364106e36be69c7fd1364eccd9faab65e6e130efe9903018b25f8664ec90f8e0d0
║  6a735d65a11e5bdcc876e31edaf9ad5ee5a79d56dc5fe648bd828a70fcc79b615f096f8b248f9afb2d2b52816eda290e06d2ac60c057a462bc1470460e19c32e
║  9bb8ffd630f225ef86e54d2a880d945bb2b4de3dab3e9542fa06672ad0ef85b38e2b8a68bd024517ad04bd116922cc4a8198f8fc24d4b861422f134bc8b41c7e
║  16649ecf28d45aaf15e7c6e9f634bd07342aa1cb15af0a8b3662b6abe39245f54fbdb998992cb8077ca4ea9b14cb855ca8c67228cd56509eeb7545a9b866b8fe
║  df94101777467c6327ecb994ca957a7e0871dcc1d235d63d084ee22e67c228b396b4e7d14835880b6d734b413532b619e3404856de79d9880761daad6d7dcb1f
║  017b4f35022312053db29449c5cb62226092d85d298945b26e30717720234489e694ed5472a55cd8401cbc35835bd230565df960f51a578feac1f1477c656002
║  503a12a4bf57a713826386cbec65e7594fb146efc6c5e438a0879dd8040fbfd849be0af0f006f41e9e848e527327231321b3313b57a9d8019ad61a293a765acd
║  fd96ec5633cded93279d61fd498b3e976cf86e07732a2815d79054b3be6258209b3774b406bbc7ab9730bd9f1ec38c887550a2a0e3bd1d7e7c0a7517cfdd6bef
║  5bdc98230dca60054f1b4e0fddf63348435f140c2f09a4290a5828cd6bcba0f110e8372b7d25ec429b820e02fa21324d232b0098d03b9715ab43e323b465c821
║  c3527869a1209b9995900bb576d30d4ad5b55e1962b0b96e13e6af08fa128b2696b07bd3ecebb3f07c44938acd3faea35f76c84b28f6987a03255ec01112b13f
║  9087298a28d090969ca09a085828bec3f18c944323a52a3c3571a57b6fadb2281dab5d3cfcb3a08e707ed1bd50eac7edd71472fcc48bac9fa6805f1ca99c96e1
║  45c0648f6c3eba2b07e684c35c6004bfa1f94270852df567d98bc6d6877c0535c378095fa5344ad79d70bf3aa48aeb72fd337b1ba092e3db1793786e26d3de54
║  d7022540d239af93237bb9dd8389c9b8899beef3d9563971bde80fc12ce38f0521b3b65e38bfc8543c3eabb8d5d1ad03085721e13f024ba977c30b534a723c58
║  1219d4ad66f954b8c43bbfa138a15f4248b6b26daf752ca650e60c9e2dd21ac2bae13fe76530b337a31f583c41c6b540befd1c156f09d9d1d20a790e15806b97
║  cf131c7053951064e0ec1e0b420e32edd743261eb5620dc8922332d7baa2804857ca8645ca622cb921f0261e117fb82e38012bc22c9a0befc86d49aad19828b5
║  bd6013ea712667e611f358790c23f69a4a327799ffec47121a7dfa642bfb7d09e4783605fdd0271101867f24828dafee613ab5eef406cfb0b3e37da44f3abe58
║  710da607d4ee0f17e235e9ea43f54ed9c195d7c2745b8a46d50c0450c643fae340958b58126bb62c7628ba90a55341b2b4551dd8c7245c8d4604546ecdf9dc6a
║  6c2719b4d2807dfbc7a4e174cb4a5625f60529c4098644a8579f3e60dd504dd465a2ef6fa2c6d8dc12d37d7c749065dde63b3058c6e74f3b0eb2bb2044576e76
║  66b4c8c99b06e11ec201c4a1e216110130804deafd797afe9a8cbc8b38c93ab32e12f4a847b23a74e971a226893b1b945ad3f30f04982eb344d9dff5f98b100b
║  622a8486ded5d3392c472474a1a7aea9c1320bd322636f25d37fb751759fd029b53c2e218c1b16b7775664041a831151f4f531ed44b55db6f9c42698c109ad7d
║  73ce0034c1c0316e0fad61ca33a6623526c40039ee7ac45f70d597e59f973b110dc0158ccd0904248493e99142d4b293d97baedcc848ec5d74d24a3206e2a741
║  3e5c592b46a9ca69f490ffdcdfbe5e33782f33ff58810133bc0737621a303390c566ba453985cb294e46d118331bc105603097e8dd87fd9891f4152cbc7e3992
║  813a69dbceceb0df1eb5c7fed93860df2c4b6198f51b3bba4093d6c2ce9a52b669fc76463342643cde318cad476e4dd03460e51c26b4819413705752b59456db
║  c22f0e00429f0830f275b046f1bf372d048e3180cc86b73dfbc97ff82a78884f92af918078fd7f83a3f42e74554ae7ac7d292640e0fa71268ecfbba79af8fa5b
║  4dbdaa55122953422c109d6da59040067d4599067c34ac41b1ba6b726c967b3db7fb05c975dde436b99856fb77fb1508aaae32b02d3dba1f78126a9d8b74a612
║  a99c945203065f42cb1b552ac3591a58315267ccdedf2cd8dbc919ca1e7730daf37fa7499ec5b248fec773e978af84eb10f0da1c5f6b636c84d5982f41bcebc3
║  90b36b46e339b2a381294771a0141ef4c389b58916906509bbdd43454f1d8f680a61da65ff9719b40d037dbe4c70d4c78c9fe1c7cf193706cdd55dba569b59bf
║  3948683fb6578d47808eddaf23cab36279dc28f7b389c1a779ec8bf5a91cc80fd855c3e9e6d702820b1471d2c04c3236c23fd30f87c3f834e37f2d4631fc830b
║  7f7a21bf4fc26b16dfbe9d7109e2acd2698518c6734c1606e19f2ba5e10c6863e80121c7ddd5f32768ccfba0ae411b8543f2e39ce459f73f85fa7d0f02d3ed45
║  978e81d538a953d3434f386510fa45a04247d5fb31e570caf50052dba05f0684870d1f2d352473bb18007ea9ad2bd67e6eb3f9fb1880d2302b21f645f7459d2e
║  5bf23b27028081436785243397792b4a89443850d1996d3f911c8578272c67ee8f9e1afc3497a6acc128f985fbb135b22b2a3b2b1f1f5da4f6e1f2ce114e75b2
║  c8e20f90d395e2b42fca880dac09d34ab6b1deb019431fdfe25de27f8f131f41ac680a79e4cc227ae820b3638efe55dda74bc94d0fb817c95e742625e9aa1829
║  0852a2608b324214e17c06bcde7cea1b943b5d48d1c545ae21cf74576a9270fa3df8250fb774ebe4a5bfda006d3b9f8cc8e201af188c425ae341b69f6a98a901
║  569cd86464791f568e0371c8ea489077d33b24f2b90762e2414c0cfac8be245b748fe72af623d757ee22240595f75b42bff5ff1add164fd06ee5f37674a329d8
║  35a70958082971a028c08f9cc54c888871fa0f1d6a7b82ceb69b93dc08a9e8cb553c427164fc645fb97602002db5eae854467022182ab7d0e063800cb37f8890
║  65e9c00ff1bc0d97c770a464957e0ff7d5262750064ef48762f3d6a8c78b29c287bfe3592a2e3e507b4ac6df87ced15bb5213a21d41d6cfd1b08ac67cf1f2854
║  833296e20ce9a723d86cf8898ed801a2c6fcd873c111388804938039f10a691decf6365934b792b6e081d4adb0ca82c2064e70735cc523c03c230fbbbef0923a
║  e2e2551423c27c8515d1bc4a5df7bcac446c6072cc62cff9ad6183150e46c4144cf12d9368cabe5e6a416c78fe9f2225f07a265a1188d9d557740938c76d4054
║  9ab5036a677a5858b52f424ef6315ca359bb69516689e5be600a7e2e2eb1ab370c9c52bc50171b3963824e86e2756917c22a4272745b3944ebd610844744d868
║  66f5ece275d1a70cb2a4dc665fbf51077325c191b354bbe371e0837af08e0aab725364b47a31ef360b3be485e7df5bb1d4de27bbb24d3feb39e793231e2d4577
║  3adf7cc1bab54525ab8613b7572e1f3773bdb101b8dbf2d356c4d5b04ba6d4bec25e45a6f1879ff3f0cb13c7f1ae927f67a40a56530ff3033f3fe35a364b3e75
║  12e5f5ec0ee4c71ae36df4146db14d23403ed9d5b3c0397f7dc1f2bd413bad5ec87280c5191df312282bcbff98d082678f44d1510b263823db4b1a5a976862b8
║  ac5b3eb70689a284cc64343e5b0ab6fe319495402f3399ab64159278a46ab1b1a71ca80a23474f406d20349e4031120ad1781ea744fd8847ebf4051c20c9c889
║  df3037782d3ba64ee0e64db16380a702bf60ea9ce642a1d842aca162236e1159f3f6026e319e004e17b7f54ae29fccec0066814498596f9fc5511d2098ca630e
║  a220ecccac313ff61fb40513accd60011cc776d680403edb0e2fb4bc6076dfc04ae779fc2a9747fe5ef5b82d39b726ba097dbdad577831462c1f016320801858
║  72cb8d452f02e409f6919543f6c21aeabc806df9728fcf575f87c9e4a178996792796c67da3ebc10f2303192bc45ade67f8238fe0f05d96da38cb4273161f81c
║  d68b9b105f55e6dfedcfeacdb7d059376584f8a47821179d137e618a6e8da59fc50d3a246f41e1b71fd213d55045b40cfdd0ba13929be70c1a8ede5917823850
║  8aa23a21dae3fd0d3e7911dd18d29bcab07ed2ff7971b276915d5d5e1db08eacf172f9801cc468729f2948b297d3627f3aa7265343a9c8e72c1ec9ffdd6f1eda
║  2b2ab452a1d7df71c8cc9afd355f92d0919ce8d0fe42e8f0729d1ffdf72798f2fa7663e07be4d90935fac9959a8d7d0c398d5e5d7e41a8131c1fd35fd08f2ba5
║  e144b8a328edc620482026e080398c03e7067536e049c2c4d21a24820da56ef79a0157c6de06b3754c56e3f4fd38cda1f5c0679d4bc0d92cf4e99dee13bbaace
║  8ab222cdd32fd98488a09c025d4b5d0473bdadd53ecbe21584a32594aacd0cb6f09c8b53522834252b16174f04f0c2d8492c265b6a475f65e7def5e7f5f5966f
║  ec84fa75111e6454abf2f7701ed5eabfbdee8bff06f2dd1f6fcbe0044fd4d2d09f54e8c5deb072de6b38ccf7ce180eb8f689071071b1c9aad73923907e03dbd0
║  3afdce39bbfa2dbb02a85e1ac00a944591defe81781e37efaab04db30652f2f2c3df1020032e4c7246304846ea478982f364e09ec858ef065affd4ddbaafccfb
║  cea3727e681a23950427decd0be7b4887a71180f3c128ee540bc75fe8bb61ac0bc601c9544f5a2ec4c8fde2e3926f61e0939c3a51647f52cd7ff91614341a145
║  aa1023b88d45f3e21564e3e8260a85304dafb12957df68bfe0cf0c7ae7bd3f1ec12e7064feb6c6a0c81f022d9ec34d2c5d108cccfe11c7468ced918bd27dc289
║  eb8aaa581beb0d5f3e5b7732e26c737d62274e7449d9cd32342e5d233877425b5c71327bf9c84e217f7af012ffb22cf788276549e68e2a40d0cdd867dedafa4d
║  f51d180b43e50f5b9e8da544fab5699efb3a631b53480b1852e5e3d2ec8b87d147aaf8692290f311f73977380039a327894b159fdfe057efb022e92ebb7eb4e8
║  25b8e1aef229a068be7970546e07fdd9d1436257a6dce7c7c448da3b0efbb8136f610876146d31e70ecaf489a9420edf8aab137855e670f9db4cd488ae979eb2
║  baba01eeba2de8d808ff049ec5416cb7e3c45e3270599affdb09ae6f9e875e15473b62f8e23717a438547e06d0cefae1b367e1555b3c243f4fd20fbfad612e61
║  b638150bb45503386176d495c2c1210b5ba2d18cee5db249b1aefdccf5f6c57438bfa4f4a84766afeca7b00e77683c55286a9af2f598548ff516bf253b6c6421
║  d993b59e1f65561477b802511c7fb76f1e30c8d09d0c6ebae551c0a793c1446b208fe98a15bf0d4c1a7e90b53936708dd2cd208807ba1962221b99a4667aa9ff
║  f4329f8c324f986a98c4c408e5067466bdce74b1ca43e7caeb80d178a6ffd556ed06e59b8b31ab465d4080b606f63484322924171a4af8626ef1d60d26c84674
║  761acd003fb1e77e3e53b4f5d024b430925215c4fd1c648569aed54379b1ccd71ba57efcd0c77173c101143482a73872ab3a8eb3b66a4753163f51ac056d19e2
║  3413bfae212ef60ea9c2865c13080c3086bd81703df939f6c8ea9792b5478688cd740fe5a287dabfc9871cd99fe38db2669ef07603a616b307a4b53c564556bb
║  7d0013bb3685302830e2bd8ddcfc8da2c31a6c2af0e4e2c7bf0a50c706611e128b558544ed726653b7c20bf8b031ecfcc8dc288279d4cf6a77f3a40ec68491bf
║  aa33bc27028319ce2dbfa81c9028f815202dbf801fad3a769a99116b51a378b44da5d4b2e3a5422107bdfa0cdf45c9147b859d9c98eefbc7845ba5f5cfe164b3
║  6e5f15cd2f9e93e3988ab07a51fbdb7bc6ef3916e7339f58861bf1e4dc960fc0899abfe503807931775e51ed8253ea9a6b78bb45ca202daeba3a52f17840f67b
║  809eed7ceb95874186f4f7f105a5606559c3212fd4b9fb9551ad5a3b8cfcc8cb109b792c856d1260438b589fd24a65453a7ca32bca2849040b1ba6b5571996d2
║  043b646f7fa4b2e3919ba0a6c228568687b5bbcf0b32dd0208257c9901194251748586888da3b7d0d81a25557ea95051576b6f80a2c7d1e60000000000000000
║  0000000000000000000000080d14171c292e38
╚═══ 1 ═══╝
*)
