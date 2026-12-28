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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  37dc772d85654a2c390ad6728036222558db62decdf5b4a7b5fabe3f1a989089a6bc3e249b50db414f9eef77f22fed26107a44e8f3accf618e90334c349e4f05
║
║  19269e93a7d763e9553689ee9815e7cf772729c7c581ef23e3eb2f81ef127d37f56dba1a5c1a2d1396f2c8170c533430a6bedf8ad40dbda575e31278df18c6e9
║  f0130cd3d0d222992c6c891327179a680c2e35be04b400192063f9f8c30a403ab716f40b085841cdf582ee9bd358f0607d5212edb46f3c201eba3345c2c7d8c6
║  9ae0d07ce9471145e016dfb942f378297923a6b8dbecb186d71956585829395dfbad42a6daf9dac5da598aae98ed7731b351a72ac64497f7000d0dc791d1fdac
║  f751c04c26327e52bcb14dfb63a59c62a50ae7ad5abdf1999fc38da456ea59ea20dbe5a6683d2dd9f195d57f1073de2a096821eda80aebcccdc95c815c87dc45
║  f17b2cf12c1123dc1115c99acb3d880a9aa1475ba2aefa63706d6851b31cad650f8d92fb4d5b5adee7213f5836a52c53966a86157fda7a267516ea0327408f02
║  ac5b4ca8a350cd035b69874d575813ac771070eab92b76f57d95e44df8212c3b55a1018888dbc9725f935548510d39373221f4956ecab1227c222140c15efab7
║  33c08d0606c2fd52f9dcdddb79b5ae777704e095e90f51728349177311ed0b8449a118a0d166e69a8b50d5f9092923017d998b815e7c05250325682e516ac513
║  1b3f161d2581f439d59e0b97c99d2c7bb608d627694d3b42ae0918e57212f0b3a20a7f6f03ecc071e0a09ba667a40a7073e719647828d4175a127b9eac698245
║  ad1e872c4f625a395ba315b6cd6f252c2c017b3acd75859d5dfb59e7ddd6204f0d53cd2bddb60a6981424661dbd666958c44ef65155891097c371adf2caab378
║  34b8e7ee888db8c6105393f6ed8f60e74fa5eca996c04d076130e3ef896e41e9bc8447d901d47941825f4d89fd10e14a4820316dee7adcb0cfedbfda0f59fb7d
║  929da43f79430771b01fe7029672ff7c931c6b537082837faba771c0c3ea1c2427cef6301aab59acf25a24ebe51d023761c81f9926e6adabef597487b9b8f3ae
║  e51d81fad235c58387b33a19ce2add1d7222f4d1024319a3ab6b6860495352e64ee59381b1fe9a0a40a401e49b57b96eba725b10e006753b1062927fd31f3031
║  804e05378ff8ffdd206beaa455576509ffd11c285849b72710ed6891ab5330e4a1fc8df095083d338ce9e71a8f62fad2b1bb1eaf3d54aa334191c849b72d9614
║  0e9aec4d769a8071dff241f6a0b300937570b69b57ffd774e72aa92a5b953517f2b43ea7299d5a9d724b8c0c18f7135d5060973412620aed407c334cfec3f360
║  9e43a9b9af4637febcbbe60e0cbdcaeab3c3ed4400589a81ab2d7092cb93229f7adbee56987f6e88b64c0ac5723fd667a9b80ab365be48c0ec93a11032a05c36
║  cd0f03a14b86a10a6fc02d5847d3921f73f721d997fbae2a4a6701b17e096d97fffc24669c437eb6ce3126b98de159110a05acc4afdd4f229c2f3a4f14b9b5cb
║  e05308e299cb656baacbb3c8786e10172214f5dd1a4bcecbb1394aaafa545349617e7cff07204d6e6cc15d17c9492942edba12262a8d7a9fce42ab7149f4844e
║  1334553809a58cbba9a9c4754c6e90dedf50c2fd0cbbbeb37fcf0f2dc402e68a3aa2ce2dcb7554c00ca8215e324cb5b5c0de4f7b945b27bcb52bf68f57c438e7
║  cbe5dee7a0d03711543f1ff202b7919615ecf46a8d988ac559c1acebf0265de2285fe180d00a8bdc07b6bce9a21e51d93a8ab28ceae5dd05a1d788d2fd9fecee
║  2d2e02f3bab5e9e82a0bacac0226952ef639b84e6e0f9fb1f1eba73dae19c341105f60b603f9c341fabbce450633e2444b35daecd019d6a07638f4b88c8088d4
║  cf13f991d475ba88e0266836f6f7875b9b06b0713e7411691de0e804cd54b878f77c50aeef5be3c057f35dc9ac5db885b48827ac51accf028123849951f83475
║  a1144cde7ae639d428094b0784a9e11b33ee5235cf567e091bbf3776f377c1e9b6c71aae6627ace0e1968382f5a5bfaf72a23f12896395473af8994aa880f0fc
║  ef69c4675241c50569e5a7fd58ab1d49ba261ecff7cf34e3c802d896353afe4dab3a5d8a6881f089bed65b42b9f674438564dfca89c99cef0f422364d3f72027
║  771a2194cb4fe57307a30782d759862891793dbf8f0714b1fbcebdeefda4ea49dcafc944a908a084e39ccbcdf4c51ac5790e3f545bafe7f81ac9f58492d831fc
║  17de09588fa23cab956927a5ba67fd7d5cb9be6d6cffed29a7047a44ca8c140640668220f5badc4b9751b3001c9d619ecc68c689a4852b877ecd64e287951ee3
║  b60bea284722d6736f15a52405e1d432531e4dc720a893ddd50c9f6750ad272dc146d409ca7c8bf06598ac6b666f652d1b5c6f06ed250bf06fa4fe4e0d6233e9
║  5291b26740ce1cdea479bebbb1d4fabb9d0409b8fdc00f48bdb5a84257c37a247e5415e8a84dfd4cdfbeef1d662b2a6a3fe890783350681b7dcb223d4ca36ecc
║  458e48e190d485ce984415418f0fdbfb253ef3bffddd153696927bd055f25e585dfe360bf0d2bf63067b10041daf855757d80994621cd38ffab2076daafbb20c
║  4fae803b271f980711e604115679b630bdca41cf6207d516d04eb58b5619c205c33f91fa4531e04e744e09f0001b64c9525a5d32f7213f7b11097e73fe846b57
║  2f2a2d8645b244abac8cd2994d482ece42990d71dff5af6a22d9a0be2bb33f3fc4c95ecf3bd7886961ca2b542d179348fcc7991c0ca44ca0a394fb35661cff88
║  ad522e2a59d8d56bd1455739af6739f558c8b3a317e6f836c20581de914bb8112c28e5cf92803a3f9e464e7cc40a8bdab1ddbf396fa7aa6c95d4c6904a7e031a
║  40ba42e757350faf11a057a725579a477a1fcc1b0e88f5854cb59e2a5e17cde0170d6ca77d2ffb40426a72dd7e26ef3202efe3d86fae218d8d3113cd71dc457d
║  0dbc3900cc5778faa390ea3c1b3f72ab4d18cb457584ca9163fdc2724c37381c5a6de066961d3b27342f42f9aa9c1b874216f5d424e61d7016a4c3321c2bd5df
║  87aa6c706d7d0a255a1d2274131cbb9e240c274e69fa4b20adfd0f2337b6202a1479d24fcf1cb3beee487927060c31557390fc672c6a214b620fc15d021b02a6
║  175156cd2fcf7356db708800ded1ca5c74fbdf7c768a489d0fc3cbfee782af8a248586ea5b6635b64836ac20ebefe1acd33208b8b9285406b11e312abcd47f87
║  afbab9dbe9d62bc9ea681a0ce691bafca3967c27e55b8e5ea771a816182df064b1b0f442f0eb8fd0239e232206076a5c6e0096d924df5d34105e62d7f171d80a
║  5f573f13e91d3243fa0823ebd3b5121eb7be55f7fd11ebca60f65d4bd1a4d97ef905d17c09c4c484b387f7d0eb4468c8ffc51582f42c51be65287c16fb8848db
║  47602bd31bb31ed59590675b8543f2120ca6bcb22433213a21a273d0e9d50185c668726ed0356965ca152fd4e783f83a1f66fa3aff54aaf9284b4407ce6cdf57
║  012b39e3d1e4d24c0f19ae438d0fbf85a49346faa854ae8d8af5a614499bc16a5039b8aa746016c7285b1b59bf356e1faac67dc4ee26d86e3843d442ca64edd9
║  fc8e55524ca15b01e2247fb82c418a866e40bba251026ea929f783e8f6b14e01164c51cfcc0544cf146e9779aca8b581db83f0f6ca7a82388919962f733700cb
║  4b8efdc23db912d6ed30e0eeb2cdfcfcf20134b69b6fba0bdeca6e3df244e1387031bd4fee312462a14e5cceb28929818e5c0df530573ddf0fe95b6e1a569ffc
║  34116892a1638dd832bb90294f57be037cef13c5f142d49093b09184c9d424ca67910f6ad5f9f78c7e3d18202fe5257b976008056f8501be86be7a807e6267fa
║  652d68b5eaf479c8f65ffbaec64ce7094cc1be9bbec3fc0edf62ddadb5d54a4a1cc9d2e9a02a4b35b4903d3ff9d91939acdbe6771addbf0b23ce50247b062a4e
║  0c85933b794c1a3de2dc5458a57f3aa32a68c0ca36163e4a78e5de98d9e3f17a139b8dd426006cebbc9bb1ccf35fa63cb9953183a3f7b43f815f02605e1ffb72
║  54cced840ce0c416589e5ed060855d81187802e67705c11c17377e047be246b85c6585834425b81f06e84b55a11e89f022eaa8baf34fe2ee531a1e2d6d4b78d8
║  c1eba2f01d3c16dd6acdfa213eaf35a506a001127cf78ecf960f06db16d2e4e2ba5c1a66dcc7b412de51683aa1ce2f10c99be0d9d796842a347d204737181776
║  93228e31d10750924a9943d4c60e2aff411f8f97f7db80c74cc4b64f30c11de2d720346a0240dc178ee4510d41ee46f842093d37b81b664f9215a9868b62f7b0
║  328eedab7c10dc885bb90a3e7c7cb70fcee94dd577c5bdf636e3a4bd44e6bd8964f4b3c20d39a48a562c2dfdbf568bd6876ae8e91028491efde0d075f5ceb97f
║  ac71a83308bc8a671719359e5b771267f4679bbbb024f5467398d87b1c0b74d623f1ad8196a3fb7f150a23fc064f0673afee9bc33b55ce3684b5821b4b188a03
║  bf11647ed32d5890531add63f00c3e7c20b5c8dbf6dbf9228626a3b36cfa95b34534c5aea9fadb530a7a41b24085ba4d7bcaac15f992c0d13550e4790a311c09
║  81e6458782c75401dd0918c8ef3b0a4008a04cdb94024264495af537db19f4ad6a7e3a282b80713014ccb638a613681f6958b59e55227f04c29035215d822d29
║  3562fd49c65a343a8b6458a551277dd574f61d9d5f8e32eb4aab8c984bf04ae073257bb5243f763a08571c39d84dbcf93723ba188bd062eb6a6bcf558abdb7e9
║  db6e78f60775110e63dc86e52a8e7ae246e9a1df1a49ef6c25a7976f846eaececcb2150350ddd66d141ce480b35493b53545d7e94d10e43c8757d1091e242596
║  3178bf3bda3adfee323a9b3b858b645e1078d33c7ee26fc11d447bdb729c60047b0b87c243104e1236b5f0ade7b26734cc758911180fb670f6e76fb7a1040e70
║  1a0463f2e6a78608e3f23b1d8f9b682529c7a7411c5b225305cd345a8414461445d68590507db4d28c978c61f5afa892cbe41a11eba3112681266e55c6664cd5
║  d4d3c8bb8c030a27bba4913270d49aafaab262c31fd0cd41f13969a0c736441886689230a18cf21d9c13f6b2f35195df5234ccca0a57a1e669c8f9833d65ba5e
║  d45395b7aa49bd9841b5d15e628ea8bbd14d99f6c4c453329be5740424c086f98fca639fe15f7a77d990433924f6c276d60df40d0abd3e4da82eca1fdb7447ef
║  bdb083df8a8e5463380cb12b6d6d68516969978852ead46b129d65900a692217bb53ce33250126137e9b32d99cdadfe0a2c5606e3cef8f1c37d2c00d934c4dcd
║  dfd634bdc739e14828c3b0a157b30f4b771c27a47666f07bca8754b67fc7ee88a78e53674b155f3e7b1f288b050e0760175b4ce72d9fffe8d6eea9cc2ff6cc32
║  cb41420ef1950973514c2897e0edfd1b5733e3b72f847b37eb7bf67e76a024493b2c8cbccdfaead2a92625d21a7077d7b3f57458e4ee92b63d48957c21a78019
║  c75394bd7d2a714fcb9683364a4846377e412f5d38b28a49451e51d924ddc5db6676154747b2200fa439f78d5bfc8ab0737657eae323ee9c8472cf1f73d09773
║  591519d6eba2a21a94c8477695145d5ec5ffa6c62813cc7d25dea4fa98200dd94dec217597bb2919817c7a285bd54af00c50db1fd0dd61b9716c16583ed8ee9b
║  7abe9120d8e9c87942519ffdbccc1b1d7ada8943188644f631e8f72e8e989fc9a33ce62853b912939150a0345b31fe1821ee72d59241774d77af32f7b9357503
║  ba90810558362ccc1c49aeaf6729bec3ac7b87165d5cc895fe6093f05ff44f2c4c73dcda043dff59a8daa9c1f31bd49540d0ec7755b4711d530093f44050bddf
║  ad2fc00771739a24c7773e225d2fc43364c6f1d56208454382a57a0b88ce66f462a604cae7162ac3cdcdec961d89f4b110130ea29aba10e90e50dd99edc6fda9
║  7c2b3afd4fa6ab8a664fe3b4ff6e82aa8b12931ec0fd67a19abb54d85e88c00178713f1aafa691e3cfe88d2794ae2ed6f491a105d6460bf5d4c26d1920f54ae3
║  d7483af16f2f447c3129f3161966c97bfe063ba8f8f4a949da7e2b514fad7fab5267345ebf9184de7cd990d32bf83411ebf6cfcccc5abfa5a64deb4ac81014f5
║  01db57ae5fc5d1dba9ef64804e23e1ba6965a7e30bc5a0fd8517cd8c9da6783040747108d700850f67ef65f1b96fe9a5b1e80e048b0d862450ccd154dabe6aae
║  e147e399c2711bd714630e60833a79247624bac98251e2ebb3d0da88cf7a801c09ea1acac6fe971bfa15a64ab05a018adf4148af8d0a2e89c9b056498ef2ff3a
║  53ca2cbf68a67c31536ec8239ff66177a10cb1a8ab6abb858f892ec87f908dce69b3588330b9b5e5fbd08029c14798b5321d213490f5b6ed41cba3f947df2a42
║  808c1d3e75ed1197bb1d2207218cb72c83d903c2fc1756c0472c62442493b22d81d5b834870cfffb7747a6de9cf8a989c329059ce67d7ec6f816d092128b7902
║  070b32568993a4b6c7d4dbe2f83643486c77838c9baed0d9ff0a35def1fc5781b2b5c7d9f8393d5f86a3fa1113355c6a7bf6383c424d7ba1b3eb49505c5f67b3
║  bdc8cf00000000000000000d191e252b323a43
╚═══ 1 ═══╝
*)
