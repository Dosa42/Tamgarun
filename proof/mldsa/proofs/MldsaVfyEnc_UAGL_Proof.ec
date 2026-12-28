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
