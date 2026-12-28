(*
UAGL ─ MldsaKeyEnc_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* pack_pk and pack_sk of ML-DSA-87 and ML-DSA-65: the bytes written are those
   of FIPS 204, pkEncode and skEncode (Algorithms 22 and 24).

   seg            the first o bytes of a[0, N) are the list L, the memory
                  outside a[0, N) is unchanged
   vout           the first i polynomials of the vector at t satisfy P
   frL            only the listed regions have changed
   pkE, pkD, skE, skD   the results of pkEncode, pkDecode, skEncode, skDecode *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* A region filled from its start                                             *)

lemma bytes_cat m a k l : 0 <= k => 0 <= l => bytes m a (k + l) = bytes m a k ++ bytes m (a + k) l.
proof.
move=> hk hl; rewrite /bytes mkseq_add //; congr; apply eq_in_mkseq => j hj /=.
by rewrite /bat; congr; ring.
qed.

lemma size_bytes m a n : 0 <= n => size (bytes m a n) = n.
proof. by move=> hn; rewrite /bytes size_mkseq /#. qed.

lemma bytes_part m a N o l : 0 <= o => 0 <= l => o + l <= N =>
  take l (drop o (bytes m a N)) = bytes m (a + o) l.
proof.
move=> ho hl h; have ->: N = o + (l + (N - o - l)) by ring.
rewrite bytes_cat 1,2:/# drop_size_cat 1:size_bytes // bytes_cat 1,2:/#.
by rewrite take_size_cat 1:size_bytes.
qed.

op [opaque] seg (m0 m : global_mem_t) (a N o : int) (L : W8.t list) =
  frameN m0 m a N /\ 0 <= o /\ bytes m a o = L.

lemma seg0 m a N : seg m m a N 0 [].
proof. by rewrite /seg /bytes mkseq0 /frameN. qed.

lemma seg_step m0 m m' a N o l L L' : seg m0 m a N o L => frameN m m' (a + o) l => bytes m' (a + o) l = L' =>
  0 <= l => o + l <= N => seg m0 m' a N (o + l) (L ++ L').
proof.
rewrite /seg => -[hf [ho hL]] hf' hL' hl h; split; first by move=> x hx; rewrite hf' 1:/# hf.
split; first by smt().
rewrite bytes_cat // hL' -hL; congr; apply eq_in_mkseq => j hj.
by rewrite /bat /loadW8 hf' /#.
qed.

lemma seg_fr m0 m a N o L : seg m0 m a N o L => frameN m0 m a N.
proof. by rewrite /seg. qed.

lemma seg_end m0 m a N L : seg m0 m a N N L => bytes m a N = L /\ frameN m0 m a N.
proof. by rewrite /seg. qed.

(* a loop that appends the list F i in step i                                 *)
lemma flat_step (L0 : W8.t list) (F : int -> W8.t list) i : 0 <= i =>
  (L0 ++ flatten (mkseq F i)) ++ F i = L0 ++ flatten (mkseq F (i + 1)).
proof. by move=> hi; rewrite mkseqS // -cats1 flatten_cat flatten_seq1 catA. qed.

lemma flat0 (L0 : W8.t list) (F : int -> W8.t list) : L0 ++ flatten (mkseq F 0) = L0.
proof. by rewrite mkseq0 flatten_nil cats0. qed.

lemma pack_step m0 m m' a N o c i L0 F : seg m0 m a N (o + c * i) (L0 ++ flatten (mkseq F i)) =>
  frameN m m' (a + (o + c * i)) c => bytes m' (a + (o + c * i)) c = F i => 0 <= i => 0 <= c => o + c * i + c <= N =>
  seg m0 m' a N (o + c * (i + 1)) (L0 ++ flatten (mkseq F (i + 1))).
proof.
move=> h hf hb hi hc hN; rewrite -flat_step //; have ->: o + c * (i + 1) = o + c * i + c by ring.
by apply (seg_step _ m _ _ _ _ _ _ _ h).
qed.

(* the source of a packing loop has not changed                               *)
lemma seg_vec m0 m a N o L t k j : seg m0 m a N o L => disjN a N t (1024 * k) => 0 <= j < k =>
  coefs_at m (t + 1024 * j) = vec_at m0 t j.
proof. by move=> /seg_fr hf hd hj; rewrite -(vec_frameN m0 m a N t k j) // /vec_at. qed.

(* one copied byte                                                            *)
lemma copy_step m0 m a N o L0 s n i : seg m0 m a N (o + i) (L0 ++ bytes m0 s i) => disjN a N s n =>
  0 <= i < n => 0 <= o => o + i + 1 <= N =>
  seg m0 (storeW8 m (a + (o + i)) (loadW8 m (s + i))) a N (o + (i + 1)) (L0 ++ bytes m0 s (i + 1)).
proof.
move=> h hd hi ho hN; have hf := seg_fr _ _ _ _ _ _ h.
have ->: L0 ++ bytes m0 s (i + 1) = (L0 ++ bytes m0 s i) ++ [bat m0 s i].
+ by rewrite bytes_cat 1,2:/# catA; congr; rewrite /bytes mkseq1 /bat.
have ->: o + (i + 1) = o + i + 1 by ring.
apply (seg_step _ m _ _ _ _ 1 _ _ h) => //.
+ by move=> x hx; rewrite storeW8E get_setE ifF /#.
rewrite /bytes mkseq1 /bat /loadW8 storeW8E get_setE /= hf //.
by move: hd; rewrite /disjN /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Offsets                                                                    *)

lemma offb (p i : W64.t) (o n N : int) : to_uint i < n => 0 <= o => o + n <= N => N <= 65536 =>
  to_uint p + N <= 18446744073709551616 =>
     to_uint (u_add (W64.of_int o) i) = o + to_uint i
  /\ u_addr8 p (u_add (W64.of_int o) i) = to_uint p + (o + to_uint i).
proof.
move=> hi ho hN h hp; have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp p.
have eo: to_uint (W64.of_int o) = o by rewrite to_uint_small //=; smt().
have e: to_uint (u_add (W64.of_int o) i) = o + to_uint i by rewrite uaddv eo /#.
by rewrite addr8 e // /#.
qed.

lemma offp (p i : W64.t) (o c k N : int) : to_uint i < k => 0 <= o => 0 < c => k <= 8 => o + c * k <= N => N <= 65536 =>
  to_uint p + N <= 18446744073709551616 =>
     o + c * to_uint i + c <= N
  /\ to_uint (u_add (W64.of_int o) (u_mul i (W64.of_int c))) = o + c * to_uint i
  /\ to_uint (u_lea8 p (u_add (W64.of_int o) (u_mul i (W64.of_int c)))) = to_uint p + (o + c * to_uint i).
proof.
move=> hi ho hc hk hN h hp; have h0 := W64.to_uint_cmp i; have h1 := W64.to_uint_cmp p.
have hl: c * to_uint i + c <= c * k.
+ have ->: c * to_uint i + c = c * (to_uint i + 1) by ring.
  by apply ler_wpmul2l => /#.
have hz: 0 <= c * to_uint i by apply mulr_ge0 => /#.
have eo: to_uint (W64.of_int o) = o by rewrite to_uint_small //=; smt().
have hc2: c <= c * k by have := ler_wpmul2l c _ 1 k _; smt().
have ec: to_uint (W64.of_int c) = c by rewrite to_uint_small //=; smt().
have em: to_uint (u_mul i (W64.of_int c)) = c * to_uint i.
+ by rewrite /u_mul W64.to_uintM_small ec /= mulzC //; smt().
have e: to_uint (u_add (W64.of_int o) (u_mul i (W64.of_int c))) = o + c * to_uint i by rewrite uaddv em eo /#.
split; first by smt().
by split => //; rewrite /u_lea8 W64.to_uintD_small e //; smt(modulusE).
qed.

lemma smull_mul (i : W64.t) (c : int) : to_uint i < 16 => 0 <= c < 65536 =>
  u_smull i (W64.of_int c) = u_mul i (W64.of_int c).
proof.
move=> hi hc; have h0 := W64.to_uint_cmp i; rewrite -{1}(W64.to_uintK i) smull_of 1,2:/#.
by rewrite -W64.of_intM W64.to_uintK.
qed.

(* ------------------------------------------------------------------------- *)
(* A vector written polynomial by polynomial                                  *)

op [opaque] vout (P : int -> W32.t Array256.t -> bool) (m0 m : global_mem_t) (t k i : int) =
  frameN m0 m t (1024 * k) /\ forall j, 0 <= j < i => P j (vec_at m t j).

lemma vout0 P m t k : vout P m m t k 0.
proof. by rewrite /vout /frameN /#. qed.

lemma vout_fr P m0 m t k i : vout P m0 m t k i => frameN m0 m t (1024 * k).
proof. by rewrite /vout. qed.

lemma voutS P m0 m m' t k i : vout P m0 m t k i => 0 <= i < k => frameN m m' (t + 1024 * i) 1024 =>
  P i (vec_at m' t i) => vout P m0 m' t k (i + 1).
proof.
rewrite /vout => -[hf h] hi hf' hP; split; first by move=> x hx; rewrite hf' 1:/# hf.
move=> j hj; case: (j = i) => [-> // | hne]; have := h j _; first by smt().
suff ->: vec_at m' t j = vec_at m t j by done.
by apply (coefs_frameN _ _ (t + 1024 * i) 1024) => // /#.
qed.

lemma vout_end P m0 m t k : vout P m0 m t k k =>
  (forall j, 0 <= j < k => P j (vec_at m t j)) /\ frameN m0 m t (1024 * k).
proof. by rewrite /vout. qed.

lemma vec_keep (P : int -> W32.t Array256.t -> bool) m m' a n t k :
  (forall j, 0 <= j < k => P j (vec_at m t j)) => frameN m m' a n => disjN a n t (1024 * k) =>
  forall j, 0 <= j < k => P j (vec_at m' t j).
proof. by move=> h hf hd j hj; rewrite (vec_frameN m m' a n t k j) // h. qed.

(* ------------------------------------------------------------------------- *)
(* Several regions                                                            *)

op outs (rs : (int * int) list) (x : int) : bool = all (fun (r : int * int) => !(r.`1 <= x < r.`1 + r.`2)) rs.

op frL (m0 m : global_mem_t) (rs : (int * int) list) : bool = forall x, outs rs x => m.[x] = m0.[x].

(* pairwise disjoint                                                          *)
op pdisj (rs : (int * int) list) : bool =
  with rs = []     => true
  with rs = r :: q => all (fun (t : int * int) => disjN r.`1 r.`2 t.`1 t.`2) q /\ pdisj q.

lemma frL1 m0 m a n : frameN m0 m a n => frL m0 m [(a, n)].
proof. by move=> h x; rewrite /outs /= => hx; apply h. qed.

lemma frL_step m0 m m' rs a n : frL m0 m rs => frameN m m' a n => frL m0 m' ((a, n) :: rs).
proof. by move=> h hf x; rewrite /outs /= => -[h1 h2]; rewrite hf // h. qed.

lemma frL_keep m0 m rs s n : frL m0 m rs => all (fun (r : int * int) => disjN r.`1 r.`2 s n) rs =>
  forall x, s <= x < s + n => m.[x] = m0.[x].
proof.
move=> h ha x hx; apply h; rewrite /outs allP => r hr /=.
by move: ha; rewrite allP => /(_ r hr) /=; rewrite /disjN /#.
qed.

(* ------------------------------------------------------------------------- *)
(* The specification, ML-DSA-87                                               *)

op pkE_87 (rho : MLDSA87.Bytes32.t) (t1 : MLDSA87.PolyKVec.polykvec) : MLDSA87.BytesPK.t =
  MLDSA87.BytesPK.of_list (MLDSA87.Bytes32.to_list rho ++
    flatten (map (fun p => MLDSA87.SimpleBitPack p 1023) (MLDSA87.KArray.to_list t1))).

op pkD_87 (pk : MLDSA87.BytesPK.t) : MLDSA87.Bytes32.t * MLDSA87.PolyKVec.polykvec =
  (MLDSA87.Bytes32.of_list (take 32 (MLDSA87.BytesPK.to_list pk)),
   MLDSA87.KArray.init (fun i =>
     MLDSA87.SimpleBitUnpack (take 320 (drop (320 * i + 32) (MLDSA87.BytesPK.to_list pk))) 1023)).

lemma pkEncode_87 rho t1 :
  phoare [ MLDSA87.PkEncDec.pkEncode : arg = (rho, t1) ==> res = pkE_87 rho t1 ] = 1%r.
proof. by conseq (MLDSA87.pkEncode_corr rho t1). qed.

lemma pkDecode_87 pk : phoare [ MLDSA87.PkEncDec.pkDecode : arg = pk ==> res = pkD_87 pk ] = 1%r.
proof. by conseq (MLDSA87.pkDecode_corr pk) => // &hr _ [a b] /=; rewrite /pkD_87. qed.

(* ------------------------------------------------------------------------- *)
(* The specification, ML-DSA-65                                               *)

op pkE_65 (rho : MLDSA65.Bytes32.t) (t1 : MLDSA65.PolyKVec.polykvec) : MLDSA65.BytesPK.t =
  MLDSA65.BytesPK.of_list (MLDSA65.Bytes32.to_list rho ++
    flatten (map (fun p => MLDSA65.SimpleBitPack p 1023) (MLDSA65.KArray.to_list t1))).

op pkD_65 (pk : MLDSA65.BytesPK.t) : MLDSA65.Bytes32.t * MLDSA65.PolyKVec.polykvec =
  (MLDSA65.Bytes32.of_list (take 32 (MLDSA65.BytesPK.to_list pk)),
   MLDSA65.KArray.init (fun i =>
     MLDSA65.SimpleBitUnpack (take 320 (drop (320 * i + 32) (MLDSA65.BytesPK.to_list pk))) 1023)).

lemma pkEncode_65 rho t1 :
  phoare [ MLDSA65.PkEncDec.pkEncode : arg = (rho, t1) ==> res = pkE_65 rho t1 ] = 1%r.
proof. by conseq (MLDSA65.pkEncode_corr rho t1). qed.

lemma pkDecode_65 pk : phoare [ MLDSA65.PkEncDec.pkDecode : arg = pk ==> res = pkD_65 pk ] = 1%r.
proof. by conseq (MLDSA65.pkDecode_corr pk) => // &hr _ [a b] /=; rewrite /pkD_65. qed.

(* ------------------------------------------------------------------------- *)
(* The packing functions of one polynomial, as Hoare triples                  *)

hoare t1pack_87_s (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  UMldsa87.f_polyt1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
    reps (coefs_at _m (to_uint _a)) _p 0 1023 /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 320 = MLDSA87.SimpleBitPack _p 1023 /\ frameN _m Glob.mem (to_uint _r) 320 /\ UGhost.safe.
proof.
conseq (polyt1_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t1P_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t1P_87 _ _ _ hp.
qed.

hoare t0pack_87_s (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  UMldsa87.f_polyt0_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
    reps (coefs_at _m (to_uint _a)) _p (-4095) 4096 /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 416 = MLDSA87.BitPack _p 4095 4096 /\ frameN _m Glob.mem (to_uint _r) 416 /\ UGhost.safe.
proof.
conseq (polyt0_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t0P_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t0P_87 _ _ _ hp.
qed.

hoare etapack_87_s (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  UMldsa87.f_polyeta_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 96 (to_uint _a) 1024 /\
    reps (coefs_at _m (to_uint _a)) _p (-2) 2 /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 96 = MLDSA87.BitPack _p Params87.Eta Params87.Eta /\
        frameN _m Glob.mem (to_uint _r) 96 /\ UGhost.safe.
proof.
conseq (polyeta_pack_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := etaP_87 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := etaP_87 _ _ _ hp.
qed.

hoare t1pack_65_s (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  UMldsa65.f_mldsa65_polyt1_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 320 (to_uint _a) 1024 /\
    reps (coefs_at _m (to_uint _a)) _p 0 1023 /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 320 = MLDSA65.SimpleBitPack _p 1023 /\ frameN _m Glob.mem (to_uint _r) 320 /\ UGhost.safe.
proof.
conseq (polyt1_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t1P_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t1P_65 _ _ _ hp.
qed.

hoare t0pack_65_s (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  UMldsa65.f_mldsa65_polyt0_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 416 (to_uint _a) 1024 /\
    reps (coefs_at _m (to_uint _a)) _p (-4095) 4096 /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 416 = MLDSA65.BitPack _p 4095 4096 /\ frameN _m Glob.mem (to_uint _r) 416 /\ UGhost.safe.
proof.
conseq (polyt0_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := t0P_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := t0P_65 _ _ _ hp.
qed.

hoare etapack_65_s (_r _a : W64.t) (_m : global_mem_t) (_p : poly) :
  UMldsa65.f_mldsa65_polyeta_pack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _a /\
    to_uint _r + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 128 (to_uint _a) 1024 /\
    reps (coefs_at _m (to_uint _a)) _p (-4) 4 /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 128 = MLDSA65.BitPack _p Params65.Eta Params65.Eta /\
        frameN _m Glob.mem (to_uint _r) 128 /\ UGhost.safe.
proof.
conseq (polyeta_pack_65_h _r _a _m) => //.
+ by move=> &hr [#] -> -> -> ha hr hd hp hs; have [h1 _] := etaP_65 _ _ _ hp.
by move=> &hr [#] _ _ _ _ _ _ hp _; have [_ <-] := etaP_65 _ _ _ hp.
qed.

op skE_87 (rho k : MLDSA87.Bytes32.t) (tr : MLDSA87.Bytes64.t) (s1 : MLDSA87.PolyLVec.polylvec)
          (s2 t0 : MLDSA87.PolyKVec.polykvec) : MLDSA87.BytesSK.t =
  MLDSA87.BytesSK.of_list (MLDSA87.Bytes32.to_list rho ++ MLDSA87.Bytes32.to_list k ++ MLDSA87.Bytes64.to_list tr ++
    flatten (map (fun p => MLDSA87.BitPack p Params87.Eta Params87.Eta) (MLDSA87.LArray.to_list s1)) ++
    flatten (map (fun p => MLDSA87.BitPack p Params87.Eta Params87.Eta) (MLDSA87.KArray.to_list s2)) ++
    flatten (map (fun p => MLDSA87.BitPack p 4095 4096) (MLDSA87.KArray.to_list t0))).

op skD_87 (sk : MLDSA87.BytesSK.t) : MLDSA87.Bytes32.t * MLDSA87.Bytes32.t * MLDSA87.Bytes64.t *
    MLDSA87.PolyLVec.polylvec * MLDSA87.PolyKVec.polykvec * MLDSA87.PolyKVec.polykvec =
  let l = MLDSA87.BytesSK.to_list sk in
  (MLDSA87.Bytes32.of_list (take 32 l), MLDSA87.Bytes32.of_list (take 32 (drop 32 l)), MLDSA87.Bytes64.of_list (take 64 (drop 64 l)),
   MLDSA87.LArray.init (fun i => MLDSA87.BitUnpack (take 96 (drop (128 + 96 * i) l)) Params87.Eta Params87.Eta),
   MLDSA87.KArray.init (fun i => MLDSA87.BitUnpack (take 96 (drop (800 + 96 * i) l)) Params87.Eta Params87.Eta),
   MLDSA87.KArray.init (fun i => MLDSA87.BitUnpack (take 416 (drop (1568 + 416 * i) l)) 4095 4096)).

lemma skEncode_87 rho k tr s1 s2 t0 :
  phoare [ MLDSA87.SkEncDec.skEncode : arg = (rho, k, tr, s1, s2, t0) ==> res = skE_87 rho k tr s1 s2 t0 ] = 1%r.
proof. by conseq (MLDSA87.skEncode_corr rho k tr s1 s2 t0). qed.

lemma skDecode_87 sk : phoare [ MLDSA87.SkEncDec.skDecode : arg = sk ==> res = skD_87 sk ] = 1%r.
proof.
conseq (MLDSA87.skDecode_corr sk) => // &hr _ [a b c d e f] /=; rewrite /skD_87 /=.
have h1: forall i, i * 768 %/ 8 = 96 * i by move=> i; smt().
have h2: forall i, i * 96 = 96 * i by move=> i; ring.
have h3: forall i, i * 416 = 416 * i by move=> i; ring.
rewrite /MLDSA87.Eta /MLDSA87.kvec /MLDSA87.lvec /Params87.Eta /Params87.kvec /Params87.lvec /=.
have ->: (fun (i : int) => MLDSA87.BitUnpack (take 96 (drop (128 + i * 768 %/ 8) (MLDSA87.BytesSK.to_list sk))) 2 2) =
         (fun (i : int) => MLDSA87.BitUnpack (take 96 (drop (128 + 96 * i) (MLDSA87.BytesSK.to_list sk))) 2 2).
+ by apply fun_ext => i /=; rewrite h1.
have ->: (fun (i : int) => MLDSA87.BitUnpack (take 96 (drop (800 + i * 96) (MLDSA87.BytesSK.to_list sk))) 2 2) =
         (fun (i : int) => MLDSA87.BitUnpack (take 96 (drop (800 + 96 * i) (MLDSA87.BytesSK.to_list sk))) 2 2).
+ by apply fun_ext => i /=; rewrite h2.
have ->: (fun (i : int) => MLDSA87.BitUnpack (take 416 (drop (1568 + i * 416) (MLDSA87.BytesSK.to_list sk))) 4095 4096) =
         (fun (i : int) => MLDSA87.BitUnpack (take 416 (drop (1568 + 416 * i) (MLDSA87.BytesSK.to_list sk))) 4095 4096).
+ by apply fun_ext => i /=; rewrite h3.
done.
qed.

(* ------------------------------------------------------------------------- *)
(* pack_pk, ML-DSA-87                                                         *)

hoare pack_pk_87_h (_pk _rho _t1 : W64.t) (_m : global_mem_t) (_t : MLDSA87.PolyKVec.polykvec) :
  UMldsa87Enc.f_pack_pk :
    v_pk = _pk /\ v_rho = _rho /\ v_t1 = _t1 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _pk + 2592 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 8 /\
    disjN (to_uint _pk) 2592 (to_uint _rho) 32 /\ disjN (to_uint _pk) 2592 (to_uint _t1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t1) j) (MLDSA87.KArray."_.[_]" _t j) 0 1023)
    ==>
    bytes Glob.mem (to_uint _pk) 2592 = bytes _m (to_uint _rho) 32 ++
      flatten (mkseq (fun j => MLDSA87.SimpleBitPack (MLDSA87.KArray."_.[_]" _t j) 1023) 8) /\
    frameN _m Glob.mem (to_uint _pk) 2592 /\ UGhost.safe.
proof.
proc.
seq 2 : (v_pk = _pk /\ v_t1 = _t1 /\ UGhost.safe /\ to_uint _pk + 2592 <= 18446744073709551616 /\ okv _t1 8 /\
    disjN (to_uint _pk) 2592 (to_uint _t1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t1) j) (MLDSA87.KArray."_.[_]" _t j) 0 1023) /\
    seg _m Glob.mem (to_uint _pk) 2592 32 (bytes _m (to_uint _rho) 32)).
+ while (v_pk = _pk /\ v_rho = _rho /\ v_t1 = _t1 /\ UGhost.safe /\
    to_uint _pk + 2592 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 8 /\
    disjN (to_uint _pk) 2592 (to_uint _rho) 32 /\ disjN (to_uint _pk) 2592 (to_uint _t1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t1) j) (MLDSA87.KArray."_.[_]" _t j) 0 1023) /\
    to_uint v_i <= 32 /\ seg _m Glob.mem (to_uint _pk) 2592 (to_uint v_i) (bytes _m (to_uint _rho) (to_uint v_i))).
  + auto => /> &hr hs h1 h2 hv hd1 hd2 hr hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
    have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
    have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
    rewrite !addr8 1,2:/# ei trunc_zext8; split; first by smt().
    split; first by smt().
    by have /= h := copy_step _m Glob.mem{hr} (to_uint _pk) 2592 0 [] (to_uint _rho) 32 (to_uint v_i{hr}); apply h => // /#.
  auto => /> &hr hs h1 h2 hv hd1 hd2 hr; split; first by rewrite /bytes mkseq0; apply seg0.
  move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
  by move: hsg; rewrite e.
while (v_pk = _pk /\ v_t1 = _t1 /\ UGhost.safe /\ to_uint _pk + 2592 <= 18446744073709551616 /\ okv _t1 8 /\
    disjN (to_uint _pk) 2592 (to_uint _t1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t1) j) (MLDSA87.KArray."_.[_]" _t j) 0 1023) /\
    to_uint v_i <= 8 /\ seg _m Glob.mem (to_uint _pk) 2592 (32 + 320 * to_uint v_i) (bytes _m (to_uint _rho) 32 ++
      flatten (mkseq (fun j => MLDSA87.SimpleBitPack (MLDSA87.KArray."_.[_]" _t j) 1023) (to_uint v_i)))).
+ wp; ecall (t1pack_87_s (u_lea8 v_pk (u_add (W64.of_int 32) (u_mul v_i (W64.of_int 320)))) (u_leas v_t1 v_i 10) Glob.mem
               (MLDSA87.KArray."_.[_]" _t (to_uint v_i))).
  auto => /> &hr hs h1 hv hd hr hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t1 v_i{hr} 8 hv _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _pk v_i{hr} 32 320 8 2592 hi' _ _ _ _ _ h1 => //.
  rewrite e1 e2 e3 ei; split.
  + have := hr (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 8 _ hsg hd) 1:/# /reps => -[-> hb].
    by move: hd; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
auto => /> &hr hs h1 hv hd hr hsg; split; first by rewrite flat0.
move=> mem safe i hn _ hi hsg2; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
by move: hsg2; rewrite e /= => /seg_end [-> hf].
qed.

(* ------------------------------------------------------------------------- *)
(* pack_sk, ML-DSA-87                                                         *)

lemma pack_sk_87_a (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA87.PolyLVec.polylvec) (_p2 _p0 : MLDSA87.PolyKVec.polykvec) :
  to_uint _sk + 4896 <= 18446744073709551616 => to_uint _rho + 32 <= 18446744073709551616 =>
  to_uint _K + 32 <= 18446744073709551616 => to_uint _tr + 64 <= 18446744073709551616 =>
  okv _t0 8 => okv _s1 7 => okv _s2 8 =>
  disjN (to_uint _sk) 4896 (to_uint _rho) 32 => disjN (to_uint _sk) 4896 (to_uint _K) 32 =>
  disjN (to_uint _sk) 4896 (to_uint _tr) 64 => disjN (to_uint _sk) 4896 (to_uint _t0) 8192 =>
  disjN (to_uint _sk) 4896 (to_uint _s1) 7168 => disjN (to_uint _sk) 4896 (to_uint _s2) 8192 =>
  (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _t0) j) (MLDSA87.KArray."_.[_]" _p0 j) (-4095) 4096) =>
  (forall j, 0 <= j < 7 => reps (vec_at _m (to_uint _s1) j) (MLDSA87.LArray."_.[_]" _p1 j) (-2) 2) =>
  (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _s2) j) (MLDSA87.KArray."_.[_]" _p2 j) (-2) 2) =>
  hoare [ UMldsa87Enc.f_pack_sk :
    v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _sk) 4896 = bytes _m (to_uint _rho) 32 ++ bytes _m (to_uint _K) 32 ++
        bytes _m (to_uint _tr) 64 ++
      flatten (mkseq (fun j => MLDSA87.BitPack (MLDSA87.LArray."_.[_]" _p1 j) Params87.Eta Params87.Eta) 7) ++
      flatten (mkseq (fun j => MLDSA87.BitPack (MLDSA87.KArray."_.[_]" _p2 j) Params87.Eta Params87.Eta) 8) ++
      flatten (mkseq (fun j => MLDSA87.BitPack (MLDSA87.KArray."_.[_]" _p0 j) 4095 4096) 8) /\
    frameN _m Glob.mem (to_uint _sk) 4896 /\ UGhost.safe ].
proof.
move=> hsk hrho hK htr ht0 hs1 hs2 d1 d2 d3 d4 d5 d6 r0 r1 r2.
have [LA eA] : exists l, l = bytes _m (to_uint _rho) 32 by exists (bytes _m (to_uint _rho) 32).
have [LB eB] : exists l, l = LA ++ bytes _m (to_uint _K) 32 by exists (LA ++ bytes _m (to_uint _K) 32).
have [LC eC] : exists l, l = LB ++ bytes _m (to_uint _tr) 64 by exists (LB ++ bytes _m (to_uint _tr) 64).
have [LD eD] : exists l, l = LC ++ flatten (mkseq (fun j =>
    MLDSA87.BitPack (MLDSA87.LArray."_.[_]" _p1 j) Params87.Eta Params87.Eta) 7)
    by exists (LC ++ flatten (mkseq (fun j =>
    MLDSA87.BitPack (MLDSA87.LArray."_.[_]" _p1 j) Params87.Eta Params87.Eta) 7)).
have [LE eE] : exists l, l = LD ++ flatten (mkseq (fun j =>
    MLDSA87.BitPack (MLDSA87.KArray."_.[_]" _p2 j) Params87.Eta Params87.Eta) 8)
    by exists (LD ++ flatten (mkseq (fun j =>
    MLDSA87.BitPack (MLDSA87.KArray."_.[_]" _p2 j) Params87.Eta Params87.Eta) 8)).
proc.
seq 3 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4896 32 LA).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 32 /\
      seg _m Glob.mem (to_uint _sk) 4896 (0 + to_uint v_i) ([] ++ bytes _m (to_uint _rho) (to_uint v_i))); last first.
  + auto => /> *; split; first by rewrite /bytes mkseq0 ?cats0 /=; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eA.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  by have /= h := copy_step _m Glob.mem{hr} (to_uint _sk) 4896 0 [] (to_uint _rho) 32 (to_uint v_i{hr}); apply h => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4896 64 LB).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 32 /\
      seg _m Glob.mem (to_uint _sk) 4896 (32 + to_uint v_i) (LA ++ bytes _m (to_uint _K) (to_uint v_i))); last first.
  + auto => /> *; split; first by rewrite /bytes mkseq0 ?cats0 /=; done.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eB.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 32 32 4896 hi' _ _ _ hsk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  by have /= h := copy_step _m Glob.mem{hr} (to_uint _sk) 4896 32 LA (to_uint _K) 32 (to_uint v_i{hr}); apply h => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4896 128 LC).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 64 /\
      seg _m Glob.mem (to_uint _sk) 4896 (64 + to_uint v_i) (LB ++ bytes _m (to_uint _tr) (to_uint v_i))); last first.
  + auto => /> *; split; first by rewrite /bytes mkseq0 ?cats0 /=; done.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 64 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eC.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 64 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 64 64 4896 hi' _ _ _ hsk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  by have /= h := copy_step _m Glob.mem{hr} (to_uint _sk) 4896 64 LB (to_uint _tr) 64 (to_uint v_i{hr}); apply h => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4896 (128 + 96 * 7) LD).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 7 /\
      seg _m Glob.mem (to_uint _sk) 4896 (128 + 96 * to_uint v_i) (LC ++ flatten (mkseq (fun j =>
          MLDSA87.BitPack (MLDSA87.LArray."_.[_]" _p1 j) Params87.Eta Params87.Eta) (to_uint v_i)))); last first.
  + auto => /> *; split; first by rewrite flat0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 7 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eD.
  wp; ecall (etapack_87_s (u_lea8 v_sk (u_add (W64.of_int 128) (u_mul v_i (W64.of_int 96)))) (u_leas v_s1 v_i 10) Glob.mem (MLDSA87.LArray."_.[_]" _p1 (to_uint v_i))).
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s1 v_i{hr} 7 hs1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 128 96 7 4896 hi' _ _ _ _ _ hsk => //.
  rewrite e1 e2 e3 ei; split.
  + have := r1 (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 7 _ hsg d5) 1:/# /reps => -[-> hb].
    by move: d5; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4896 (800 + 96 * 8) LE).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 8 /\
      seg _m Glob.mem (to_uint _sk) 4896 (800 + 96 * to_uint v_i) (LD ++ flatten (mkseq (fun j =>
          MLDSA87.BitPack (MLDSA87.KArray."_.[_]" _p2 j) Params87.Eta Params87.Eta) (to_uint v_i)))); last first.
  + auto => /> *; split; first by rewrite flat0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eE.
  wp; ecall (etapack_87_s (u_lea8 v_sk (u_add (W64.of_int 800) (u_mul v_i (W64.of_int 96)))) (u_leas v_s2 v_i 10) Glob.mem (MLDSA87.KArray."_.[_]" _p2 (to_uint v_i))).
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s2 v_i{hr} 8 hs2 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 800 96 8 4896 hi' _ _ _ _ _ hsk => //.
  rewrite e1 e2 e3 ei; split.
  + have := r2 (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 8 _ hsg d6) 1:/# /reps => -[-> hb].
    by move: d6; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4896 (1568 + 416 * 8) (LE ++ flatten (mkseq (fun j =>
    MLDSA87.BitPack (MLDSA87.KArray."_.[_]" _p0 j) 4095 4096) 8))).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 8 /\
      seg _m Glob.mem (to_uint _sk) 4896 (1568 + 416 * to_uint v_i) (LE ++ flatten (mkseq (fun j =>
          MLDSA87.BitPack (MLDSA87.KArray."_.[_]" _p0 j) 4095 4096) (to_uint v_i)))); last first.
  + auto => /> *; split; first by rewrite flat0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e .
  wp; ecall (t0pack_87_s (u_lea8 v_sk (u_add (W64.of_int 1568) (u_mul v_i (W64.of_int 416)))) (u_leas v_t0 v_i 10) Glob.mem (MLDSA87.KArray."_.[_]" _p0 (to_uint v_i))).
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t0 v_i{hr} 8 ht0 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 1568 416 8 4896 hi' _ _ _ _ _ hsk => //.
  rewrite e1 e2 e3 ei; split.
  + have := r0 (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 8 _ hsg d4) 1:/# /reps => -[-> hb].
    by move: d4; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
by skip => /> &hr hs hsg; have [h1 h2] := seg_end _ _ _ _ _ hsg; rewrite h1 h2 eE eD eC eB eA.
qed.

op skE_65 (rho k : MLDSA65.Bytes32.t) (tr : MLDSA65.Bytes64.t) (s1 : MLDSA65.PolyLVec.polylvec)
          (s2 t0 : MLDSA65.PolyKVec.polykvec) : MLDSA65.BytesSK.t =
  MLDSA65.BytesSK.of_list (MLDSA65.Bytes32.to_list rho ++ MLDSA65.Bytes32.to_list k ++ MLDSA65.Bytes64.to_list tr ++
    flatten (map (fun p => MLDSA65.BitPack p Params65.Eta Params65.Eta) (MLDSA65.LArray.to_list s1)) ++
    flatten (map (fun p => MLDSA65.BitPack p Params65.Eta Params65.Eta) (MLDSA65.KArray.to_list s2)) ++
    flatten (map (fun p => MLDSA65.BitPack p 4095 4096) (MLDSA65.KArray.to_list t0))).

op skD_65 (sk : MLDSA65.BytesSK.t) : MLDSA65.Bytes32.t * MLDSA65.Bytes32.t * MLDSA65.Bytes64.t *
    MLDSA65.PolyLVec.polylvec * MLDSA65.PolyKVec.polykvec * MLDSA65.PolyKVec.polykvec =
  let l = MLDSA65.BytesSK.to_list sk in
  (MLDSA65.Bytes32.of_list (take 32 l), MLDSA65.Bytes32.of_list (take 32 (drop 32 l)), MLDSA65.Bytes64.of_list (take 64 (drop 64 l)),
   MLDSA65.LArray.init (fun i => MLDSA65.BitUnpack (take 128 (drop (128 + 128 * i) l)) Params65.Eta Params65.Eta),
   MLDSA65.KArray.init (fun i => MLDSA65.BitUnpack (take 128 (drop (768 + 128 * i) l)) Params65.Eta Params65.Eta),
   MLDSA65.KArray.init (fun i => MLDSA65.BitUnpack (take 416 (drop (1536 + 416 * i) l)) 4095 4096)).

lemma skEncode_65 rho k tr s1 s2 t0 :
  phoare [ MLDSA65.SkEncDec.skEncode : arg = (rho, k, tr, s1, s2, t0) ==> res = skE_65 rho k tr s1 s2 t0 ] = 1%r.
proof. by conseq (MLDSA65.skEncode_corr rho k tr s1 s2 t0). qed.

lemma skDecode_65 sk : phoare [ MLDSA65.SkEncDec.skDecode : arg = sk ==> res = skD_65 sk ] = 1%r.
proof.
conseq (MLDSA65.skDecode_corr sk) => // &hr _ [a b c d e f] /=; rewrite /skD_65 /=.
have h1: forall i, i * 1024 %/ 8 = 128 * i by move=> i; smt().
have h2: forall i, i * 128 = 128 * i by move=> i; ring.
have h3: forall i, i * 416 = 416 * i by move=> i; ring.
rewrite /MLDSA65.Eta /MLDSA65.kvec /MLDSA65.lvec /Params65.Eta /Params65.kvec /Params65.lvec /=.
have ->: (fun (i : int) => MLDSA65.BitUnpack (take 128 (drop (128 + i * 1024 %/ 8) (MLDSA65.BytesSK.to_list sk))) 4 4) =
         (fun (i : int) => MLDSA65.BitUnpack (take 128 (drop (128 + 128 * i) (MLDSA65.BytesSK.to_list sk))) 4 4).
+ by apply fun_ext => i /=; rewrite h1.
have ->: (fun (i : int) => MLDSA65.BitUnpack (take 128 (drop (768 + i * 128) (MLDSA65.BytesSK.to_list sk))) 4 4) =
         (fun (i : int) => MLDSA65.BitUnpack (take 128 (drop (768 + 128 * i) (MLDSA65.BytesSK.to_list sk))) 4 4).
+ by apply fun_ext => i /=; rewrite h2.
have ->: (fun (i : int) => MLDSA65.BitUnpack (take 416 (drop (1536 + i * 416) (MLDSA65.BytesSK.to_list sk))) 4095 4096) =
         (fun (i : int) => MLDSA65.BitUnpack (take 416 (drop (1536 + 416 * i) (MLDSA65.BytesSK.to_list sk))) 4095 4096).
+ by apply fun_ext => i /=; rewrite h3.
done.
qed.

(* ------------------------------------------------------------------------- *)
(* pack_pk, ML-DSA-65                                                         *)

hoare pack_pk_65_h (_pk _rho _t1 : W64.t) (_m : global_mem_t) (_t : MLDSA65.PolyKVec.polykvec) :
  UMldsa65Enc.f_mldsa65_pack_pk :
    v_pk = _pk /\ v_rho = _rho /\ v_t1 = _t1 /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _pk + 1952 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 6 /\
    disjN (to_uint _pk) 1952 (to_uint _rho) 32 /\ disjN (to_uint _pk) 1952 (to_uint _t1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t1) j) (MLDSA65.KArray."_.[_]" _t j) 0 1023)
    ==>
    bytes Glob.mem (to_uint _pk) 1952 = bytes _m (to_uint _rho) 32 ++
      flatten (mkseq (fun j => MLDSA65.SimpleBitPack (MLDSA65.KArray."_.[_]" _t j) 1023) 6) /\
    frameN _m Glob.mem (to_uint _pk) 1952 /\ UGhost.safe.
proof.
proc.
seq 2 : (v_pk = _pk /\ v_t1 = _t1 /\ UGhost.safe /\ to_uint _pk + 1952 <= 18446744073709551616 /\ okv _t1 6 /\
    disjN (to_uint _pk) 1952 (to_uint _t1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t1) j) (MLDSA65.KArray."_.[_]" _t j) 0 1023) /\
    seg _m Glob.mem (to_uint _pk) 1952 32 (bytes _m (to_uint _rho) 32)).
+ while (v_pk = _pk /\ v_rho = _rho /\ v_t1 = _t1 /\ UGhost.safe /\
    to_uint _pk + 1952 <= 18446744073709551616 /\ to_uint _rho + 32 <= 18446744073709551616 /\ okv _t1 6 /\
    disjN (to_uint _pk) 1952 (to_uint _rho) 32 /\ disjN (to_uint _pk) 1952 (to_uint _t1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t1) j) (MLDSA65.KArray."_.[_]" _t j) 0 1023) /\
    to_uint v_i <= 32 /\ seg _m Glob.mem (to_uint _pk) 1952 (to_uint v_i) (bytes _m (to_uint _rho) (to_uint v_i))).
  + auto => /> &hr hs h1 h2 hv hd1 hd2 hr hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
    have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
    have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
    rewrite !addr8 1,2:/# ei trunc_zext8; split; first by smt().
    split; first by smt().
    by have /= h := copy_step _m Glob.mem{hr} (to_uint _pk) 1952 0 [] (to_uint _rho) 32 (to_uint v_i{hr}); apply h => // /#.
  auto => /> &hr hs h1 h2 hv hd1 hd2 hr; split; first by rewrite /bytes mkseq0; apply seg0.
  move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
  by move: hsg; rewrite e.
while (v_pk = _pk /\ v_t1 = _t1 /\ UGhost.safe /\ to_uint _pk + 1952 <= 18446744073709551616 /\ okv _t1 6 /\
    disjN (to_uint _pk) 1952 (to_uint _t1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t1) j) (MLDSA65.KArray."_.[_]" _t j) 0 1023) /\
    to_uint v_i <= 6 /\ seg _m Glob.mem (to_uint _pk) 1952 (32 + 320 * to_uint v_i) (bytes _m (to_uint _rho) 32 ++
      flatten (mkseq (fun j => MLDSA65.SimpleBitPack (MLDSA65.KArray."_.[_]" _t j) 1023) (to_uint v_i)))).
+ wp; ecall (t1pack_65_s (u_lea8 v_pk (u_add (W64.of_int 32) (u_mul v_i (W64.of_int 320)))) (u_leas v_t1 v_i 10) Glob.mem
               (MLDSA65.KArray."_.[_]" _t (to_uint v_i))).
  auto => /> &hr hs h1 hv hd hr hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t1 v_i{hr} 6 hv _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _pk v_i{hr} 32 320 6 1952 hi' _ _ _ _ _ h1 => //.
  rewrite e1 e2 e3 ei; split.
  + have := hr (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 6 _ hsg hd) 1:/# /reps => -[-> hb].
    by move: hd; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
auto => /> &hr hs h1 hv hd hr hsg; split; first by rewrite flat0.
move=> mem safe i hn _ hi hsg2; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
by move: hsg2; rewrite e /= => /seg_end [-> hf].
qed.

(* ------------------------------------------------------------------------- *)
(* pack_sk, ML-DSA-65                                                         *)

lemma pack_sk_65_a (_sk _rho _K _tr _t0 _s1 _s2 : W64.t) (_m : global_mem_t)
    (_p1 : MLDSA65.PolyLVec.polylvec) (_p2 _p0 : MLDSA65.PolyKVec.polykvec) :
  to_uint _sk + 4032 <= 18446744073709551616 => to_uint _rho + 32 <= 18446744073709551616 =>
  to_uint _K + 32 <= 18446744073709551616 => to_uint _tr + 64 <= 18446744073709551616 =>
  okv _t0 6 => okv _s1 5 => okv _s2 6 =>
  disjN (to_uint _sk) 4032 (to_uint _rho) 32 => disjN (to_uint _sk) 4032 (to_uint _K) 32 =>
  disjN (to_uint _sk) 4032 (to_uint _tr) 64 => disjN (to_uint _sk) 4032 (to_uint _t0) 6144 =>
  disjN (to_uint _sk) 4032 (to_uint _s1) 5120 => disjN (to_uint _sk) 4032 (to_uint _s2) 6144 =>
  (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _t0) j) (MLDSA65.KArray."_.[_]" _p0 j) (-4095) 4096) =>
  (forall j, 0 <= j < 5 => reps (vec_at _m (to_uint _s1) j) (MLDSA65.LArray."_.[_]" _p1 j) (-4) 4) =>
  (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _s2) j) (MLDSA65.KArray."_.[_]" _p2 j) (-4) 4) =>
  hoare [ UMldsa65Enc.f_mldsa65_pack_sk :
    v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _sk) 4032 = bytes _m (to_uint _rho) 32 ++ bytes _m (to_uint _K) 32 ++
        bytes _m (to_uint _tr) 64 ++
      flatten (mkseq (fun j => MLDSA65.BitPack (MLDSA65.LArray."_.[_]" _p1 j) Params65.Eta Params65.Eta) 5) ++
      flatten (mkseq (fun j => MLDSA65.BitPack (MLDSA65.KArray."_.[_]" _p2 j) Params65.Eta Params65.Eta) 6) ++
      flatten (mkseq (fun j => MLDSA65.BitPack (MLDSA65.KArray."_.[_]" _p0 j) 4095 4096) 6) /\
    frameN _m Glob.mem (to_uint _sk) 4032 /\ UGhost.safe ].
proof.
move=> hsk hrho hK htr ht0 hs1 hs2 d1 d2 d3 d4 d5 d6 r0 r1 r2.
have [LA eA] : exists l, l = bytes _m (to_uint _rho) 32 by exists (bytes _m (to_uint _rho) 32).
have [LB eB] : exists l, l = LA ++ bytes _m (to_uint _K) 32 by exists (LA ++ bytes _m (to_uint _K) 32).
have [LC eC] : exists l, l = LB ++ bytes _m (to_uint _tr) 64 by exists (LB ++ bytes _m (to_uint _tr) 64).
have [LD eD] : exists l, l = LC ++ flatten (mkseq (fun j =>
    MLDSA65.BitPack (MLDSA65.LArray."_.[_]" _p1 j) Params65.Eta Params65.Eta) 5)
    by exists (LC ++ flatten (mkseq (fun j =>
    MLDSA65.BitPack (MLDSA65.LArray."_.[_]" _p1 j) Params65.Eta Params65.Eta) 5)).
have [LE eE] : exists l, l = LD ++ flatten (mkseq (fun j =>
    MLDSA65.BitPack (MLDSA65.KArray."_.[_]" _p2 j) Params65.Eta Params65.Eta) 6)
    by exists (LD ++ flatten (mkseq (fun j =>
    MLDSA65.BitPack (MLDSA65.KArray."_.[_]" _p2 j) Params65.Eta Params65.Eta) 6)).
proc.
seq 3 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4032 32 LA).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 32 /\
      seg _m Glob.mem (to_uint _sk) 4032 (0 + to_uint v_i) ([] ++ bytes _m (to_uint _rho) (to_uint v_i))); last first.
  + auto => /> *; split; first by rewrite /bytes mkseq0 ?cats0 /=; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eA.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  by have /= h := copy_step _m Glob.mem{hr} (to_uint _sk) 4032 0 [] (to_uint _rho) 32 (to_uint v_i{hr}); apply h => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4032 64 LB).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 32 /\
      seg _m Glob.mem (to_uint _sk) 4032 (32 + to_uint v_i) (LA ++ bytes _m (to_uint _K) (to_uint v_i))); last first.
  + auto => /> *; split; first by rewrite /bytes mkseq0 ?cats0 /=; done.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eB.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 32 32 4032 hi' _ _ _ hsk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  by have /= h := copy_step _m Glob.mem{hr} (to_uint _sk) 4032 32 LA (to_uint _K) 32 (to_uint v_i{hr}); apply h => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4032 128 LC).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 64 /\
      seg _m Glob.mem (to_uint _sk) 4032 (64 + to_uint v_i) (LB ++ bytes _m (to_uint _tr) (to_uint v_i))); last first.
  + auto => /> *; split; first by rewrite /bytes mkseq0 ?cats0 /=; done.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 64 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eC.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 64 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 64 64 4032 hi' _ _ _ hsk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  by have /= h := copy_step _m Glob.mem{hr} (to_uint _sk) 4032 64 LB (to_uint _tr) 64 (to_uint v_i{hr}); apply h => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4032 (128 + 128 * 5) LD).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 5 /\
      seg _m Glob.mem (to_uint _sk) 4032 (128 + 128 * to_uint v_i) (LC ++ flatten (mkseq (fun j =>
          MLDSA65.BitPack (MLDSA65.LArray."_.[_]" _p1 j) Params65.Eta Params65.Eta) (to_uint v_i)))); last first.
  + auto => /> *; split; first by rewrite flat0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 5 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eD.
  wp; ecall (etapack_65_s (u_lea8 v_sk (u_add (W64.of_int 128) (u_smull v_i (W64.of_int 128)))) (u_leas v_s1 v_i 10) Glob.mem (MLDSA65.LArray."_.[_]" _p1 (to_uint v_i))).
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s1 v_i{hr} 5 hs1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 128 128 5 4032 hi' _ _ _ _ _ hsk => //.
  rewrite smull_mul 1,2:/# e1 e2 e3 ei; split.
  + have := r1 (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 5 _ hsg d5) 1:/# /reps => -[-> hb].
    by move: d5; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4032 (768 + 128 * 6) LE).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 6 /\
      seg _m Glob.mem (to_uint _sk) 4032 (768 + 128 * to_uint v_i) (LD ++ flatten (mkseq (fun j =>
          MLDSA65.BitPack (MLDSA65.KArray."_.[_]" _p2 j) Params65.Eta Params65.Eta) (to_uint v_i)))); last first.
  + auto => /> *; split; first by rewrite flat0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e eE.
  wp; ecall (etapack_65_s (u_lea8 v_sk (u_add (W64.of_int 768) (u_smull v_i (W64.of_int 128)))) (u_leas v_s2 v_i 10) Glob.mem (MLDSA65.KArray."_.[_]" _p2 (to_uint v_i))).
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s2 v_i{hr} 6 hs2 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 768 128 6 4032 hi' _ _ _ _ _ hsk => //.
  rewrite smull_mul 1,2:/# e1 e2 e3 ei; split.
  + have := r2 (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 6 _ hsg d6) 1:/# /reps => -[-> hb].
    by move: d6; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
seq 2 : (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ seg _m Glob.mem (to_uint _sk) 4032 (1536 + 416 * 6) (LE ++ flatten (mkseq (fun j =>
    MLDSA65.BitPack (MLDSA65.KArray."_.[_]" _p0 j) 4095 4096) 6))).
+ while (v_sk = _sk /\ v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    UGhost.safe /\ to_uint v_i <= 6 /\
      seg _m Glob.mem (to_uint _sk) 4032 (1536 + 416 * to_uint v_i) (LE ++ flatten (mkseq (fun j =>
          MLDSA65.BitPack (MLDSA65.KArray."_.[_]" _p0 j) 4095 4096) (to_uint v_i)))); last first.
  + auto => /> *; split; first by rewrite flat0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    by move: hsg; rewrite e .
  wp; ecall (t0pack_65_s (u_lea8 v_sk (u_add (W64.of_int 1536) (u_mul v_i (W64.of_int 416)))) (u_leas v_t0 v_i 10) Glob.mem (MLDSA65.KArray."_.[_]" _p0 (to_uint v_i))).
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t0 v_i{hr} 6 ht0 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 1536 416 6 4032 hi' _ _ _ _ _ hsk => //.
  rewrite e1 e2 e3 ei; split.
  + have := r0 (to_uint v_i{hr}) _; first by smt().
    rewrite -(seg_vec _ _ _ _ _ _ _ 6 _ hsg d4) 1:/# /reps => -[-> hb].
    by move: d4; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ _ _ mem safe hb hf _; split; first by smt().
  by apply (pack_step _ _ _ _ _ _ _ _ _ _ hsg hf) => // /#.
by skip => /> &hr hs hsg; have [h1 h2] := seg_end _ _ _ _ _ hsg; rewrite h1 h2 eE eD eC eB eA.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeyEnc_UAGL_Proof.ec ◇
║  kapsam ─ 51399 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  648aa066491355e317477751b9f540a92fbbcb2914c17c78943a3009a44ed48800021b0748f7f0e33152b0621a3e33bfecf78f6d8c7ae8f1e9545a088a412b04
║
║  150c777af9e64ed9bd008daf6c24edffb228b5ccc88f82acbe9730388361e813cf4d7d4b8281656025287bdcec9d42f7fdd5d87be95ffca05093ab2104e367a5
║  2fbf0fe436ae0d00af7abf640cd3dc55cccb310888eeb83483f1e63b79dc01f5de5040a853500f1bc6ef628625eacda5f58273deb75bc85a701da05b57fe2a9e
║  331f71bc61600d2b1449ad0c240af51ed1cc56d7be97d6acf7c54958a67b01c63c47a7e7e8353d6caf34b8755e94ae9cf3222310429dff66fe1d7463b17fe631
║  94b8ec83d67412938d229b58aa2bbff958da1c12100fbb3030c8b1c5ddf4bd3b0e60b2f81918767608b5b6f7cd39446d8da8c9505eb3e2e03b2b916e943ef455
║  0c82040f552f88957b8d7de6e89656ff32369b7034abe620fc0632d72bc6b8ec53ce1132a997f4dadf72df2275f732795d21d3f0569a958d07d03783522e4a5d
║  cc6bc5cfa41044e3a441b97a4056a5fd135e3f94459560f54ef19d5787685a7b729a0e66d692507d23ff2d2d890c65d08677b7caa2102ff40a58b5f3ec4811d3
║  f2ca176e09672e5fc9834fc8b9227e2605acd883913414dcef105324c320304e04ee0483f2985d38c23ede3d04771bab4209a142c4e863dd8a5cd3cb8c4ae1e2
║  f64f3545c983c7f8f146c090efa0bb7875affc71d08499c8a778ff9ce1503c597dd4aaca781dc205fc146ea753567d286c576c3c0c218b9f5f3e116c8d64b913
║  a1d15aeba8da61f6fe40358a4dd7eb55d15c079ab68e2a1c35038af60e1c69c642f83232349c8a7f69c93cb57057770153f2ddcc897f542ee5611c8fbeb4665f
║  670d964dc33fcaa33280a927020b3e60abb873f65b327384dcf3186228a431da2fd906f40073ba51d13eb5634abb99a5553e1702dde5bcaa0d5a268c2c63c937
║  cf43576f4db82eda060fb14a7c70850ab65af24cec151a8851968787b740e56fb84906fec2c2852eedd5a2cf13698c0842939c2c0003808c7a8f4345a1d8c2b9
║  53e8101a5f5bb48112c3b9c4f994bf66400c6ebcbc4bb289d6a7978a89a96510f23d1c97760a437e551deb0fd8f3e4d8008056af330eb893f47a194416829b95
║  a047dffd04af2cc61f61bceb67df786a6cb533aef36a8b1b175fcea46051ff279590f4fa51cdda0d01b659075560e882745045fe502978b0379921fc94187e93
║  fdcf4874d1ee89bba86d28587a7ca6f76e46e81c3ff55905d35e4cab0af3a92ceb9a595c94556042011769414029414cae99b26eb55e7857639ac6e564ae63aa
║  66039d9a87427b4d4205b817808d019d58866235865f506c630c81aff73861510aa0de682b3ace6d5b104db9785399f5e6d601d19f986113c155933ee358b1b9
║  b62d9cf40a130837f1a44a967ba85b1c6eeb56c083ef5b5abc1d3f852387ae519e2aeeadd2663b7d6888b6edc3d176558e7217fa37c504dd95df98aa1fa3eca8
║  35f99ba1130a267d79107e8026c44a00724e969521892a70e0bd159b188bff6a1226a629f0953eaf24dbff88bfe3b74ed3d94b733f8357a356e2f57eba15f4cf
║  ec2dd7cb146f0cb79d2e707fa5cd85728b7f91f380769bc8f15e8ad61d53b387a53960bbb2469155e3369242d85fb8b58259ed3cb1d445131e251cac35c49237
║  309a875032f5a6b6c0d1c4454074ed8222d0f589035852837c56cd411744682b70d7614601554dc6527461c14644081d1a7336d574f64b63aaa077cdd50ab906
║  f21fbb7d56f08b3ca3812cb9304d4fc891318087136f9ea698bb51eb4aa9c6dc8c67c78abb892c1259a1848dd57032f066ce30d9bf54a71e8c1fce79543777cf
║  9dd944f6a71baa82f4434befc6dcb68056466d2c5fa8d307313331e3b5801f1a92c0eabd60b75cbff81bd2fc276b0c444eeb287c5ac03d7c1428a742afd1358f
║  5a7581767ffa85a2518a60669752ff29c0511f3e2cd758de7fdd837b37afc88f627a1b28d804f94c498b4810d2c8bbae8924732e22c33143d3b7cc46da5df247
║  626422d89d5b9bf808d1db991484a71bf50576896011a8c7a81e8c7b56cde1cd76a468465e12d1fdbf88e40d1ca10d4119abddf72e1a92f2ec7b38d555a51f57
║  17975ac5046ee27abf009581db38b5923666616fe4d199efcdc3344ada1cf6004a782214cb68b326164a8746074365493551c827445ede0a25aca0ca2acdfcdb
║  a0da22c3cd6fa7305430649e5ede9c1e3865cbb43e278578ee6992b42f561902cc91162d1a65ba231a885c5efdbc28c6cb90e92ed7e55287cca4fd9b3c800fe6
║  170b8391603a63c1bee81ad4bcae36b8397ed76773d7083f17bb121b0c3b199dfdd097e853394c4cc43683f6a7c6f41a92ef3c488ee7e4315229ce984150450d
║  9ccd117692fa026cc0e769f76c610461cb8d2a92393abcf2a4e3826b0e1b4008ee828f18db18868df0db761fac2be329a9c0d94b1acc6cebac38f8a034b18fab
║  d4dd86fc75e27507397ffec781dda8743a058dff754a3f702b89b8027904a859fd0bccda23fd38614a98e27396a141307b21424033cbb918e2f3731b5eae208c
║  ba92b00fc1dbd305c23217baa7484c4d528a6dcfa1d3babd169e1d86c4b0fce03cc5cd0bbd2eab299a05fc94a9ab30ea2a8b858739edd4728027f836ae0adfef
║  c8fb8e9d7249aaddd1ea9885adf9bf26c4505c1984572b255890f85670255b13f8cb9ed19cfcc75978719a1477c4ab012bf6c93c3aff0835ab664c9c1612e1de
║  b51207c91f8c6a634fe3ac3269e076b15db096d6576d7eef3d20fbaa5e0dbda70ba55c996f1e4461bd849f853948feb64afcff0b77b36c5ff6acf29c74565afb
║  aa6497c279ac61e594dcd7bab5c904219f6eda6e93256ca3dde56bd5af8597f9b8bc2f9815e8e0034c74a811f16e6979426890a46d5bbce584e9a3d8205e3d2f
║  e7e5f1229d2dfe0092ff55113a0e8c1afb90c1d50012900aa1ed53f6971cf651188aa74e2b0a2b6d74e7a10562f6c83d43ab17034277b22fe2b25a258cf5506c
║  507e39817b62cd6eaf39a340f8c4c725c16b4ae20c44b89bd6a249fb00d737df9bb6c162402ab33d71c9a6bee16c095538913b348f398a810f97dec9a8a26b1b
║  6721883c4f0398a92d24109231708f930af0b1767fd180f0264e686cc4940243f3584457eb77bfe3768561e675a9e092f238e2082394b53af70d7622cb70a7b2
║  4950a68a95ec86f6a4c2a2d428c9026785263f29ebb4643f5c02fee45c08f6d8d728c8524c7daf475813ca8d590fd3d49cc2e1346dea9c7f8614441d634cd206
║  bf2eaa0fc077200c2c050f0b22fed85c94a6fcd160dc6be83a2cc7fd8f05fb4ade7a168c96066e81c3fde8868b85b1a3a3bd97ec659c1f61cf2212e5f2041750
║  fab9ea67d70869c96600bf93e1c3230654d2fdc8e34c52dea362dc55cb3ea60dbbbb233d8daaad39237f892d1d210c469f14a89a920ce901eabaf9bfd56818d5
║  3ae87bb61ece88e1b737cf00eea32480fd406621428a48a10d64bca0dd55f89f50993c66d02f84cd8a8aba0562273e35ce75465c16e04aca7c98d508cda32b82
║  8d28538263bd799309fdbf14eadbd78828625f9864203c7ba003d4e494c12bc552ba473794b44160fa0d45c56fb93a3b75385ffed76de94208d3742f5af9fa6f
║  e61c4df77e9c013dd4ed7db2419488c1193195f27852f3f649eb144e42f138bed8c6f5ceadc1ee5d430979bd54003d8dcfa28ea3d119cc2593e609d9c213c74c
║  083860985d9657a5ffa4870b78fd561b2b260e3be184179ca6ceabbd62f30541f4f638855d5a039175c4ba294485cdcbd8459f908f70d343f06a126f64ccd5b1
║  0e94dd4f14c8acea881acf750f66fb3fbc37ae8a16db119efc9594e90474ac1caab52d53a95fd0e5f4c052b2e87d1a75af88b606c872c95d41b03e846011e13f
║  43ccbf2a04efde0fb72ef0e86eb88ed2e21565a8159d7fa5af86872e3509912b52d6e6cfc8372fadd2c5c5d5c19d0546a6e3e6dd0b5ef3ead5a75803f39ae9c1
║  d8af1c4f9dc0466b34823942acee718105cd42daa35fec736bf6a336554ecbe1361f79b8b6adf6ea0ff15acd04a7343dddec82c7eff5827b24e95fc0a2ac3e4c
║  0a21a172dbc67c4ab116d49dc29e275364da4a0308873f1965fa8f582f4cf9bdf3ceaa63eaf1b2776f061f9d2b280162f45214882ad8d822d0301eda29647ae0
║  d105dfc6c03d3ce02524c8fa0d75f03532ebd085587df63b20e5ddf6fef7b32a21b350d734c0630b41a4926efb56bd1d6adda04c38eb1f972dcd6c4c585f505e
║  b17f40d0794336f8c7a3fae7ae5e12eb616ce15855c298c71c08ab7012378f77258195f426958cc46eab4d16af4862e8d9904aa4eb7c641bc8631a5267467222
║  ac003f5d055672a9e7cd4c1e049f3caaa0dcde5f61ec9e822ee9aca1896497f513bfab2928a80ca548a9628a25c9c5ee8cc079569c8c523bf6de91514cea3c37
║  51ad41bf3da5c3eabb0c7b27c2e399b9891f894f9a51334b26029724bc9d6dcbfe9374b5568c833758175ad99ab1323190034a41c92ee25d0325e61820a6432e
║  441f4131b463299cb9b3e5f8f603450ce8edfac0fff1e0c4e8734a8b3e24b980992655439626f56410f36b59aec657fed9152b766f839f76cbbb03784856ae19
║  a4114bfdbfc74fac2224b48a9f02b1f437f4c510e9118cb8cdae5aafc43f10f1e9f255f0b5b1c768be54437a2a85ac66b0a5bdae8665bede449395717ac2201b
║  bee038d5e1557592b7f17c8e3c1ac8a4b66863129cbabb3b0309a937709c8c2340ab22362c66bcf69e8bee61578969b78b577899fb3534938bab58bc19422693
║  636629d9be47b9ee4703fc4121fd1cbad88ff0aa79fb1eac8e76348de9c2da4509274112bc75cfcd837e019a1e47dfee861ef96baecc8129fff85c2968140ab4
║  9a5aa9ca704690e29fedc9c9b4f309cb2b3817022e2cdbfeef784ac54b626b598d3b1d250aae0ca4ad47aa733f52cf1cd42377d6cccac964cc31b320e20f6ab0
║  bf5a8db3d6bd9750d9da439cb48e43e0295d0300a1a341da94fab772e28d9461c7dd86f6723fbf4abc7ac40609d7c53d0e544ff8c196fc72d41ade66cbe34ea0
║  97fe502f9a7df6d9d4f09ceb6e0a5129a9d8d65bf727d4797f663d39f2daac7054f3f6334a79e1ecaecde1745c34896bf8c6468334cba74c58b1ae39611f2d0a
║  ee63e09aebf1032bc4392e78857c67b580a304c126fdda5d8c7f9196b2738d4fd04e057ef8c2bda21324a6dacf51e4fc5ec5af6d69f87b3217ba5ea4b2aa4c70
║  2390182db9a126a0a86e4bd937878ab95eb45289495073369c60e988c7c9cd4e131409046f7c7f6a660e6426b7bb5dd52ccc9617620c21c652f4252aadf204c4
║  cc448f2a59c345f76ced4dfb252b08332d4b3c08223e3d8692c0d6da3623fc2a8cc37180d7be3ab8bdf592f9fa5f43f9c0ad9fc66880d6bea557088bf29bc544
║  654241ac5de2dec860c4b27ac1a5c1c84ad26363f5029a99815cfcf36f7c1df8deee36d3a44d4bfb745abc429245d3ee0ff7191b121401fb761a5ef781192dbb
║  bb6ff82e832633e9d4c147947667b2cb7649bafa6acac06ffebd1d581363345aaaaea7518e7e7cc2c9f87461de6f45e2213345bd8d89d6e068bc5f59431fa913
║  2139995ad604badb46b8eaa87d882b5e43cbe842c07a21e53c8a713dd77620b83a16a7ba8220e4aec55616f130b701f3bee4fdec1c85dab8c896efe03c30dcb9
║  219f83d2ba9a9aaff9644c597111ef4a217dfb55207cccb9e8d89b947a9d3fd5e06c717fe8c9d0222b9a7a8d128e1d9233c1a48bc558465d21bfa7e8ff55e3f0
║  0d6ade9615fc07943719f30f29c7e3e99c20f1b4cc894ad0e73aff48b92b7e19cc62577f36a3abc8cc78f274d66585c6ba08a2349f7f5fe12c8f838761051a46
║  27d02d4dbd3a5cdda87ea819b22ffd1228cadc61d08aaa5acab229527bcb1074716d852527452418e0d80597a991b3f79de89c42dfb828894bac0cc39994ac95
║  effe327c8f4f434a264050dcafa18d017cfd0164d4a77e5a2bebe4074911a75abc7561e9a287d3ecdaba3263b4a7e6ad80507cde53967238efa303bff1eca840
║  71f7bb4f22cff6a73314dbe8f4a23be116a4d635111eae5b305fed45cf455c497cdf58c7ddbdb6af20cd960c7d94fdfc2c62a6016e7937cef12d1a92abd8c642
║  98d5491d806d7a7e669905f2360172cd4f8f51535a180f5c573cf5dd90515d67b99fec20a9097065a72a208c4b38b69726065e32e281b04b9cf5440114ae3ef7
║  039ec6b8c89ed92846cd5ef492b6d4be5db42469cbfa4e638263035bb9733802e53b15b892c355cf2812e9e3c7e4c0674735833e0b9a75e609cf2862c14f7656
║  19bf59d9d9a99570706983f920c25e49995f73cb864d76d31e30e34eef2f426d35b36c65d41095c1fbe5c4dc9e720859ee2161f882f5eda923ae8c69db94161b
║  6bc0c5e52c5271f8fd3d70e52e6584ea080a1a266c8dacb1b3ca09283653d2da06252c3e678598b6e003345b91a3abbfcfd8dd00000000000000000000000000
║  000000000000000000000004090c101a202933
╚═══ 1 ═══╝
*)
