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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f9fde4aac20496c6856db546a51069ab61f3720bae0c6d1e424eaa1191a36ace58df918545c710c88d53e2a511f4aaee913808461b73944559b9ad028799b30a
║
║  525a194c8e32fc31aa9f3bc2c7571225f3c6fdf3e153e82c0c328d1e63da0a8d4f1d107a811b19c2d5fc1ea151cd017880e3f923c72952a3acf49a19b793c1ec
║  16bd3439901f43e6d312e1e40d6cbd461b23b29e7ef6eac78741e2f2683032e048348f06dec9c0dc4e9e73411f8329281b00fa0a43ecb56ed8eb64fff8029752
║  ce212f6fbabfc322085f53c95aa898fc36dc9ec867f84f4e94c4d12cebfaadf7ff214c7f85bd09630e3d0df01677fd0d6e73978cfeccc979515586da026feaba
║  80a0cbf69cfc75780a9b8d81bc58a332826e23857191e466fec2e00e1f58ae06a5fd69b6b8b4f93ee1bd6f447c0e436ff732c9d6dc6243800d185fb390ce111a
║  0cce479c19aee3de604106438bdd431d8085594328eafcda6f752cc080fe0f4cf395a94da32a6e8de3c8d80f764623965d5ede540b04e2c4408d79d47a091bba
║  cb8afc295ec915c15242310dcd0709b8c9108036131becdf662b419a54beee2864fd7d078c36c022d2559daff768cb0248be3ad7ad40c60f7b3a02ecc41d1b0e
║  920347b9fe128a8e349d59432ccd9c0560b2d2e37f7a5d84792f5228088d7382116c68c55aa81ea4ec4292fcfbda09cca8c1603288b6ad2c97beb57acecb0a55
║  6a0fe2d0519b88c3a54827e7f2d03e53d0e509d4669d255504c2f89dfe2492a027da1b59f8d671f02e197c80cf545d2ab92c188b2165bad8ae96f448a250c18f
║  995be3cf6c8253db06eaf9a75d85e22d177c430c645e5d88b36e600b7660aa6ced20ea2c0c01ad8ca5e078be01091daf02f5d428066b67ea064c6ecc60ad22a2
║  6a9e814647920a01ba2b2c955b56d0540474583426528f2718d3938db23d23790d3e5b2f9b2e6e021e44ea7f97f9b7caf4b01fd23a6897619d955d7032086fb2
║  4c605878b366652378ff4fafc657dd521f7a81d0ad03c6fdb98266e4685a9870994ca492cc02a586b1c2d7173851853a7863c02baff473f338a94abeba9d64b7
║  71916872c8b0f1f8257895c6a6b34376a172e6ffed63ba52db7e359b17f3df31aeff8c7b3e0a145fed8d21081a46e090b3b73548b1a9b2afcb6b41455a2d3575
║  fbca3067cac123e827e98f3f5732f7e313edf128f612b61179c1dae1b28a92e8b1838b91112be7a6a5f1cff8fad6717882e7d82a230865e3070b13013a252681
║  79c65e0561fca26732e092ff3f22830d38938861f23788b37f02d8ffe109fa0f76112e1d0c7bbc015665bd5118d94d9c20ff34325659700ffea75439c2ec4044
║  8a43c8cc70ce404bb2f167c6b2f621572f2696b5d216e3516f465ab8586d883282a6ea703ff751b78ac2e4cb6648072acff1b686c9cbac7cbf676129de9c42b8
║  862a4437339aa5f7ceca75184ae8bf48820e71035bd73c7e41a386c0a309dfbc7ea3c823f3e07880d3aa921eb7dcd54bc110ac4c1b186a16c4259be8448fbbc8
║  ab783f7bed0e98ebaed115fb8fc5c39ce387c3475874e2fe1a3928068b410520e363ba28b59399bc9983fb45f27348f081f529450dd10856692c79a7382946a4
║  bfb1c672f527908d6d66cf8ae561091d97a1c7163c487ccf95318a212ee7ad2e51a732324dad35e49af269d60b4fd5de5f423fa6061ded29ffcd7a7263692ad3
║  e7a4a35c44082fcecf89523cf655c9af2a1d2628fba9d2905a8f1ad5e132e048bba71cd43c1bc3b71c561c4f7abc2aac55c800cb2092c877947af2210ca7a31f
║  ec4d0238403b99f1feaa9f6571be86d3906b988850489c574db8278c7eeea418abc77661fe593442f975d11824c1b1048f3b7b25d0dc1147eade21eb28d68754
║  ee4cb99d85a859ee4474487fbf71827cf53c71c2b411c64548d0dcbdcae14cd396ad3783d8e3c57bba768ad1562012e18f1b5a2102145b8135a1032c8504eb3f
║  38fcf50dd20c305d24276067662e3d9aafaebab8063bd51625bb62a609c6178dbe9508873aab958b0b57a47c21e34c881c48049e339e2a86a4784639bd9c0ae3
║  e1cfad1c6455a6b507524f7ab7aa965a70b4c470aca84317d6a6b05e84485a9d37fae9aa32e95d59f7a55b639dc2e1d0246bd08c863a6d309c58e9117dffaa68
║  aab8f9f52f3d0cf658e86282f14f04f4e491c56628209afa9fcded7884e75a19dd76f96396f089b8264cd45d887b56b40c6ecfc1c8855ecd5127e8617df9a6e4
║  0e36045fc6c00164b4dd3a8763cbca824ab8505bdf61482ce994ca808d82d32cc8141c7b45481997ed95a2a5de242332337706e637d399125b9e166a89de4d00
║  50ca91e725642854c384a88d6a5cda850272d65998c81a72b2c8a2ea44aea3d0a3d507ca53d25452ee121125615f7174c98553c451a6104f4283bc69f7c27ec4
║  52f0ed93d1785f45fc14db1295b5e0f97b40c469125e238ca064ae83db69b963c4304c419f17b2515d8692a5d3ac3d1f10e7a77b4f3ee0f4db65d652f176f095
║  a002ac901c887e2007af67d40501e017dd0802df32091b7793a0ccd260cfeaeeab5b0240fc3175e5747599411603ebe0c1cf40e98ab34c6b920a8abc57d3bd23
║  85abe5e69ca85d890fa7bae9b78cbb7f6d425393e3f13a95f67b5752cbb10655684474d620eebda30f67ea2b12aa7b3a87834067b0acf78fb0f512f2ac0b0fb1
║  bd2e4dae6f7839c275ffe9791e47653af3c42e7eb1a732d427018f58b437f310ea2d1ecc68187b8032bdf7c4c4d7ae85e03c905cab3a6f29e55c5f78fad8c363
║  66ab3617bd344fc07700e7bfe4c40c1fd39df76d412a779fc195fb4c2b5260957ae31bf479f555a5989c1254aa9a776d567bc951dc0982f2883334ed9f653c08
║  a40ceab057cd035a99bc6c4391bbec9a968605bed28d74210c03637f36a3698576ed83565b1e7df78f546946bab7a6d37ca44893b8c8cffa971c07b237177b41
║  e728b5765150693d2235dfa910d0d5c6a12698d0ec4e9eb7ad35dc81c732eecaaa01a641c36b085c47b3f853560a64d8c75ddfe1137f5db75153a207465891e8
║  827d44317e5be1a2e4ebd47719d53f32dd8ed9498a6d8e2c5c28b941faf6b0196734f4b7f81a1918c4ad5de0218e8e58e7790d6c1a955ac11298e63bc6c36b74
║  37b249bf57de3092ba6ecd9a8ab522c6e63300a991b376ade17b7544e79a0568b82d309f1dfbf7bfe01fa1ec583ed1b4d4be44be5fbfcc33dbe485e1043a95da
║  217e3c13315a1b2f795bd5ce5af1bf3e98af05fd9840d1b5a6608b638b493dbb8b86c5e973938cefcc0ec96339e4ff2e3f711d1229b4cf3b68d6763c9aa0a6ba
║  a00c61c07c82fcceefc3cd0d611260f897ff2f412ff0ddd76d71af9c009746eb4cecc634ce393ee8edac1c5a66b03518a704e5f753de635586d78151e581f0a7
║  2a5f337db56aeb68367d6f3be5ba9bec21e6924f6de0efd8c75e36254adddd652e6d582a808b39988476d1f89de4240e5a610bc730de99fec2e943961cfa0ade
║  ffc46f97205657116836469fb64e0e0c40b7018e12b74469a48ac24848c0cc038b6119c189df2ad067d72cee4c656715646d4663d7ebb2d5494199dbc74616cb
║  8ead230d026ecfec766c22b1c20231c9279e732401cb0df4f6689c7cd7b7607457773f76c0d0a2aa26eabfa6d19108552974c39e2265ffcbfdae4df1fdacf369
║  d47447532e6dc9ba2c47805ddf5384a05b9dcdee9040dff8fc1ed1e4bbd3ed078966b5178aaab7f47ce94b0b769672a0ec44e0c6ad35e3125880e5d94929b381
║  170266372829b4eac0427987a2c8af642a4a5b773ba339406e11e4bdb3236d59b748bd67b65df3dfc0c6a141bc5015f5b7a4bdadd900fca07c775890969c458c
║  d85aee7bb46cf7392381c729cdf0706d0ebef0906d959e38a55f2f46883bf1f62b77fb439040d6aa40431804ec28344e167aad9a1aa082f094a16dc177699e47
║  1b72f0bd11b5c8e348590d2259131391ce0c7fc852a8bfd7cfa786ba88cde5d29e9f942beb51b8211fec3ce7437313c4187d7f7a5f1e3a4391463feaf24e37b9
║  ca8379d8a98c88b28218db9f2978b2798e1f9b8d8b595c1703d6b1d8691a0f017dab0b6b6e73baca54904aac65cf0b74a53af8bbd735bf0ab1630bc5e7b2ebe3
║  34427852ec83c0bb630bbc7fdb6238fb0054177a96697edea1647267871888d567571edc04a7cfa95b1ecf510debdd7010e855ffbd8c146c3d33dc9d53f0d485
║  f2fff52d269c19fc9b596f6e3cb380b27c53d0e4a902f1507a0a422fe6b45436a7af91473decc9a3e9e010cad9e4043050e28ec75b7eef80e3a23f818505b91a
║  b02c00f723d3deaf656abf9f6d33cbee44306521e982c950cba6aee550310ab2a54ce447d28d4ed3fc84f7a1ab56994df2d8b813d0979b9e54a7b088f06ad43a
║  421a3c617f5eb08280ab024b6ee67216f16579eef4658bede3124f24e3e07ff07116dba59565aaa67b25c3162ec5fabf7de51bda65a2b19c59931d20722f82b2
║  5632150d0c7c886890595ccf5f09c42c38650156551c2d2d0c8f96aa27ce1b880ee6408662e31fa13fe69f68c3e1b1869b387dade72f658256d4507bf1c3f502
║  f46b39e3c5dd786cab6494b51f71c052c8c13cdac9ec9045145bfe405057dc2e42a8fbc468bc189e668d1b19c0008568698269be078b9155ff99d4510475882a
║  f508711c383c82f263ae09d8e6b51e280062dd44edc6ee5b23d1cf31ee86d8bd70cdda9c29a44981b014bff876dc18d73b7040803ecc5ddddbc0bb2f73087736
║  81da3a9ba102a9ce8525cf654206fe351b7417b2332c46cb21a633942acf9d63a82e565b25e5f35ac9714f89cb1202fb813f8c33fe1af4b119b28eefd172e384
║  956348ab2f922ddfb1fed8b077c87048f22f66bdb9288b2d4a76ff99c61274c9abdadffe2df2884cc4bbf3811a24fe5bb64b5f3c40459041fe88983d8437a227
║  30d483d525f6aece5b792af79825a351e9d41567790ffa86a5d36c492cd5a1e92e70d48e31ef51ac8a5c588855c0c7235657f63e92cb91e5ed9f1be1e9f714af
║  bd52a46bede6d1799e828fac0eb1838ec5ab708c6b432a4ae392c7217eca4683116a3868ea666bdaa10fa4f613812a3ccd06b6d8809ba5136043cea606ad1196
║  2ba697b4af517b404438bd2a8f3621e30e02d3adc1331e362475b3abcae705f4884f55dc48fb9a828e2986818dc27ee0306ce53147d9adc94f5f398413a5bfba
║  07664fae1c7ecfdf87d70e1116094c2618e163c052e31545f81f61cd36841c31309c342be063f5e72e4f950eeb142a339cac7a36280ca13708f1bc59d9e1b4e9
║  169390076ed3f1d8763b8f61297bd205d3ff49a33a538c7405bba26e318f4d83247415ac644baf4360166969133550f26c131ad8fc57db88ebaa0205970609b5
║  5580d5baa8207c4a5ccb3cfa85f385752ff3382b40f8e04f2b61336923e63a84ace2f939b2a86d6f67c21a5d851943241b114c7223e82dda9f21fc75d723f6bc
║  d948b2043cc1bb94541c479ebe1d2485f05f78b01599101a927617721799ccc81506e360d28bd2b72e8219d63816726edc143b616e39eb00fac5563d7049ba3c
║  ba7f3342b9c44747bef982ab7ae597c1047dd4ae37be933123ca9f83dbaa5fc5b763fd0303f41d1c595cf12152e0969de8dd015dde220ed6784a016950a1bf89
║  ee703fd195505b2ebc6ad365a40e33914ab3c40132a78440072226de6bcaba6ff0fd93217b890211746035632aff398e108f5bb1e2154f08e9d1c219a8f77ed2
║  26f4996b8af09fefce331438cfeed072ce7d71a5c5d843a82d6a6592515dfc5273566891916244f26d6cd6be9b7547f8bdf63bf32e5a7f059056c3b4abf32501
║  4523894aa34de62931e40eac26ed58f07242f880bed7f6389b0aa5b677ff220caa6a4510dda1ef57414fcaa8e97567fb61223b0ba07bb07df12e85b58e857b95
║  9ee5c11b3273fbf51f9c56f29b86879687c7a0c3686bf110ff6893ec0d6ee964fa8dcff215d552ad326f07b75681e3860d927a52aa2170cc730905ce3a08dd1a
║  12a832b35e096968637aa39a25c45ccb96154691f301b14426ff2d144dfb82ebe11745902bd3f36f1bd8fe24d3711a8aa2367073b1184d1de8e29b4c5cbcf89f
║  caf09d5ffab3a9536af857bf11e2a30c71284c9391be75acdf336d2e1ba95bb23693d73119821c4a8d4be4d8041797e3dc2c4b380c6aac0a34158ddf83b4ea6c
║  f3b419de4644b3f94422fa739dbcfe830a1ca5090f2693fc1f1a00110303aaef7c24fdf4bcff08f32876cb21438cb38466f32f61ee52f39775e0ffce26fed744
║  5f0f5ff1e6615de22b2013c0f5b090686b301ea73e1a93482a5b03ff7f15a5085d9ae18592abe20c8ee74599eb3290d4af45184a0077498f758bce74ab28d347
║  95022e7bf9a0c6100ebf9f47344c864caf16bab3277c5678e1f7a758e0f0c4d97b34b49eed5ef5ce2d93d37a3aa60687463f87cd704e2c122581fd79af2920e8
║  9ec4f5080a494a90b5c7e5fa0c2032374b66a9013a7b8de8f3fd01104482c03b558ca139829db6c32e6e70b2b4f3000000000000000000000000000000000000
║  0000000000000000000000030c131a1f23282e
╚═══ 1 ═══╝
*)
