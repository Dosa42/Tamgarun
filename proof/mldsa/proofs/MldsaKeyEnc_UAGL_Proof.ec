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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d4560d18215d18fbd7b259e9641fdf7b62a2b4d36181962981b375943827adb02b0465723817c67109e9e4f9b7b16c0cbc94fcda8fb0151a779bca5e49b4d506
║
║  75ce054734ed8ac3d0b93ad1c937040ed976ddad1eb51f7e48155b4518667554f4698f83837fbffb8f8c636afcf100053060a83312e455397df90c48e9b3cc48
║  1a86b4713c5fea6d3af7783a2bd60204cdfdd87938861015844faf9fdc16d2894eaaac2f331255e31ffc4cb9d668c5899461c1d3617e11204df8e82bcde5df82
║  40b7d7e3a271e11a3920ea802f0a6a3e228274b0ed66b6b97b79d265da8140ac909885c2d491b1d9a1c2e79b3558b5fc2019422bb03d37f85442d9281d377444
║  9490a274eddad34f6e5b9eed59301b5c6a8092b19549cfec660f98e5965d54f801c8560ad7c518d814be5dd61ba7e54a13829b62e06c3bd63bc1fe23c5cc01aa
║  a201fcf5be0138d9e0c94324f74b20bf59ba7ca871b1586d83c55a26e9e5ce56045ae657c5a21fc1ea69d8e0ab7255b628839779782f9c3834a5b1b8667f9e47
║  21463178261b7c6b100e25b1f96e7d27e0da6a49edafac78e64cbeeb1e109864d2c802b621bb9ae0d10b5bdc77c636b01f41437d9d265989ffa0d8ddd9eda991
║  3d120c2464ff5fef72bd79864281440e04e4e8f66135cd4bf561be9a1345890bea3fb382862e3fb94933879c0697d9c8fdd300a61bef7b43270e4d2b6adbe725
║  de861a4abc376764079e3b865c2f5db37cd678baaaa6afe3eb7e93e06e8c831b7e4aef3692d088b819c7ac2365a68f13dd3a741e9f294c309ae86787b0b7108a
║  131501a0fef7292364d7d2b48438a81816f9a283e491b71553d03dff7741c69b917153b878a08a52c16301e81a5415fd1d8755fe4ce350649408cb6e0715271e
║  3267eff40eb83130f9202a3e1ead95c6b5f29d800c06fc2884c20a41d3230b8884c2c39750e45ecfb12bb3e973ea2dbd7ea3d2b30526498f3c7ec23bf1c32dd3
║  70c96967bd814175c89ad66674f32fb578f8ea2f75e33849db8be63ed316e1a71fbc4818ecb99df43907cef4e8da32aad4f30e42721e7558ef41cc33102fc6ae
║  3551ea487f12915bdf5c4e23367340322d1c4ac62f04308839a6411275c7ae660ed171ad67051f1837dfe053b52be13d18b0408c56e33e542b7c6e7416b3b809
║  6e76f143fd6e595973f1303928f454979ecf898e057c350b790b548ed3c5f8ab58507e360890338b7a9a2274874088e9ec54838ef4b6993e3a36ef706f22ab1c
║  6e1dc38193cfc911dbdacaf797f3f9066542373dfa8ba4478210eb46fed9c5463d7ba15a0027b967c787111d304d1c50a724ef01b5770bc144aa64c9109032dd
║  23df3ccab70088265545db4b24c8703c793726055e851d7571bb23cb0e975660c43c1b2ef0b95b1a38f038b2bd354831b9eea1eb89fb9d5743af86439d7aa84c
║  c70a8f614674af46b6eebb6dfdac7a399bd960f5f43c0be07058157a7b98b16f85f7d86d179ca6097bbd588d191238e8019a7589b45a941e0629294339ce2f7c
║  25028deb0d9fff11260486b2fbfc7cd0c3c2d3774a1e4f8ea41d34e6505f440eb977f1886ca7633878d267471d297d943a23ba1e95a1595ddd84e5c73413b976
║  d628e96039ff87a266cb90b009351556830966904dbbf904d891de89670e7a71c076390b05f2c38121af49cf051b3ef887b526f0b7d3b2e65cb9ff8acd4b533b
║  5fc3302a27b30ebe45b0d3ff854600944713dc42e8fcd6f27301cb26145d77de679380047e9e111c87fc7464d96be6974bf5d9ad1ee0b2fe1c3d7ef3d2a58711
║  eb62e91d7a2f04447f1f5f7b742da515c41b8391618412704f78a2d4a06128af81a697805c1d6b3f07ff57fee0cf41933eb210c0b945895bae900bfbc3cd3910
║  8c67b4b6305357eb540e42f2c726a9ffbd5de94ede6972285bcb71353c25bce0f7a7dce07c5955202107487eab48b71470458587364e938cf49e838398c70a86
║  833274222d59ade74f02ba10214b6f1b23e4e49bf596c6675bf57465dd0765fabba6adef500c2d2f4685bef6b09a964db70ce7f94adb8a02759ae2738aa8f2f4
║  94cf9809ea5886405b3ed1ec817b903d848119f5583565d26c3d7c59da4d39d3a42529bbc2137b021b1ec3443eb40ae08dba25cb799f77a017dc31085aff632e
║  0f358f328a643120ce92206a34858846e9e66b3faedc79bc7b0aaad66f6df4cbc0777b75fac7758f6efc91f12e4f2f51ce274738249673b43b3fb29f22cbebf3
║  5ef64a4f764628bea56a5497569cef9bd5e22b6210a2fdaddbd3f7ad0dc75ed763651720cb9a8e2f775d25d8bf3071271c722404db3d73888495df8e1d2c4647
║  4c080acbecfa0f5211530d996872233d382b0ae5e75894bc1bc9558abc651c312a10b5ec857872ec0561732b074c62e1f52df27d6731e8bdc062c73a6189a753
║  04620774566dd984536be03de1f48d76dce61c190ba6e7532d5e2de9705774aec9d9387140853dbe481928de22f3c18139d51c126862b18ced4c81b9e32d839d
║  dc876204d455b41822568d28285483edb5ed2b09e5f287cfc0f1e3767f238bb50848e00b48ac3b47bb1ccc0292f6f3ed67f0c095647f0ea6488c6dc73b7a9b59
║  a8b73bedb2aa4f3dace38652fbbaf58bc3f21b443c7cc58120028790260ea314836c2afffdd288cea7131340ce27802f162ddb9f25fbd03cab60fd555141bd09
║  b84c89cf4c23796366da959b61d859bb57ffed4485ea9ba668d9ac8366f0c3269c3e4705a000bf06752de2b0ad47f9983b2c85bd0d1db51489c0b46f3183db21
║  7d88e6d3ccf2064de989e87a62326909870b6ad5a0f63d4bd904f2c9576c69f027beb6df9f7198f4d294635ea8132a1cfa4ce1d2ac9802f789bb13869cb9c934
║  57e6acbf02ad1b8f12bfa1eeb2de2152d91a9b489acdf242b1735bfe1644c9fd7c7eb27bc3aa4c6294bce9753a464c72854120f115c0c7b9e06e52c938ed0bb7
║  f83b3f81a729e9ee8f0d70c3abbb10bac1c5daee8c7a235f08ffa2eacb11cc3863b27cc5ce7d7fff0ab994b4afdec69f00a768b3d1ccd93bb8a8100d41718f92
║  f8080a691456f59f401c4deb11fcbb06d0d821bfecb5149b77e73c99cf9b1b3acd603f5e20cf2ab20f65c911db4228c54c10e6cc87613b2787cb1cd971ed0f36
║  75b049ca96b5c8772cbb92a9c5a4b454ad904368b6ae33fb662019db7b272020c2673632dc60b3d10a90c18eb2833bbe238e45e506dfdda9786cfa1a938aabfd
║  fbf5e1fa7bb2cd20a146c9f0f56d562b88d738c31a6008203c1e4de69e184576a2f935aea2c90a80fab6e5b5dd2daeed96fd5749e653dda1608a349933d3f431
║  3e574a63e61c70b0cec150d02e9991cd0c665e15115edfefbfc32734e6930a20824f301fba5991bfb902714ec0e13d5752a4dded02c3cd1a278ffd51a161168d
║  e45d6fb46fddad9ca6f35b34e8690501fd16e738a5a054e8a7a260d9756619d22f6e2d15cc05db4b121e71f4827f8164cf5e79db5b9e29d87046dfef499248ca
║  43aecdc5af25b74767e22952b42cbdae8fba591438dc0c114077cf19b01e05ddc7fa627b5054909d086d01422695b3494624d73ad0899b274c79473c401d8e4b
║  4b852d800e4034fa7c31a1c790a74970ff0ce6e2b56139fe9f0c5ad1226a61e0e9898ce5b65c304a983ae0dccfc8ca310505e9ec9360fa8f013dfa9537d65f5e
║  bec6085cbeb21b6fe22962b555a4529f8543406fba7b69de2bd1f7bc13569066d5640587e93c2b5b288774fcc086ec34fcf2570980946360f60b468e1de22cea
║  1b5e4d735b622d9d27264c01737a600abb947743af936ad19d526343137ddfa288ef4d5728852d5e5b0c94596c04c2cb61ecb92db197c01957de0b58181e5355
║  7230162b9a9ee1c7d0bd28de2a858d458deb2988c2b08c8f64aa50bb16d4623380941ef05cda755472d9cafcac67205095f56354c448446539a756a29e29e799
║  a70b2eaedb5194c1d315449898164e17fda83c83e6b7bb0a796853574190119157be7404c688280d29af233d026acd0b3f3395906a91827fade5ef9dbd3f735d
║  f05d8dbb6b7f91fc567f2c79b9902bd50e629bd48ed727a2031287ca8c2ceecb2fb6f2be237f436f2078904c8f159021ed005e883dc426c20b5d540b3517f7c0
║  882f60a4d5b50f60759d0d5a8bcb6beceed2c90f243e0ad8621acf9e5d8b8ce67de8a0af5e653750e31124b44d8d3cdb21dd123262317b42e0d992f86a18c32b
║  2e52c1e9bd8bb3dfedbd2097155490c6596c3c74b1f97f946850f4980d16bdbc47fc2c81aa274771e53bead0c8a098ed96c7f6c2338d50475019ca0249245ccc
║  97ea70a452c9db8e17e68cc6235587f24562ad56c8223a9908978bed2668968e5d111a37495c6a9c28a16e41ca7cdde778cbcea896f1f52a8c7f0e87bdda37d3
║  f8c4567af10182e50b4aefbbdf04bdc7aabe0a8ac5e6e03639c0a6177e680cb81305f63ce88ed1ebd600d3e65ae773c04c66f3b24c4ee62e43798f8d39445905
║  b88b6d124d7083cacc4e14c50a6d942fc6ff4d6a7b7d133a411946d8ed5404ded2e6b4d73fa0c756d3ce962c633ab1c3cd54b2c2a19118e2c75ba96568408eef
║  eb9309ed9f0e20edc2e9cdfdcfd5a7bdbd966f6752a251b0250b4d83c83a7fee9bc216102b3575f9e9f4619433bc8f8f6d036c4e7cb21c4e80f26dc1b36992bf
║  9d22a0c45570dc9fe801d5c2b96b988ecec409ca991740dd946609da7a101d2566870c2e18abe69889d31e9f2301552d07acebfb8e0d90e91b3620a3fac8c6ec
║  35c702e63f7af6bc2515c433a6b95e7e69ebff57ce7f46f5185dba9e189f243febe02a75f3b58560d4923e1d0554101970e714797f483f5d0f9da2d35a291a96
║  e89586cb1656505c79310e50666c7b375466e925040593cb13237a172b16d20dcd77aefa9482adaf3a676135abf3b4c5d3220d965dfd1db7baa96383837147a3
║  3560ec27a953d2d3689c4a5394c9d31743e24fc7e9c220aff6b80c0288ac65c9d4c3fd3bcff0cc0bc4ebdb652613e4c3237c5e7101a1de8d2080b8e48a4ed4c2
║  23a869de737ade1381c3ef575170d5c97e213efffce7d2af2dd6485ee035151715da2b9f23e7e1a0e92ce1bfb1ea658315f90fcfb4715904a3a7e37c591ac9e7
║  e4f3b5bb03f606fee536f65fbc18cd2fdb7e1f449040416ed6bb3f1eebc593793afa3e5aab69ca35a2f97cc70a14baecbca5a5d5a9a8cf66c654ca67f509c5d0
║  89d0f50df59b19ab28abfd1f388cb024eb9d7d20989d793afb48134a6cc1b286d7a26d7bc72e69ad0b6988d9bdf5e4018c0ef7007a8636982eb426281ccd41b5
║  2484927893f58ee77172ef6834f4fcd516312b4f4ec26e8e1a20bd5c5a36e84b5dac4c06b718b6b18f5995db9e1ae4265ffbc7eb69a4b91936fda79264dcfc26
║  5bcc763df80d0b881ef7cd217afb5d527da071fa1ee80158bcf4b4ff77df9f1b556211c9f3efec94e4d04b1943ab46cd8589fa11aa92cbc3f5b5d8621d327b02
║  d72f722b8ca0881f098bda06459570c6273c0bf5e7bd99468ab3f9cbf2859683f145f83d85daaadac4f6d87ad063a98630555f7d2ff998d3a159e61f899c1ab2
║  0770c3c949dff27ee1ab9311e1fe12ec1ed0a776e39f7ff13b49ec95d631940a9f5ae63a8e721bf022c8a23e22b2fe966ab17ee397fcbb7e29735605dc5ddc39
║  9963c4ebaa0554b29e851e204a994e4410115208d1c1d9c975e23f7311199e792392a88de0d01ec28fee09673134d2e618dd998e29619533250593a98fc3029d
║  c0c0692db6373c34d2955314ccef9f05b7f31ee70f0b807aca76a3517959d9ee3fe6ae2596ddac5ad4c491a2e2775f014f518c10690a6ee579f4ca681c81f893
║  c5f6eeb8a2f76b0a7a7d3611f34a2b96bffdeca7bbfb91fc0f04aafcf59db89682ebb012eb87737349849186da310c932630a7c2ca3441f081451435a0e917d8
║  482b3a62ca8b191c1aec825542411f1f8d47d23815a45b8d182cd2eb637eb74ce6b9521f6c4520af7447ca2b51ebbd68f81879ee2a1c6377760343646c3ff90f
║  b693dc2bcaef7825207c2137e165416f45d4450a1f4e2304e3f47995e733635e7281475e01ffe86094f34fba154c78c5f7eb809f0ed20911a6286628311b3c13
║  1a917b8cb11b23710a909a772aad0fdda143c064d016253f5e6e34dd9af7af9d932127a12ff800b0d4ecc3dd399d6218591c466aa35a3f858bc100392caf6256
║  b77cb5e455f5c7696c631b6beab7ccd6ad15592d985cdd5f3a7213aa8a13a05c058faf7515af887812006b93283050abbb461fc14e710ed609bd8fe7ad055946
║  17e1ec5e03dfceba5fa0416db90c39e89846b462a2e00ba34edb31cbc62bcd82a97c34a900a8d99a8e9d7cb117a6d18fe77d9862f7c6850b3c92d5420727e6d2
║  b77aeaaedc3c818a9d745adef5a89773bd5ad916df1f3235f1ec215337eb5554a0a895bdb852f3c3acced73dfbfdf841ccb4fc2e160f7a7bc0bea7e513054a3e
║  027c808eab9db4d1d8ecf51839636d76bfd70a254e6369707c7eacd0ec27838a91bdd03b85defa1f2ca5c7cae2fcfe07173a4f6184c3dddee300000000000000
║  0000000000000000000000050b121d23272f39
╚═══ 1 ═══╝
*)
