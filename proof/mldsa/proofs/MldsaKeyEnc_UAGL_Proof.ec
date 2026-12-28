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
