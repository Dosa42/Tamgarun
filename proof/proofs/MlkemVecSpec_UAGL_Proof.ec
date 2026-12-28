(*
UAGL ─ MlkemVecSpec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The results of MlkemPolyvec_UAGL_Proof.ec with the vector operators of
   Spec/VecMat.ec (nttv, invnttv, +, ntt_dotp, dotpw), and those of
   MlkemEncode_UAGL_Proof.ec and MlkemCompress_UAGL_Proof.ec with the
   encodings of Spec/Serialization.ec: encode12_vec, decode12_vec (d = 12),
   encode_vec, decode_vec (d = d_u), encode_poly, decode_poly (d = d_v);
   instantiated for ML-KEM-512, -768 and -1024. *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
require import BitEncoding.
(*---*) import BS2Int BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256 Array384.
require import NttTree.
from Spec require import GFq Rq NttRing Compress.
from Spec require Parameters.
from Spec require import Serialization EncDec.
(*---*) import Zq Serialization.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof MlkemMul_UAGL_Proof.
require import MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof MlkemCompress_UAGL_Proof.

abstract theory VecLink.

clone import EncDecVecT as VM.
import VM.PolyVec.

op pv (m : global_mem_t) (p : int) : polyvec = KVec.init (fun i => liftw (vec_at m p i)).

lemma pvE m p i : 0 <= i < kvec => (pv m p).[i] = liftw (vec_at m p i).
proof. by move=> hi; rewrite /pv KVec.initiE. qed.

lemma kvec_rng : 2 <= kvec <= 4.
proof. by have := param_sets; smt(). qed.

lemma dotp_hat m a b : dotk kvec (prodk m a b) = ntt_dotp (pv m a) (pv m b).
proof.
rewrite /ntt_dotp -/(dotk kvec (fun i => basemul (pv m a).[i] (pv m b).[i])).
by apply eq_dotk => i hi; rewrite /prodk /= !pvE.
qed.

lemma dotp_ring m a b :
  dotk kvec (fun i => liftw (vec_at m a i) &* liftw (vec_at m b i)) = dotpw (pv m a) (pv m b).
proof.
rewrite /dotpw -/(dotk kvec (fun i => (pv m a).[i] &* (pv m b).[i])).
by apply eq_dotk => i hi; rewrite /= !pvE.
qed.

phoare polyvec_ntt_spec (_v _k : W64.t) (_m : global_mem_t) (B : int) :
  [ UMlkem.f_mlkem_polyvec_ntt :
    v_v = _v /\ v_k = _k /\ to_uint _k = kvec /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _v + 1024 * kvec <= W64.modulus /\ 0 <= B /\ B + 6 * 3329 < 65536 /\
    (forall j, 0 <= j < kvec => cbnd (vec_at _m (to_uint _v) j) B)
    ==>
    pv Glob.mem (to_uint _v) = nttv (pv _m (to_uint _v)) /\
    (forall j, 0 <= j < kvec => cbnd (vec_at Glob.mem (to_uint _v) j) 1664) /\
    frameN _m Glob.mem (to_uint _v) (1024 * kvec) /\ UGhost.safe ] = 1%r.
proof.
conseq polyvec_ntt_ll (: _ ==> _) => //.
conseq (polyvec_ntt_h _v _k _m B) => />; first by smt(kvec_rng).
move=> &hr hk hsafe hv hB0 hB hb mem safe h hf _; rewrite -hk; split; last by smt().
apply KVec.tP => i hi; rewrite nttvE // !pvE //.
by have [] := h i _; smt().
qed.

phoare polyvec_invntt_spec (_v _k : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_polyvec_invntt :
    v_v = _v /\ v_k = _k /\ to_uint _k = kvec /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _v + 1024 * kvec <= W64.modulus /\
    (forall j, 0 <= j < kvec => cbnd (vec_at _m (to_uint _v) j) 32767)
    ==>
    pv Glob.mem (to_uint _v)
      = mapv (fun p => scale p (incoeff 65536)) (invnttv (pv _m (to_uint _v))) /\
    (forall j, 0 <= j < kvec => cbnd (vec_at Glob.mem (to_uint _v) j) 3328) /\
    frameN _m Glob.mem (to_uint _v) (1024 * kvec) /\ UGhost.safe ] = 1%r.
proof.
conseq polyvec_invntt_ll (: _ ==> _) => //.
conseq (polyvec_invntt_h _v _k _m) => />; first by smt(kvec_rng).
move=> &hr hk hsafe hv hb mem safe h hf _; rewrite -hk; split; last by smt().
apply KVec.tP => i hi; rewrite /mapv KVec.mapiE // invnttvE // !pvE //=.
by have [] := h i _; smt().
qed.

phoare polyvec_reduce_spec (_v _k : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_polyvec_reduce :
    v_v = _v /\ v_k = _k /\ to_uint _k = kvec /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _v + 1024 * kvec <= W64.modulus /\
    (forall j, 0 <= j < kvec => cbnd (vec_at _m (to_uint _v) j) 74902)
    ==>
    pv Glob.mem (to_uint _v) = pv _m (to_uint _v) /\
    (forall j, 0 <= j < kvec => cbnd (vec_at Glob.mem (to_uint _v) j) 1664) /\
    frameN _m Glob.mem (to_uint _v) (1024 * kvec) /\ UGhost.safe ] = 1%r.
proof.
conseq polyvec_reduce_ll (: _ ==> _) => //.
conseq (polyvec_reduce_h _v _k _m) => />; first by smt(kvec_rng).
move=> &hr hk hsafe hv hb mem safe h hf _; rewrite -hk; split.
+ by apply KVec.tP => i hi; rewrite !pvE // h 1:/# reduce_lift.
split => // j h0 h1; rewrite h //; apply reduce_bnd; apply hb; smt().
qed.

phoare polyvec_add_spec (_r _a _b _k : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_polyvec_add :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k = kvec /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 * kvec <= W64.modulus /\ to_uint _a + 1024 * kvec <= W64.modulus /\
    to_uint _b + 1024 * kvec <= W64.modulus /\
    sepN (to_uint _r) (to_uint _a) (1024 * kvec) /\ sepN (to_uint _r) (to_uint _b) (1024 * kvec) /\
    (forall i j, 0 <= i < kvec => 0 <= j < 256 =>
       -2147483648 <= W32.to_sint (vec_at _m (to_uint _a) i).[j]
                      + W32.to_sint (vec_at _m (to_uint _b) i).[j] < 2147483648)
    ==>
    pv Glob.mem (to_uint _r) = (pv _m (to_uint _a) + pv _m (to_uint _b))%PolyVec /\
    (forall i j, 0 <= i < kvec => 0 <= j < 256 =>
       W32.to_sint (vec_at Glob.mem (to_uint _r) i).[j]
       = W32.to_sint (vec_at _m (to_uint _a) i).[j] + W32.to_sint (vec_at _m (to_uint _b) i).[j]) /\
    frameN _m Glob.mem (to_uint _r) (1024 * kvec) /\ UGhost.safe ] = 1%r.
proof.
conseq polyvec_add_ll (: _ ==> _) => //.
conseq (polyvec_add_h _r _a _b _k _m) => />; first by smt().
move=> &hr hk hsafe hr ha hb h1 h2 hs mem safe h hf _; rewrite -hk; split.
+ apply KVec.tP => i hi; rewrite polyvec_addE // !pvE // h 1:/# liftw_add //.
  by move=> j hj; apply hs.
split => // i j hi0 hi1 hj0 hj1; rewrite h // Array256.map2iE //= W32.to_sintD_small //=.
by have := hs i j _ _; smt().
qed.

pred acc_vec (r a b : W64.t) (m : global_mem_t) =
     to_uint r + 1024 <= W64.modulus
  /\ to_uint a + 1024 * kvec <= W64.modulus /\ to_uint b + 1024 * kvec <= W64.modulus
  /\ disjN (to_uint r) 1024 (to_uint a) (1024 * kvec)
  /\ disjN (to_uint r) 1024 (to_uint b) (1024 * kvec).

phoare dot_hat_spec (_r _a _b _k : W64.t) (_m : global_mem_t) :
  [ UVec.dot_hat :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k = kvec /\
    Glob.mem = _m /\ UGhost.safe /\ acc_vec _r _a _b _m /\
    (forall i, 0 <= i < kvec => bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = ntt_dotp (pv _m (to_uint _a)) (pv _m (to_uint _b)) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof.
conseq dot_hat_ll (: _ ==> _) => //.
conseq (dot_hat_h _r _a _b _k _m) => />; first by smt(kvec_rng).
by move=> &hr hk *; rewrite -dotp_hat -hk.
qed.

phoare dot_inv_spec (_r _a _b _k : W64.t) (_m : global_mem_t) :
  [ UVec.dot_inv :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k = kvec /\
    Glob.mem = _m /\ UGhost.safe /\ acc_vec _r _a _b _m /\
    (forall i, 0 <= i < kvec => bok (vec_at _m (to_uint _a) i) (vec_at _m (to_uint _b) i))
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = invntt (ntt_dotp (pv _m (to_uint _a)) (pv _m (to_uint _b))) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof.
conseq dot_inv_ll (: _ ==> _) => //.
conseq (dot_inv_h _r _a _b _k _m) => />; first by smt(kvec_rng).
by move=> &hr hk *; rewrite -dotp_hat -hk.
qed.

phoare dot_ring_spec (_r _a _b _k : W64.t) (_m : global_mem_t) (Ba Bb : int) :
  [ UVec.dot_ring :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k = kvec /\
    Glob.mem = _m /\ UGhost.safe /\ acc_vec _r _a _b _m /\
    disjN (to_uint _a) (1024 * kvec) (to_uint _b) (1024 * kvec) /\
    0 <= Ba /\ Ba + 6 * 3329 < 65536 /\ 0 <= Bb /\ Bb + 6 * 3329 < 65536 /\
    (forall i, 0 <= i < kvec => cbnd (vec_at _m (to_uint _a) i) Ba) /\
    (forall i, 0 <= i < kvec => cbnd (vec_at _m (to_uint _b) i) Bb)
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = dotpw (pv _m (to_uint _a)) (pv _m (to_uint _b)) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 3328 /\ UGhost.safe ] = 1%r.
proof.
conseq dot_ring_ll (: _ ==> _) => //.
conseq (dot_ring_h _r _a _b _k _m Ba Bb) => />; first by smt(kvec_rng).
by move=> &hr hk *; rewrite -dotp_ring -hk.
qed.

(* ByteEncode_12 and ByteDecode_12 over the whole vector                     *)
op bytesv (m : global_mem_t) (p : int) : W8.t BytesPKVec.t = BytesPKVec.init (bat m p).

lemma dc12_block m p i j :
  0 <= i => 0 <= j < 256 => dc12 (bat m (p + 384 * i)) j = dc12 (bat m p) (256 * i + j).
proof.
move=> hi hj; rewrite /dc12.
have ->: (256 * i + j) %% 2 = j %% 2 by smt().
have ->: (256 * i + j) %/ 2 = 128 * i + j %/ 2 by smt().
have e: forall n, bat m (p + 384 * i) n = bat m p (384 * i + n).
+ by move=> n; rewrite /bat; congr; ring.
rewrite !e; have ->: 3 * (128 * i + j %/ 2) = 384 * i + 3 * (j %/ 2) by ring.
by rewrite !addzA.
qed.

lemma decode12_vecE m p i j :
  0 <= i < kvec => 0 <= j < 256 =>
  (decode12_vec (bytesv m p)).[256 * i + j] = (decode12 (bytes384 m (p + 384 * i))).[j].
proof.
move=> hi hj; rewrite decode12E // dc12_block 1:/# //.
rewrite /decode12_vec IPVec.get_of_list 1:/# dec12_nth 1:/#.
+ by rewrite BytesPKVec.size_to_list /#.
have e: forall n, 0 <= n < 384 * kvec =>
          nth W8.zero (BytesPKVec.to_list (bytesv m p)) n = bat m p n.
+ by move=> n hn; rewrite /to_list nth_mkseq //= BytesPKVec.initiE.
by rewrite /dc12 !e /#.
qed.

(* k encoded polynomials in consecutive blocks are the encoded vector         *)
lemma bytesv_enc m p (v : polyvec) :
  (forall i, 0 <= i < kvec => bytes384 m (p + 384 * i) = encode12 (toipoly v.[i])) =>
  bytesv m p = encode12_vec (toipolyvec v).
proof.
move=> h; have ->: toipolyvec v = decode12_vec (bytesv m p); last by rewrite sem_decode12_vecK.
apply IPVec.tP => n hn; rewrite /toipolyvec IPVec.initiE //=.
have en: 256 * (n %/ 256) + n %% 256 = n by smt().
have := decode12_vecE m p (n %/ 256) (n %% 256) _ _; 1,2: smt().
rewrite en => ->; rewrite h 1:/# dec12_enc12.
by rewrite /toipoly Array256.mapiE 1:/#.
qed.

lemma ofipolyvecE m p i :
  0 <= i < kvec =>
  (ofipolyvec (decode12_vec (bytesv m p))).[i] = ofipoly (decode12 (bytes384 m (p + 384 * i))).
proof.
move=> hi; rewrite /ofipolyvec KVec.initiE //= /ofipoly; congr; apply Array256.tP => j hj.
by rewrite -decode12_vecE // /subarray256 Array256.initiE.
qed.

phoare polyvec_tobytes_spec (_r _a _k : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_polyvec_tobytes :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ to_uint _k = kvec /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 384 * kvec <= W64.modulus /\ to_uint _a + 1024 * kvec <= W64.modulus /\
    disjN (to_uint _r) (384 * kvec) (to_uint _a) (1024 * kvec) /\
    (forall j, 0 <= j < kvec => rng2q (vec_at _m (to_uint _a) j))
    ==>
    bytesv Glob.mem (to_uint _r) = encode12_vec (toipolyvec (pv _m (to_uint _a))) /\
    frameN _m Glob.mem (to_uint _r) (384 * kvec) /\ UGhost.safe ] = 1%r.
proof.
conseq polyvec_tobytes_ll (: _ ==> _) => //.
conseq (polyvec_tobytes_h _r _a _k _m) => />; first by smt(kvec_rng).
move=> &hr hk hsafe hr ha hd hq mem safe h hf _; rewrite -hk; split; last by smt().
by apply bytesv_enc => i hi; rewrite pvE // h 1:/#.
qed.

phoare polyvec_frombytes_spec (_r _a _k : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_polyvec_frombytes :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ to_uint _k = kvec /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 * kvec <= W64.modulus /\ to_uint _a + 384 * kvec <= W64.modulus /\
    disjN (to_uint _r) (1024 * kvec) (to_uint _a) (384 * kvec)
    ==>
    pv Glob.mem (to_uint _r) = ofipolyvec (decode12_vec (bytesv _m (to_uint _a))) /\
    (forall i j, 0 <= i < kvec => 0 <= j < 256 =>
       W32.to_sint (vec_at Glob.mem (to_uint _r) i).[j]
       = (decode12_vec (bytesv _m (to_uint _a))).[256 * i + j]) /\
    (forall i, 0 <= i < kvec => cbnd (vec_at Glob.mem (to_uint _r) i) 4095) /\
    frameN _m Glob.mem (to_uint _r) (1024 * kvec) /\ UGhost.safe ] = 1%r.
proof.
conseq polyvec_frombytes_ll (: _ ==> _) => //.
conseq (polyvec_frombytes_h _r _a _k _m) => />; first by smt(kvec_rng).
move=> &hr hk hsafe hr ha hd mem safe h hf _; rewrite -hk; split.
+ apply KVec.tP => i hi; rewrite pvE // ofipolyvecE //.
  by have [_ ->] := dec_coefs _ _ (h i _); first by smt().
split.
+ move=> i j hi0 hi1 hj0 hj1; rewrite decode12_vecE 1:/# //.
  by have [c _] := dec_coefs _ _ (h i _); [smt() | have := c j _; smt()].
split => // i hi0 hi1; rewrite /cbnd => j hj.
by have [c _] := dec_coefs _ _ (h i _); [smt() | have := c j hj; smt()].
qed.

phoare recode_spec (_p _a _b _k : W64.t) (_m : global_mem_t) :
  [ UEnc.recode :
    v_p = _p /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ to_uint _k = kvec /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _p + 1024 * kvec <= W64.modulus /\
    to_uint _a + 384 * kvec <= W64.modulus /\ to_uint _b + 384 * kvec <= W64.modulus /\
    disjN (to_uint _p) (1024 * kvec) (to_uint _a) (384 * kvec) /\
    disjN (to_uint _b) (384 * kvec) (to_uint _p) (1024 * kvec)
    ==>
    bytesv Glob.mem (to_uint _b)
      = encode12_vec (toipolyvec (ofipolyvec (decode12_vec (bytesv _m (to_uint _a))))) /\
    UGhost.safe ] = 1%r.
proof.
conseq recode_ll (: _ ==> _) => //.
conseq (recode_h _p _a _b _k _m) => />; first by smt(kvec_rng).
move=> &hr hk hsafe hp ha hb hd1 hd2 mem safe h hf _.
by apply bytesv_enc => i hi; rewrite ofipolyvecE // h 1:/#.
qed.

(* the re-encoding equals the input exactly when every value is below q       *)
lemma modulus_check (x : W8.t BytesPKVec.t) :
  encode12_vec (toipolyvec (ofipolyvec (decode12_vec x))) = x
  <=> (forall n, 0 <= n < 256 * kvec => (decode12_vec x).[n] < 3329).
proof.
have hd: forall n, 0 <= n < 256 * kvec => 0 <= (decode12_vec x).[n] < 4096.
+ move=> n hn; rewrite /decode12_vec IPVec.get_of_list // dec12_nth 1:/#.
  + by rewrite BytesPKVec.size_to_list /#.
  by apply dc12_bnd.
have he: forall n, 0 <= n < 256 * kvec =>
           (toipolyvec (ofipolyvec (decode12_vec x))).[n] = (decode12_vec x).[n] %% 3329.
+ move=> n hn; rewrite /toipolyvec IPVec.initiE //= /ofipolyvec KVec.initiE 1:/# /=.
  rewrite Array256.mapiE 1:/# /= incoeffK qE /subarray256 Array256.initiE 1:/# /=.
  by have ->: 256 * (n %/ 256) + n %% 256 = n by smt().
split => [h n hn | h].
+ have hx: toipolyvec (ofipolyvec (decode12_vec x)) = decode12_vec x.
  + rewrite -{2}h -sem_encode12_vecK // => i hi /=.
    by rewrite he //; smt().
  by have := he n hn; rewrite hx; smt().
have ->: toipolyvec (ofipolyvec (decode12_vec x)) = decode12_vec x.
+ apply IPVec.tP => n hn; rewrite he //.
  by have := hd n hn; have := h n hn; smt().
by rewrite sem_decode12_vecK.
qed.

(* ------------------------------------------------------------------------- *)
(* Ciphertext encodings: d_v for one polynomial, d_u for the vector           *)

lemma dv_dset : dset dv.
proof. by have := param_sets; rewrite /dset; smt(). qed.

lemma du_dset : dset du.
proof. by have := param_sets; rewrite /dset; smt(). qed.

op bytesd (m : global_mem_t) (p : int) : W8.t BytesPoly.t = BytesPoly.init (bat m p).
op bytesu (m : global_mem_t) (p : int) : W8.t BytesCtVec.t = BytesCtVec.init (bat m p).

lemma bytesd_list m p : BytesPoly.to_list (bytesd m p) = mkseq (bat m p) (32 * dv).
proof. by rewrite /to_list; apply eq_in_mkseq => i hi /=; rewrite BytesPoly.initiE. qed.

lemma bytesu_list m p : BytesCtVec.to_list (bytesu m p) = mkseq (bat m p) (32 * du * kvec).
proof. by rewrite /to_list; apply eq_in_mkseq => i hi /=; rewrite BytesCtVec.initiE. qed.

phoare poly_compress_spec (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_compress :
    v_r = _r /\ v_a = _a /\ v_d = W64.of_int dv /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 * dv <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) (32 * dv) (to_uint _a) 1024 /\ rngq (coefs_at _m (to_uint _a))
    ==>
    bytesd Glob.mem (to_uint _r)
      = encode_poly (compress_poly dv (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) (32 * dv) /\ UGhost.safe ] = 1%r.
proof.
conseq poly_compress_ll (: _ ==> _) => //.
conseq (poly_compress_h _r _a dv _m) => />; first by rewrite dv_dset.
move=> &hr _ _ _ _ _ _ mem safe h _ _.
by rewrite /encode_poly -(enc_at_list _ _ _ _ gt0_dv h) -bytesd_list BytesPoly.to_listK.
qed.

phoare poly_decompress_spec (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_decompress :
    v_r = _r /\ v_a = _a /\ v_d = W64.of_int dv /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 * dv <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) (32 * dv)
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = decompress_poly dv (decode_poly (bytesd _m (to_uint _a))) /\
    (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j] < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof.
have hdv: 1 <= dv <= 11 by have := dv_dset; rewrite /dset /#.
conseq (poly_decompress_ll dv) (: _ ==> _) => //.
conseq (poly_decompress_h _r _a dv _m) => />.
move=> &hr _ _ _ _ _ mem safe h _ _; have [hb hl] := dec_at_coefs _ _ _ _ hdv h.
by rewrite hl /decode_poly bytesd_list /= => j h0 h1; have := hb j _; smt().
qed.

phoare polyvec_compress_spec (_r _a _k : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_polyvec_compress :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ to_uint _k = kvec /\ v_du = W64.of_int du /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 * du * kvec <= W64.modulus /\ to_uint _a + 1024 * kvec <= W64.modulus /\
    disjN (to_uint _r) (32 * du * kvec) (to_uint _a) (1024 * kvec) /\
    (forall j, 0 <= j < kvec => rngq (vec_at _m (to_uint _a) j))
    ==>
    bytesu Glob.mem (to_uint _r) = encode_vec (compress_polyvec du (pv _m (to_uint _a))) /\
    frameN _m Glob.mem (to_uint _r) (32 * du * kvec) /\ UGhost.safe ] = 1%r.
proof.
conseq polyvec_compress_ll (: _ ==> _) => //.
conseq (polyvec_compress_h _r _a _k du _m) => />; first by smt(kvec_rng du_dset).
move=> &hr hk _ hsafe hr ha hd hq mem safe h hf _; rewrite -hk; split; last by smt().
have h0: 0 < du by apply gt0_du.
have := enc_vec_list du kvec mem (to_uint v_r{hr}) (vec_at _m (to_uint v_a{hr})) h0 _ _.
+ by smt(kvec_rng).
+ by move=> i hi; apply h; smt().
rewrite -bytesu_list => e; rewrite /encode_vec -(BytesCtVec.to_listK W8.zero (bytesu _ _)) e.
congr; congr; rewrite /to_list; apply eq_in_mkseq => l hl /=.
by rewrite /compress_polyvec IPVec.initiE //= pvE 1:/# liftwE 1:/#.
qed.

phoare polyvec_decompress_spec (_r _a _k : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_polyvec_decompress :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ to_uint _k = kvec /\ v_du = W64.of_int du /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 * kvec <= W64.modulus /\ to_uint _a + 32 * du * kvec <= W64.modulus /\
    disjN (to_uint _r) (1024 * kvec) (to_uint _a) (32 * du * kvec)
    ==>
    pv Glob.mem (to_uint _r) = decompress_polyvec du (decode_vec (bytesu _m (to_uint _a))) /\
    (forall i j, 0 <= i < kvec => 0 <= j < 256 =>
       0 <= W32.to_sint (vec_at Glob.mem (to_uint _r) i).[j] < 3329) /\
    frameN _m Glob.mem (to_uint _r) (1024 * kvec) /\ UGhost.safe ] = 1%r.
proof.
have hdu: 1 <= du <= 11 by have := du_dset; rewrite /dset /#.
conseq (polyvec_decompress_ll du) (: _ ==> _) => //.
conseq (polyvec_decompress_h _r _a _k du _m) => />; first by smt(kvec_rng).
move=> &hr hk _ hsafe hr ha hd mem safe h hf _; rewrite -hk; split.
+ apply KVec.tP => i hi; rewrite pvE //.
  have [_ ->] := dec_at_coefs du _ _ _ hdu (h i _); first by smt().
  rewrite /decompress_polyvec KVec.initiE //= /decompress_poly; congr.
  apply Array256.tP => j hj; have hb := block_le du j 256 _ hj; 1: smt().
  rewrite Array256.get_of_list // dcd_nth 1..3:/#.
  rewrite dcd_block 1:/# /subarray256 Array256.initiE //= /decode_vec IPVec.get_of_list 1:/#.
  rewrite bytesu_list dcd_nth // 1,2:/#.
  have := block_le du (256 * i + j) (256 * kvec) _ _; 1,2: smt().
  by smt().
split; last by smt().
move=> i j hi0 hi1 hj0 hj1.
by have [hb _] := dec_at_coefs du _ _ _ hdu (h i _); [smt() | have := hb j _; smt()].
qed.

(* decompression followed by compression returns the ciphertext bytes         *)
lemma recompress_poly (b : W8.t BytesPoly.t) :
  encode_poly (compress_poly dv (decompress_poly dv (decode_poly b))) = b.
proof.
have hdv: 1 <= dv <= 11 by have := dv_dset; rewrite /dset /#.
have ->: compress_poly dv (decompress_poly dv (decode_poly b)) = decode_poly b;
  last by rewrite sem_decode_polyK.
apply Array256.tP => j hj; rewrite /compress_poly /decompress_poly !Array256.mapiE //= compressK //.
rewrite /decode_poly Array256.get_of_list // dec_nth 1,2:/#.
+ by rewrite BytesPoly.size_to_list; have := block_le dv j 256 _ hj; smt().
rewrite bs2int_ge0 /=.
by have := bs2int_le2Xs (mkseq (fun i =>
  (nth W8.zero (to_list b) ((dv * j + i) %/ 8)).[(dv * j + i) %% 8]) dv);
   rewrite size_mkseq ler_maxr 1:/#.
qed.

lemma recompress_vec (b : W8.t BytesCtVec.t) :
  encode_vec (compress_polyvec du (decompress_polyvec du (decode_vec b))) = b.
proof.
have hdu: 1 <= du <= 11 by have := du_dset; rewrite /dset /#.
have ->: compress_polyvec du (decompress_polyvec du (decode_vec b)) = decode_vec b;
  last by rewrite sem_decode_vecK.
apply IPVec.tP => n hn; rewrite /compress_polyvec IPVec.initiE //= /decompress_polyvec KVec.initiE 1:/# /=.
rewrite Array256.mapiE 1:/# /= /subarray256 Array256.initiE 1:/# /=.
have ->: 256 * (n %/ 256) + n %% 256 = n by smt().
rewrite compressK // /decode_vec IPVec.get_of_list // dec_nth 1,2:/#.
+ by rewrite BytesCtVec.size_to_list; have := block_le du n (256 * kvec) _ hn; smt().
rewrite bs2int_ge0 /=.
by have := bs2int_le2Xs (mkseq (fun i =>
  (nth W8.zero (to_list b) ((du * n + i) %/ 8)).[(du * n + i) %% 8]) du);
   rewrite size_mkseq ler_maxr 1:/#.
qed.

end VecLink.

(* ------------------------------------------------------------------------- *)
(* ML-KEM-512, -768, -1024                                                    *)

clone Parameters.ParamsT as P512 with
  op kvec = 2, op du = 10, op dv = 4, op eta1 = 3, op eta2 = 2
  proof param_sets by done.
clone Parameters.ParamsT as P768 with
  op kvec = 3, op du = 10, op dv = 4, op eta1 = 2, op eta2 = 2
  proof param_sets by done.
clone Parameters.ParamsT as P1024 with
  op kvec = 4, op du = 11, op dv = 5, op eta1 = 2, op eta2 = 2
  proof param_sets by done.

clone VecLink as Vec512 with
  op VM.kvec = P512.kvec, op VM.du = P512.du, op VM.dv = P512.dv,
  op VM.eta1 = P512.eta1, op VM.eta2 = P512.eta2
  proof VM.param_sets by exact P512.param_sets, VM.KMatrix.ge0_size by done.
clone VecLink as Vec768 with
  op VM.kvec = P768.kvec, op VM.du = P768.du, op VM.dv = P768.dv,
  op VM.eta1 = P768.eta1, op VM.eta2 = P768.eta2
  proof VM.param_sets by exact P768.param_sets, VM.KMatrix.ge0_size by done.
clone VecLink as Vec1024 with
  op VM.kvec = P1024.kvec, op VM.du = P1024.du, op VM.dv = P1024.dv,
  op VM.eta1 = P1024.eta1, op VM.eta2 = P1024.eta2
  proof VM.param_sets by exact P1024.param_sets, VM.KMatrix.ge0_size by done.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemVecSpec_UAGL_Proof.ec ◇
║  kapsam ─ 23418 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  e726991a3e58614acf1852c95ed4943c874ecfb2ea0d6f7eb4f7b559d40c355d50c94b0125866a7c8b78c663007521ce2f2cb98acba6deb99c5d73ea86ae2a00
║
║  f62fe08bab20916745f84338bcfa6d6c7020850f33f23b9c8472a9e64f838f2ac5e62c73d163603bdef1da661c729fceb50a5b07019d2d95d261bb3c67d642b2
║  d5f0d0280df9f4aa83897b43f6bc753ad46dd7624e1cff604b6c8784dda95260b7b7eb3943d63d6b931bf182a1ebbc0e5b9b32086548c1a303c462de50e7ea92
║  10291855ddabd101d09fed6d355d63904c69f7943f6a1028de009b05ca3c702f479dacb2ce70c39cd29adfa07a6f804eb2c40f2ef1364b80042155968843f19c
║  fae47356c09b060c8e3c4f84ae670443bd1edbb12d524383933d50332c896a6ad5c9adc158207bebbf670e59756e413266db5f3dcc3c59c0f6f2b3b3eaf477da
║  819cc39327eed065a748941a7bf73168ce55022a91883622a06941d7eb96de9e0de29a2e622483b0829695373069e04795582626df082015d9a02f425555c3eb
║  9d525e879a196f1aee63679b1db2209ea887711720ba071f40c45add91d3782bf8b57efefef8aeadbe31abd8df5e1d65b0695bc051e035a78c423a43b8d95895
║  1612c35fcdd3a0a33343b299493c043ffa109668413354aa8a87bc9834b2b2e6ac67303af8fe5585dd636f6f895fa8f9894d464b34122d8ad96ed0a39940bba7
║  bde37a71443748b4496cca5439fdc0f2aa81819da4fe189c835a83e324c4d55a2af3d2c0543cb4dc78a5c71bd7023170b10719b7b3de3dd57695dce377ede1f6
║  069db5c8af752a7f83e61d2dae2d49b7ab15f21973227c181021040f592e4cd369aac0bacb4649df04fb318d2e1603592db6f9c43bdfb4d70c0942a033aef408
║  038ce39114fb99434f9a655fd34b91fc685b563e6ae148bac6671ded6b334d717306532b575b8ebfba6426f5f8e80c4426d9bd32f67253d7db91476dc05717af
║  c2a4911708136ab0b30ea9b2d914039ed4105273e4661f4eb214b8e45668eb01c488d71a9fcff4717b76619e35376f1250374f5f6dc4d3b045c8ede19df00093
║  cf491246f70ee2a274e42809666d9c7eb3ae1ae395ffa453c3d1063d17adcc81bed0043e403e47c9c1e88dc007ae6244526cd84aed490464a649b3146c564356
║  146629fbe36d73d114cfd19565ddb7c0ec0b49a08f907e8b8af1c9024510ebc8ed23aae97af47b6a27457f39de54b660249012f6702f82facca3140765e457bb
║  b8b8f0a40000773716a8055320821ebd5fb014959f1fc7ec5da60c78871b6cce73898b2d6ac1e596515a8ee2b72989b478d685b83e3d39c7539a7707e1d3c1df
║  9bce2003451e46e77e48a042944ea175ce8e8192d460c53d8f84f55210b61378836af084c866b6b712d93e38c0c8906a2d4a26b38599ab4e090252f2ce217d62
║  20b601950995cfa4aeb770015495ee6d0f5b70345bee6b6fed249e63535dfc1a0766e2dcb86fd92e72a872d216b09e5c123da8c669bea25b08b27639c0f1b22c
║  0a37f4c3f6aa8302cf06d9e04700d5e8c488069c2becd3467cc615b2ce450674b880ac4ad9a4c6207934d5e0fb813c82a6147a551dd4582626f19cfa4e87d29c
║  2a2ca5877fca47407f5bf44fa2fac30e28467d37830aa0d952526dc275afe5310a107d385e4c5e04afff6cb1f14c988e916860b1f644e6df163cd13dfc12f27c
║  11e889d09e237e495561a4bd6f64db17088c2d3bd82702fdf2b70d682bd6e4891b6995f6a231b4ab058128919cb4cc45b7fcfdf78a8d66039fb3b394a1acd4b6
║  2f93e1e351c0d3ff901906a9882d03b904ab228d440108eaf2ce28f5445a1053508e01337c7fb790cf88b2bccc4e84d94737ec498eba0fe2ce752ff38e0b078b
║  178ceaf78e9eb40aceda7a56643413c05311f2abce69800f62a370e74137c4b4b755c964dca8b80d2a8f291bbc364ca0e634d3fc0632138564f86de5201c1caa
║  27e57e5a96ffc08fbc2e9d940badfc2440225b74f6cd99ceb42c4db6dbf020f2fe7ea615a29771cceb34da499d9b72958579de92d4b8e0f44cc85c425c391dea
║  879c7d6cec55e0d2d6aaf01812e69508d9d48b8c0f4547f175d0ff3b9eb7f08e016930828b4a6acbcfade4a34908f766292021ce5ab16210118a065e798a830e
║  11fb050ec97b2a5dc9e6e16ab3c9aa47e9ebe319092b841618dd3bf10c642f1ed3c0d7d8dd00c038d463ca7aebbda7923644b8b4ccf8fc87ae313f0e3b235696
║  7daabc3478c073813e5e3b7944361dafd1e6fad6f4a47983e5b49c892c02d48d3a41a656de33a802716882f807a4ffa06fd2d0099f0b1ef042fb807322f15f18
║  f926c02af598de95b290b222cc27aceb0447daaf5a674a33172d0905a0d4bd46431bdf9526c05bedb553ba381c3917645b13bf3f440b686aacf084af7f24bdd2
║  bc531f02ba43b4fd2741d74344a60b407bc00003d0a5d6a4304fd5f0eed0bd99f6ddf2b771f77cc167baee52f5f90ee1f6188494370fc87bbe3e16b7506fdc1d
║  43ade09a12b4e8bd86419002c4c1ed05395aa269efbace924f6ac108536a45e5c51e3d232cbcc246e9cc4700bdb94d9bbf1a0daecc9c4c5fc2a8f79fdcdc0c66
║  c14a4f11f6cc32aef814e67aa5e89fc0043e4c56ebbab5d12c7b8c0ca3386f0c2e5a84e1e685f5986eb32705cc190308757184c5a3e6f428801b1d45574878a1
║  7a84fdc8e4501b81ab833fe8018201ae3971166ef4b2fba04e4595516238ab96eb434d82bde0ce38c77620a20b4c864a86061a97b2c22ded614320fd085f9154
║  5d8c94744de5bd6419c69c92b0a99f32df8d809b45f74518984d3bb982b5089ac8c6f3f14a0ed06b2d1d7fd32331bb3923ca41ab9f0d3f41b31ee5977bb14e6c
║  84e295677b63c9efff767e8b70d347a23068176df22b58e46f4a87bf05bc1adfe46afad3ec397e78e8663dcd2882ca9f5c7a348aa4ef41f0bb0e56e89b49df58
║  974434ead3d8b7bad2dad6fbe362e75de851313637ad185492df4ebbec5da2624591230d0a4dcbab412b63cb88be4e6458f03a0390ba54bd7b620e516b65c8df
║  fb200e563645eb0985e3fdf2273d16eb3ecc520790a169ce2b61feab2bda4ba9e30fa9329488abeb6e619ea9ffdd5bc07172570b82ca6f64d2b8726605eed1d5
║  1707d5e508daf84a23c14e204f85e5b1f135bb8b68f3fcf2e3cb01267dfb2f6e30bb63fa4b48c96b1a7ef0e29f64fbe2895f77e7bcfe663b0c7c303d5aac4cbd
║  de34bc5f4dbc674bfd50577d0460cdcf9146a294606e850e90c844530e4f711fcb351b13e7c7e4cef17229c5cc040dbfce007947c6a64e9d80790faef6a5050d
║  8799839ef9820af900a5ecb86114b59f228e751dd96b22643ce8538b45b7992b7fd3fe5704fd45de9c277fafac10b7f16f5e81333d9e2d52904f9ebeae0cc159
║  1e6e2ff9f0462785db45960ccb3b06067f5663e87382462afe8d7e91ba710cb9ee2292dac1cb3476a38d9a9cf94b97c82cedf88d281f5c8bccb98fa3d01a6a32
║  3e6902c12574a831c69abc93934afc42451d42fd87388819b185791060d86f3c030085634d74b73fbb047758182b42c38b2eb78b3e7b35e079f99e5cb933928c
║  f36dc91dae4b05e530a42be0cb8adcb25590d8615a2b5fb03008cdc9315e8af7f69b11f84a6ca514198325a3cc78dd78d7ab67736701c19ac9b1c3fe5fac161d
║  6af067122e11d16e63e037be7b33caaa53046ae765cd9e3c0762e5dcc1856bc5cacb4077e2b29c3d492133ee035bb118d531e3f978e036012e6d9c3105bf83ab
║  f5ed6e1576c298d370a7a0cc7f4cc17eb874eb365202d4892d8f7903a461639b0c0b55323269286c737d59fcc06b0af0703a8bafab1b72cb2108bf052945a903
║  0b36176098d7dfa025bd99ddda0d29a5ba5bad822dcdecb896ff1d7f3415a3f9ada78489c1febfbcb9f3b641fe1dfeb3d79dd9682ed6926c202f04ad4fca9fca
║  e6bed47cac67bea6ed2b5146c314104847bae678cfa7f0610004fe0105942aedce80d64a8ed546094290c9f7b21320a7a103cbcabf260a978dd3ce26607e42c6
║  346bbae41917ab214b744d81ba2f5e50ff7714bc50f7c65ca8c0a4bcf833b20a6e3c7e3e8349e05601185e9930f035f3c2d56f6cd3fe4aa0b066edcdb36bde21
║  d9eec33132201397ec9795d9b953ec0401f7147a8dcbbe58d5a2f45e77c92bf64400655f0f1312b2f4fc8a3239e3627332b88e9a0073d8abc4ce459a774a6b87
║  15d1ed204b0d5c997cbaf7d2b916be033141cd081215962b9dcd903bae026c71e9b3d3abd6d209797278fa213fcb44656ff2255f19fbfc81d95a01fa976d7dd5
║  311824bbdc385aba47a7ca8b7e430452d216dd19f6c4b84e3e7f1cb87e47c827098fb1d84d1b4710579ea383b41b72f35bb542188b64934c449d3b5f6063fb86
║  2a81ffc19276e9f5f0edca3c7306c6cfde9feab3c16ae4d500210735fce1e5ca9b3ef558612faeba7ce784e71b5012a04e1215cd1e0c246c0b2b0bae1f1b0a49
║  4e589ddf61fbecf4ecb2efd8b8a598db12232ecf4765aa2ef64b14759cdce1b242b7cf365c1b041fa592bf401e191f508a0e59e6ec3472fa20a3ac67b85c6e86
║  90775fa67f9f24d8ad0ff5814be448b9f13939999912ea0a426f92fd8a55d0d7dbeb5876267246fd9b89b14d574da8dd7924ffa04e310f590bdad8302a1286e8
║  061e14776a642ade91e2795cd4365a5c5b009ccdc561ca5f3ccd2c54495528dbe0c187b10cd9582410869d29a54c61dc85771d057a2ad554a81aa7290c8ee5ba
║  765897ebde6f7dccbd49f9c3c04c7d8c80aad02cc7cad04fd271e43d4be74f09985344c5e225334665fc74447cc99cd569076d5b4a7abb4497d65e5081382ef4
║  abdddd10aaf97ddc5e449c16b16c1ce8c9b061268cf73c3301fcdeb463752c970611ad14f970e3421a0c04f136b08e5e9400f7038bbd7c758d76e79b92ebfb22
║  f6c55c840b56d17e98b80b2c65a09e2e3d448efbb86f9342cd6176cab8c10ec5d3ea4c3a0fcf3d98107acdc9d986f1545473098db2989885fbd6e5bede792369
║  07842c180156718b3b0c3331e387d6ef46252b55f6e7d7ce73132550a72220a3559a421c6a167c3adac64efb119fbe76781091c4b5a24935c83b29116ecdee8c
║  a4f6e3967c727ae327eae02acc8f3be43ed3b8d6d64509ce22c09d7e16b166f314cc79278ad3e04f0928f4282fc54a86f3e9e71edf624be033166332a43984a7
║  5f98964cd515ff5ee638abd396ba0ff80410584f41217cad067881381dd6839c510e1554720b816378033b1bb76d940ba3ea741d42dd09a66d47a267f2dfe607
║  8944807ebd00a13d87ced0ee1a5d5a8771cff999faec672f6b2c268b3368a43ce849b9a194a906215aeecbf2df9cc1d6bc54579ca3a21f4f04a238f1e09dbd8b
║  1862e8185fd856f4408a9841e1449fd92afdc430a152fd5183e031232776ce0460d9ec96494b4094a983206739dcc18f249a4e1e392e5f66f1bafe0a49cac3f0
║  2342cd6b6302abdc81560b7c09b5814a0e3080745da5e38cdb370bb69edfd285a10b57aec2270265819b26c710cac21a61d6b59dc3de295ba98706bbc3f088d9
║  c457e2fe0047bb9c2a68b689583d28897ee2ede191aba76027d112ed1b1165659615772b9d47af339501b77c32d68a0eec30db1a6faddc50c2827de1df2bcd49
║  eab316bcd022df204529b8f4c33c1164ce10aa620a2eb3a653a5b0faa40d9c9f4f5def0cec7b7273293afc76282f60d127f2d140097e6a41e818482fcb1aeb05
║  85d5f6c9612e0c650655b414f90c0da5c896ac117378d6ac7446e2c1372e84870e70c0dd8165b5ddc235c9f46ba365be4b710a6376bbee90271f092906424a77
║  7aeeadf4c00a4c8c72c7cdd9143465fe8a60f74274832f4b01647f51921c76717cf023840625a48f8ee8c81fcac4175dcc00ad5357ce6afadc0db61da9df2520
║  efd80d012250fcf7bd0a75bc9a556aef3206ed1f35bdda9fa4f2d3bd53e9b31b9db52910f550897002d333eac9d6cf0564094294948372d21686e0f4653237a5
║  533a35caa0cf02756a3acb81407d3662f2cce41a52a5e23dddda00d21c86727e249ffe7c5b0a54c3bd11a2db30e8bcff8f61d72f2b9463b01f080b18acdeadbe
║  adf71b69901746636f91ae42ff6fe92a2620b827e791c67948ac7fadad4a4227ca2c4d2d1a14aeb7e60cd3de3f0b5ec388ca207639677754daf5ccafb22e9615
║  9a9adef29e1e1822fde73761ce854d47da361451244915220bc2793d3f081cba29b395df7e32f22ad1064df8102623422af6a7f4948252b8ec8e83a00c65767d
║  7b68cb742a66e3437ce0baec3267d5bf94462f0a6d5e7431e6eca700c50e42bb47a23fa85b4bfce52b6a0a9d01be7128edcae7ae7286c6b845578dc13f9e21ce
║  9609fdb126b9a9b5f5fa4ac5e5f900ea9c133b9b07ff1dca56221b118241ebfd1811172907a8b6471ac59e8dc46179bed1469f9114295a8a9e617b07304dc377
║  04323374b9bf46686dbcd20f4f51556c9fade9f0fbfd0b292d3554a7c7f9fa5d7abadee8114a799fe1e8e92e384e555e8c8dced0d8e4c9fe0000000000000000
║  0000000000000000000000060b161f242b3638
╚═══ 1 ═══╝
*)
