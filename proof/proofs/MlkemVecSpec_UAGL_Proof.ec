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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  03ca735274ae55e1b49d48a189d79769388788a4413ab96f98539097646425b18b0eab02da0aa61400d09012742b9f08d79b3cee4a6dfff61400842493618c05
║
║  a5554c230114b557037ac48ba5662ca0175209c37abe7421c3f5ea9daa24d0582e97b5669d9aa917c1114b4ab509a80030153149c948cdfb220e901a4fc093df
║  1e7ae799456d90ffb86c225ac3d4d932cf8f5d4aa7fe8c2542fb6b1f7e600f262b12a08fef3685d9eeb528994bc5e0ea0aa41baec7a09c8791c527e169fd7f0e
║  f4b90ccec97bd4ba518a209f3968f5b3c5cfe7dcafdfe5251551da9a062760df62e418efc27a57b19fe1e041dc415a84600ccd23748572b45d4c6049ce334f87
║  2c67a46a382a07ad4f49008ca1aa717b089b0fd8c70f28dcba654ba03841b8b7876558c2038bc89e15c801285db63e97564c34b45d891d637ec8a20b3c974f9a
║  c262ddaa46ef4254c575cd1c268f26ec7dfb3128412904458d63642b91a050e81f6225c5011a87d9d7e65edf67b3021181d565dba734caffac08739e4b8c51d8
║  11de6c8a0ee0d101aef42717ff0baef63ca3670d66043d823ec3c9ce844629f937433ebfe212f0e1f109e89fd69d386e755c351f53eb9a48475a9724cf1fc54f
║  76ee190984c7543719da1f8fc322b9f3558a66022cfa1a980402460a7bfaadeed34a380ef84d86297467bc88488a5949ca347e593b82d7070a47d394abaddf61
║  ed93df14bf7dcc145ea4133b6c9a7aa95cfde56e9a632d65f0df2d4eea526fa18b9b9ff2257e88077a0bf5257824cd1ed7cfd2fa5338c207aa7d56438491f307
║  d286844b9245156705c60785539f83d40ddaa2e426d7dfd3d0309f477f23ca75ffec4aff5893d5463f56d84bdb0de9b50ffa6f25eb2a3c6ef9e4fcd47adf92d2
║  a0843a391ac53e644e9f1d5926d9c45ad47ca1230e9119066b290919e8720cb33da13fc8d7c39785124ed225c7518b6634b9abbf05b043b9dde3c9515859344f
║  4041adf7180473d9ab21486e7c48340a19a415fa93108b16cc16d98175b74271f625a594dd411c2599ae2155d66e72c5d9a662c04871f374771777d691ca6d24
║  758d89fe6d2a983ee09f11ca33c6ec547e8641b11ba569c831dc774261bfb8d50ea0ce857c872c74edf34058376b1e21bbf27cb229624bb564730a1a6f06ea81
║  59ca21fa254ec46ef18d7e3ffe1ae1a3a0546e1d53738cad32f80195197acfda86af2eb49d429dbd6e9142b83a317956f0251bdb58e6abcfcbbb7d0fdf8471d0
║  aff7182ed7d8d89d6e51b2b7e6f59e8325c312642eba1f2cb0e841b06a1c3416f7d32db197c63138f6df3e699adc52ec3e4e337f08f52620b6e76d279175f231
║  2b129908d68ac9517c107ddb2132f76103d0d8667be8dfe914d39277bf95c4e8e8c00dfb056ed3e472796fda5b8ed39d5b12eaf6a125ad3f7537fd3267ad1f7b
║  8692a2cbb646d000d0c71b6cffc75535f294311007ede4aae847e132e402f4f14a77f220f51230a4aaec733b92caff18fd3ced4816573ae74759922664ac4bc6
║  39fef024a9b38aef3af6e13ff1267d28f09eaff81f136b4f6d38baa692e5b3f5084050b053273baa2751241129feb25631cc12eeda9dbdbb9226bb105921d352
║  062b897a5364c496d9263c40afc11c855bc50a34e5f65c6bb596c6ca105b1fed285adb4bbe9c7349c9e56cbfa647539fe436558efdd9c294a2573f707b3274d3
║  7d9782b83116010edbbc4e338737b4fc5e8f45168994889c3553d0f7035a148480767794a8746440a833b6358fd44b04801d145d1298512ca8368236ea964b51
║  27f127e5d96114cb1d06ea66f8ecb53d9f0908df030394d023df64e720e2a5e1f3f8fc021de9890f7eee4f647d7965ee500aefe21d33862fb73658a35ba87707
║  e8b40bc148c24d1a57de16f0566ae23106f87e67cb1e55a906fb8dc1066ec46c0ba8080199b7f7558907eb9179557261a820dececd62968faa9452e589c3eccd
║  cd7eb0200c276cd56cfb4bb8df1a979104b974602687957569c15eaef71f553270fc23cf38c1ea2c18ea99745989c06bc955cc51dff3d4070bfce003327b0d9b
║  19ce91a9baec54565eb0f84437d02ab6f00e4b8814db0e28064b3d51df4a393c6411871e604f965542ddb6750056e9fce3ac5ba84a01f080c1f645666dcb90b4
║  5aa799d8ee39e56a651900213f8fc90b7eb37611948396deb98b4a86f05c3f60bcbf25406eae7f3b3c0461836a4a9dcae37a188ee2ec645f0ec9fc1eb9d6f370
║  445704b11a7af8e9e97958ad6f1ae739c62b1e4d92a4dd89742f24c627ab6cebd77c3373d4177d236282a64762e19e309447b01cf905d586102af38be7ac6d2f
║  2b5a0012c2ef261a26b661ab4fb1af3f31bdfe951ab5c37824f6cbfa538263f582a28046e8f01b1235c658fc986840b32d74b4b5cb2300761437e6738871bdd7
║  a2fac77ce24329d9b8570ef6f94942beb25980616140a71bbc71206725cb73bcc901c97b1a0f133a3bda77284ad40d9a26e6ff70a666ba0985239ee51a36535b
║  2f04e2fe9e02b5e392b06b394ca32b334382ee0fbebd3f84e3f953884fb4688373a4fa92610bdf3f060c6c2a70986df31f8030c2413fa38b6b733476581dd0e7
║  45008c0213fd25e79599271fb012a1f21eed2d1cc00f385027c579bcb8c4af77aae6a7c746ce763b53abcb6c43bd3647ed828583e52e33f9332f540906a83eac
║  fc1d2f7c8cd336d785f66ed6f91e1bc93b5a5f6c9827727b16a96f00b1c7572728e853755fed19391d6fa40d57515e729c3b4c5a12bf684106c647c8e0a30696
║  4066a97cd270e80a8404ce8fdb3c1ab87b2384bf5c4d98f0972a059844033a17e1228800725c1eb01d6398e197dc81d7d114eadc5ebeae7df58cd39fd655023f
║  584337ff771751d2a2804b32fa29b1ce0d4c75a0b94092865b6a71a1e35ced7abc540de87ecb681fb6007c4787bc8e9af2b5d9103493325d1d80df6e726b061d
║  9dcfe2d9f6ee9a8bd9cc3eaa94443e815c8ee4276f9fdf882bfee34e3ad5365406b22c7b56c881b308576d57022a8c1daebb415bdb00bf4fe73dfeb1f66c2d3e
║  e55745fa4ede4e7f6a3d810b6ef468b083a7e986763bc5afe7067bfc1fefa4305aea190ad962f2ef320491ecba337c0946f4bc2b40bd253ea5c368728456a55f
║  610ec9983551fe89fe109a0ac5962bba6fc0e79d6e3b8b870dc898e537d7914fc1f76664f3d0453f45b6121f90db46b493289cc9652966b3407163251cb903d9
║  fcb5f1819076fd33b84d57e6a8c48d142dcfd0fd2f51be20f91668aed9706b2799b4b5f7508793b6a90c19f1887be98fc2d0b0d3568dc2233b26570abaf1bcf0
║  6f809017aa24ea9ee0ba930ac27f9da51bd9d3538f11f0927ce41beaf5977509833d17f6095fe600fd191e53b38133d3a2c22ad8db7326c03bac2858030cd4e6
║  6c06f26507e5fc47f7b71a5df344786f990d357d9be1c5d70e498d63db5377a9893c6f2f2114b76f0455127ab5f746091395fc4303e4ba8383d7cbce43bf238e
║  8fa517276483c2ea837e9bddebe6f29cb6a997b1fda5564bb7ca6c8e4869d9486bb02820a66db6af3a18aaf1a4e7ebc960ca15938697c203cfac187b5bbb260f
║  18982766a3cf29c2974e0d99b77c3c6d617a60d9b1a52b32541166aabfeed2c438b3f3582630082df93f99992757ea083f87619c9ff7eae5445e1de6d08b6b51
║  f145d4d0882558548943b66b73702119bee1dc844885b69ceafd5039a6f80489643e1b0a008744a3d02911821814a1d23558ec0994415202f72e25904ac7bd27
║  23e4cc8f6efa237578f2fd310c72d6dab686ef2a9ba90ccea60382eb6cfd2283a42d950cca026b72802cfffdbb4873d4ea9950c21585fd31eab17040e88161e6
║  ad47e9627f803ae1bf354de568a388e2ed19e6c244eb2d6dd1ccbabb844cd694e8a60341b784d57a5cb18a7b82dd48bc01f21bb4624a64cb645a6c5ca1b970f7
║  e9602d93c6d6d0977646260fdf1606b6a87612475c7463f8fede2c6773a562b31e78e32994c9f9b4c086b7a0dac865ec71700233c497705966f704a86badc85d
║  f43cd7d0dbc41e6408e5e1dc9dc28df2586888a46ef04269cb1b5c2b5713d9bd8eb2b1e12f65b436619733beb2f7b78d678e347d291fe4c0c60598f3b8b6706f
║  033263f451d8f36875ab7aba3bd350afeda0475eaa4d10e58fb4dba295dd429b2b36dd375e9697696a739a0f21299f77c9e8a1c4c187d14ac6f23eb15fc45b9b
║  f35e0af6e9d1d00ca2ee57bd0d2ecbf48e68abe11a05e6429db7356cc43c14d44db17f71158825a5704bd0d794ddc96da2b1deb9a45f25bfe4ea15e14d9f1e22
║  37008b34f7c6bcb3d41ae31ff47d7247ad4e891c5000c74a42d0e52857a0b317423af9530f2066806e9fe27f471f86d8ef6fc8a1fa96dd70c5ca9a50c4f50c09
║  24b67c8667ce8210474ddf19393fe97568fc80624e34a4bf36972c310a126de00593e8d6a0bf66cad9406dfa008678d3c3bb1cfb7c2dd9020d416bd307d91ab9
║  a027a66b66fa83254d9bee267f4bd548fcb7ac6b61dab156f5bfba71555597d6cc7c64f58ac8fde98320a11f99c700cdc92045775fc5c95a51cd9fc9b9970343
║  443f942efa3e34109e256bc6cb11d1ab6c83b82f79fbbb3a6349ad66ec02aa9c0fc17b86e5e228db9095b67dccf6ab37337549edb04657e6ff9127a11d95b7d8
║  d5c24e1b2ee561ef0f3252df249e72530fb53812c8ab8f217eb21ee29ff9991d9c4b67771530dbacf6166ea2a83473eef7140592346351893b0c864af59b92d0
║  cd8f7a898c22ccf70e36ac4ae4bfcd766b0dd379251a9e1004c33c1acbdef85984de458a2f9f08656e5e83072b8637a8417e02a1ec7e6a7713db1d456a2f7fe6
║  3b5e3565033977ddb9e09ba810e2e615457b87aa4d2bca74cb306627e8312a22a86cd5b67844fb11bb4cf89e009d6d113b6046ec707efc46ca56e0de420a034b
║  c3b8db42374dbcdaa9c0634baa23eb8e531d9d20451cb02ae910adef2708a0893696194f4ff3c3c7e542a34171b3e431d8d6ab0c0dacf370ff5c884713606325
║  cfaed41d2322473e2f9d2688ebb39adc407ace4adfdddafc87bc76ba7d070685f269f173329d2ffbfd9f75f2170b91710f96a93c20f3909a7daa4c2abb3c104d
║  bcbda7e8f49aa99f60cb1a5196838ffb3587f1cc2538ab798a22ec8c00a0a56ddb029006c4cd601f1efac295520c5ceaaa915fda72d5d1d602b97a910b8254a5
║  f562f6b8d8f60cf59851c45e7e793f9cd680c6b84f8721867be1f62a70683287c769679afd0c2b32ddae731944fe988f317a3b6ed6fa04064c2eca314e9ffe85
║  7a283d014201a3bd9ac588c484f804b2b396789f5c513e698df08c57a552f453ff2ae47838107ef19d9398976d3393e4598bc24db95f5a45c698c822474c849e
║  236e5880b12b607bc353ecf62763c44196369134b8784b2948a8c852b58dec921bfad8e2640c3d5dca2a28a6cbc293bce943cb5ff03819a740dd397c41edded1
║  91a69a93c28fc1683aac078829251ad735c2ba1ebe9efa89ba79b6ed579edf6a78d24d8bcd6a4262c0d7fd496532edac353142d2831f2db6d459910123654027
║  129e8a6e295132402586db92c60c653d4bd8671ae279f0efc4f3c9f676c8930e05641ec390af32a54d872f6567e0c86fbbe031161b0f27fbdb946ea913d4ab60
║  d190d110b832a12f7eef020c718a57067c526d0eedbd2d64a4e889eeb315815cb38d3c78c2839faece74597634ea066fdd84cf26ab82db0588830b534b7b9c27
║  0da83b54e7f5a4be8158b54541c61731a2280f76f558de551a7dcc72b20a14915fcd4ec6d386de4b2b16f1ff265b687fb9025a0fd1548195cfbf6fea39635f54
║  ca040aa164eba30566aa1de8aead354a2da4e018902be50d8545221348e65cd88516450eba4504c4ff38de3f595c3869a2cb0f71c68afc41f8edabf05078b2bd
║  85637bc90ada4d8c33930fb018a3a54eecef3aee7c5a124ca8cf100c4af7d18ff19b693e752736475e4ed1cad15b9ea966408a36f8149a477247e5a478e6e8c2
║  4aefd5a08a8708e840d73ee98642f9dc1a03d87d06a2faaddda7df90274736770eb2390d32cd5d961017878e82e06ffa0dca4d083077ed1b02116d20f08f670a
║  1f0ad610d260b99922b665d659e54b39b8a9cc1813ccbc514aaea43d191ce519a3ff0790b9897d463baa349efa33319e63fe9f83d9ffd6d4aef37a6726df58e6
║  6f8047225e24b317dd7b96706e62e1ae43691c150a9baf96f5eed1a784aa264f0994062eaa1f5d6c3072f3804ca3c6becb9dea0cebd903577b5714e348074988
║  6ff28be6025174f52499568991a7baf3e33dbf36f5d857b70b4b501b73fb857dc402d3f9bfa604cc0340ff507b429790b386ccf64071486c352d2f4f739215eb
║  c05e14cc049f25721684440c26baead7abc8a62851aca881909047974ee989d8c13a24fa79303903eb836e1ba3924b0805668622ec1805f3c3781e87aa6b0b0a
║  051d1f223e7209488b91aaeffc1a4e72b2cce1ef023f4483b6dbef2a3f69747aa9d140565b626e71838fe6ed7d8b9db0bfd8f6feff232528337ed90000000000
║  0000000000000000000000060d141b222c353b
╚═══ 1 ═══╝
*)
