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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  685daa12b499cdbb9d80d40f10b1cc1c78872d2db6a728fbac63d557c9facfb732ea85e8b3fb52d73f5466d6026a880a9179c8ed2e19400227ba13aad0210501
║
║  5d6fe449cd56288e54f721e8aa58781d0f50eb7f6e93c010f33693388c1af9959c1d20eb811e01d809e69e793faff0bc8c64b23da09f791f8d393e91fde62aab
║  df316d9a1a1f8f627a701b37811b830decbc4bbb5551ce6b51e817629add361d0cf89c314de4f865e2ed06beaf6ca944aac236327ee67ef2067f78bb5e4fdeb3
║  f84d5539aa2ab270a8d7e8a1c1a187d84a138ef47771ba75e586260669ebbd0c18aee3fa977f91988efeae2d4dab156611e6fb18e67fa534cf38334d73d78af0
║  c94c92872149a4256f4bf64b8c76e2c3f0789420de13ddd90d9808f968e092b37f066bba0cb4cfc5cba91a4d783faa4900adc9db3cce6207891e770cb24ffcf1
║  a385d3d010d9e15706f725032d095e8b257ca239cdfd0636e545b6c7005c61ae1a0cfe35ab934ebbb8e70568267563a154cbfbf96636d44802fc2589f468cbba
║  9e2aa864e99724be2f564c885728461f785344f0b27bebf81523e84568eac5bf9e61204c15ea2597855049ee5d2d1c477c137666b0dacafa1a8b64b4a720e519
║  f5d749099309705d49aeb1e284b1e8ad7bf1ca551cde7c267a7d58bacc53aa31fc6fedfad932eb22cf750b4779989f7ceb541850143434a4994a4aa8d14b55fe
║  aba739e7b6d1bed69c5bd03206c77d27754e672c4934492146601e768a73b33605a42cb156693ae4111dda54eaf8c64378c15eaf0f2d6c881fb079bfd6562ebb
║  1e53500fe0505152dcb8343a07ed7dcde6768571c58b9a21d5f1767a2657301fd2374f7f3a53ea7b588274065d2be930b9136581712f184c3b5e2f3c11b8eff2
║  ef8857366794318f91542661113e1ae6069b2ca69b07dc03529c6b9a98efee43f9f3dd15eef8c16ad4bcfc1a064cf577f63cbae24f37839761694b86372beaca
║  684a8e1b3fe9eaf153729ef16e3d401551811e17b85fc7702e052bc7798ea11babdc61c2373a60c76efadfbac30375d33834ee0b6489ab1465d8a41bd2e3c8ab
║  c6b9b384932cd46284b54c8d6a0d3ea1406df3bbec5fb1ba038e4b0502d784523bb4a3ecf54022d889389789d8c3290ad5f5f82348c926fa6bae546f23e59dcf
║  007a64056a996a4772ae11d3553b9fe542aa98f1be250dfbad1ea931fac9b73434ab1aa6c4fc2bebcf192095faf4cce0b6e7213bfa35252b2c01ef1f7c37e2ef
║  9add1c19a46afb47c8441e6777f7c818049a49ff752d80a42dd7529308a57b5852c33ea723f4ab425a41e2b18efeeadb4a4f9b7e04a7efff553f15a71b878125
║  8f2debc37dc48ffcc10005c750c289f669fd7ee02e01a79398d99de00510e8b2a79de1a6f3fc2ba2cad26e1c59af38d91f87f5053287633bd37ab34605083ec4
║  5220578c90e40fdcdbd0cbcfe4252dfac0cc2006ac19c2074c9cadd497eab7430417fc88d69e6ea061d640cb5b1c6826a57e2d4644a0ad35e37a86dd05c5ad95
║  87cacbe93b762168dd76e37a819ed0d59a7360a52c84ea018f2e423808bf67fa1dcc5a4f7154d1f2f997efdcacff8a2d3fb8607ca9c8e790781333eb053266a7
║  cf5adb6878161d0e77a0f3a81700756eb55091d0c74c979ee123007b74efc0d75075145a79dac85a3e0b919e3972228f9f66547d7de30bc57236e928552dfb52
║  dc26e51e04666dab582ee3732c3108a006ba99a5aaa8d7efc98179c215e2fb690be4485c836b190d59877e6c6d6d89ac1f4f61d777ded7cb8dd098910ea68ef4
║  a70c5a9a679c2b268f0cc4b617baacb0bf7069caad84bf03438e0e579e14968004d10784d5aa5209d991290d795cabab55c4dc48e985bc96c6c53b6d1bb013a3
║  bd135ba8bdb723ff2d8b08af0348e8820f5383be8626ba9372997a3d621e3eddf5611e04a0212f919ae9dcadcfe481a93d3d219ecce257b760406ca9a9195a0c
║  ee1568b7c30d0ca82e4f5e97a9370eaffb464ce5f73693b7b696ea933fd05a527b74448344d5c861dbbc6702ac28732013df781d0074396ea772157c0f12d4a7
║  ec1aaf35d60ed7f81e358a7faed985c16a9ac60975202f2b83cb994850a2daf61def693e5fb96d3bac3321b1b626cc1ee026890dabe5dde3e19003baedc554bd
║  30338ab23f8975e62b9a46816f86f4be97d40e700c450e67a6c69b48303b6f0d640c40edaeae09cb05edaa3fb165ea529bce6276cd9c0044f3c90e22245af694
║  536fce1c9ddfbe560a3e3005581e4ad5f03d9a6565871388da2c989be2a248fa5fa318077b3642f2d9d16dea53eef3eb9537536cb6471da1d0d7da1aaa41dc98
║  09704a52e97d1700f8dce455fc0c807233939b91f9299f373bae7453909d3773dd34cc25bcc73e8054004ad551116d0c09daebe8bf8b6bad5344bb23d9f94d96
║  d07a4f564836d4805f68364d674194b3bdef8a0bceb111dc994b540479043692a24cdad9fca05118d820110dc966ea34e7fa612e4512fcd7d2cf80ac2681699b
║  8dd807aee051182694f73368fc61c3e493b865d4783731b7f1453397828b98cbc7ab63ee5e71a30f9a218970732fa4b489c9f57fa4df269556b12e9749084d9c
║  132f7df4083b39fe4fc4ea893e5f39eac308c4a4037e439cafafb3a385f022dcab5dd797d150f1c4b0641b57a1d776afa459ef38119f5c590826c2c106eb667e
║  21b5e9531b11a20d0ec28c01dd33282a600983c08d321dcbcf67401659b0afe70ec827a9afd0487addf159b2b8b9b90b48592e6fae560fdc8e6cf9d94ecb8676
║  3a02598ad89a4834c594ebdba7ba26396c2dcde6d88e0b3ea54c2e2c625ae9dad41cd2f45203d963b8cc3a33b21e2b03aeec141d6e049f4ec7cde91dc56ccf87
║  16c147c2ad2575855a5100fc93be8883f1273762b3ec96b78f47d212cb364c5fe078ea33052668e4c6f739c398aebe69f1e9a28922010aa0af199a88bdc3c218
║  40364586dc04a7e9ae24b0fd1d6ed1ee15ab98ba1b09fc3ebb96fe8bf794f9a9a7502139149a0110a74369a2b2e6710b78e942b3348dd72e95de85d9bfecf793
║  617338ee83a5e2865559aabd314df3f9e93c3356cdd5cd9f0ffd86410ffff4ac3df8f73ecfb3664c59c4e8e14dbe3b79caae1bd496ce74d8b601128fd03149fa
║  bee127d50ca7af231ad0354d84f7b5784832f6bb309635b65c5859bfe51d514d129907a47b81da08e5b7e9d10730877d6bcd1ee396aee67be7e2d88acf089667
║  6f400fcc5a6bb181e8e1c692f0616291dc9bcfd2477d443ce53d275f24e5608b14c7efd78d22f168062df2700b5b3e61cdd70a83afc4d9e5a44acd4134c00cdb
║  85a418d048144129c9a2649d0db893ba4662e383f8905997b7d97d93de1ad8e08619110e29aa002a6ebea6e827a2a4ccd7de18d25e9bfc355f6045107afdc0cc
║  71360e7664a8c0b7191b68832d1fdbee80ae8ad57acb26f492982135fa35c577ce60dfb46ac3d4d12d43563746ea2b9385ea9101eb8d3920660c7be8546896f0
║  a6cad3224a466a062ebacc81dbd46a8047f045deda383a01b26c72b7474c37406ed870e5ebcd8df9b3aead197911c63cb5a5132881f3cbcbc61b168b8eaba1a5
║  ab15a13ed5328c5c12135a0b487dbb4f063f75d61fdfcb448688f4d82a78e56e0b02334138cce3b8eb30a18be806a6ec6148af554eeb8e9193c359952311ad3c
║  341b590cd1b42f876864a6598339dde67247693590c327b003ede584b78d032d68b3700b3385ed281e2a57609883cef832871710e62a04ccdf516e28ada516b8
║  a1fa817426472dedfd5d0bc699eb02868140b12c9b8037dd1a4501a64edcc80f85785a1d427ee9a00a4eda18c19112f71942896ecd090a5a5cf13321e123b971
║  1dd345f32ec789073ae0de08e67f489e74af9dc19bd4b9f05b246773aca1d3b46f57ca3f45592fd2c4413eb867b29eb7f33440cd438d8625e3a0cc9cf32763f2
║  6a73535391e7a3307d0851055e06af87fdcb0f464a4dc20414120fd9364113eec358ec1cb827a29cb16c05b9bc4c310c64d9bb4363866c99b7866e701c1966cc
║  a8c45cfa4fffcb276991b5acc504161d5c2faf85240a92e56284c6f098dd703ddc9f0ded2451f1fd7bc7fcb71ff43cacdecabadee9819bd286927138f8b2ad21
║  bc8c900a318cf5a18acbbe22750a1f11d63a54728cd19b67a279fa45e5f5e993693ac4794d6964dd0ce37513b452071311bea4c6c462c8b763769c8f76562f37
║  59e0186edbd2cbe3cde04216781c8948d0bc36e4ebd007cbb0f017d54180ac0b1aad96eb3175400f40b4749edd6f9d0f0619c01935b2810205c918d0ac2f1366
║  f5f7fad3c30470849f0149c1eec5e88bf51b90a4cf477104b0fd0fc354d875e48ddeebcd4987cdf3a2db4ee9adf417c03356bfacba4138cadf12bed0a0fc65c8
║  e0df9c900d52c6ccea66b36e3bfa71294ceb9dcff4073f708aa274119ff5b57573750dfff6ca5125d082a35b6eb2a50f4a7064faa2d5c50e8a1c7ac70c30da15
║  f7f0373a785ca2610d5351581f98df74455ddff6c7fac7d9a812b6f0d429de3ae8162bd2492c91de5130bc9d48f21aa025bfe3e2760f7d49e724ccb8f85a8cb3
║  9abf09192cd34582c48d10329533f74e28b1245443b03cbf11f49e460e036591d15a287996a2d9898c8978c23d612eb987271f659f67aa118eb44a49f4b9957b
║  2eb77db1abaa8902f0daf6ecf410e82f0786a62e89351079f264aacd42c600f14c9a3edb46ece8f676e317bc384f42a2039d02f766316301f39bfe4deda85440
║  ef8cf9895954a19366fa2c5236a4b84d8f4aa08b2f314b1fa65b7fd6baba1f865bd1b49cc1157b070cbd541381e083609afe0513baf091a0f903ae7889146f54
║  16c34b13e0280c44c37764705e62390398221d54405b6ba7db2265b19a282e1a2b1731dea400712c400e54a99f13541fbcd499a585915b4786d6fb1467fa7543
║  d47dd995289a4fa7a439e77c7e7f2b0575f5d0d43ba8e0a6385402940153d83c0e9c4166d8f65af29556711b496c8d699e54331386b7f94be32a788997c99283
║  6337ad1c0bcc4c2f63b539ab13bda056edf05ac0c7eea3981c0cd8c45726f6648fb4a8beb4e74b809f0f6d80a9341da095d2d1a6869f02c486c8762b4520f2f8
║  f5f7c7b1bdf1ba9316bb3610744084935fc19e7410f0a0ee11e28cffa17be483b641d5c6a9a43d796d40b6ece5bf3e041bc0ce8750dd4be0427e64d2625e0577
║  f7a2f616d52f3ae3b74408cf7adcda9233c736325116f9a7ed5a07115bdabf7d475d950cf73b399a4465072b98a7b05fc1ab1a3e24d64d8b44a70a30dfc0adc7
║  72aeb2bc789f3a8677a2699a94e645ed51fca48be24573cc360ebbd99b7c12097322a70d5703c58033daa2b9db8ea9fc2b0c9cecf102d1431c509354048d5671
║  97a48d08e720297be886d39d8c7e8bbfb69586843bf49776a744428e16015d028e9b4b0747cb1109890b40c19d9eb917452b0aca50b12a777c939fc88c960711
║  b6e0f9deffe4bc107deadbe201366dd9aa43679c9d72e8ecea5e792539be30a03d39f01ebf2789270bec13ac8d314e146b0ace23551b4af9b798d722ecd863d1
║  9ccabfa7137e98f856e3907a8cad34afbfa8cba8dc98b4f0195001fedf50c3738e78ae355caf18b79ed362a057b10d50825fd379f7543cebe83f398dabf7fca8
║  9fc4933e3773ebe48c7eb0c9541bafe63df68ddc8e8c16afda08f78620b1afee92b73cca0399a19dfe153007ed33ecd541b748be635dcc763b2d56a7019b7135
║  7acb519e2899b08547719e94cc0644ca84486a96ea4545d781f6ba266fd74a26e1751b12c29f44888582cb29eb233cf8d874f51d484281da5d5da6780e2b51c0
║  fbe275211d41031b472103bda75e6bbb95d26435bc312d9d35d67677355c9b37a8cb3611e6eca0dff127261307c6c3967a1339020a8c9456806ecb66d10ade9d
║  8fad1627c926100056f31c871b0080b6fe47dae8fe385d371f8fdc27bb29778e797c20757f1b75326d4b7cddac8f2a1ac81519f3d7fc0a2c46bb16f926bdd7dc
║  85262c9bea74b36d919c43ac0045c511c095f7721c3bd7e39095ca2d7e76e5aff280871f8f7be1059b973d66833b521dab1b386c541c8d2ee7ce6563bee01662
║  6f31b80fa936ede487882a66aedd3d0e6d9e7325158ede9f79da5486b5475f1993fa9ad0e06ca479ade2e9a6fc87ed71e4eaf7a3010e02b19a8fd862e7323600
║  b9692fa9a4e7e3f0c92b9b509bef41992da5bf3077f4f84b804d8725055ae49a8463ceaa58fc4a1b31ff90bf2854e04069d42a948c88c25562d76d2d920b3798
║  dc568a72aa78ef6aacf589c6105f435ae0d86837eb88127c9d04fe8de5cd01dcdeb13e438acc7555cceb5c16802bed426d688e03e83332dee930ae4e5c2c5351
║  eb0baa22f97fd49f3ff51374476e34b824061ed3887e1ba584b3be4ced327a218e3b286eacf986e696ac5e4199ff88980071a9b192ffb9dd224017f2e6cde72f
║  131e8eb1d1f9fe1c5d880c1e57667cb7c5d4e5182855595f63738092bd02121e264ae5f321b9ea1011677b274a596bebf3000000000000000000000000000000
║  0000000000000000000000070a131d24272b31
╚═══ 1 ═══╝
*)
