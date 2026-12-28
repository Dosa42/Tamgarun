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
