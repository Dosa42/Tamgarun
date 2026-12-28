(*
UAGL ─ MlkemKpke_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_indcpa_keypair and mlkem_indcpa_dec against K-PKE of FIPS 203, for a
   parameter set VL.VM (k, du, dv, eta1, eta2).

   KF             K-PKE with the matrix sampled by MatrixA(XOF).gen and the rest
                  written as one expression
   kf_keygen, kf_encrypt, kf_decrypt
                  KF ~ KPKE of Spec/KPKE.ec
   keypair_kf     UMlkemKem.mlkem_indcpa_keypair ~ KF.keygen
   indcpa_dec_ph  mlkem_indcpa_dec = KF.decrypt, probability 1                  *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32 Array33 Array256 Array384.
from CryptoSpecs require import Keccak1600_Spec.
require import NttTree.
from Spec require import GFq Rq NttRing Compress Serialization Symmetric Sampling SamplingCBD.
(*---*) import Zq Serialization.
require import UAGL_Sem Mlkem_UAGL MlkemGen_UAGL Sponge_UAGL MlkemKem_UAGL.
require import MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof.
require import MlkemMul_UAGL_Proof MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof MlkemCompress_UAGL_Proof.
require import MlkemVecSpec_UAGL_Proof MlkemCbd_UAGL_Proof Sponge_UAGL_Proof MlkemSample_UAGL_Proof.

abstract theory KpkeLink.

clone import VecLink as VL.
import VL.VM VL.VM.PolyVec VL.VM.PolyMat.

(* ------------------------------------------------------------------------- *)
(* K-PKE with the matrix sampled by MatrixA; the rest is an operator          *)

op amat (A : int * int -> poly) : polymat = KMat.init (fun f => A (f %/ kvec, f %% kvec)).

(* kvec polynomials SamplePolyCBD_e(PRF_e(sig, c + i))                        *)
op noisev (e : int) (sig : W8.t Array32.t) (c : int) : polyvec =
  KVec.init (fun i => cbd_poly e (PRF e sig (W8.of_int (c + i)))).

op kg_s (d : W8.t Array32.t) : polyvec = nttv (noisev eta1 (G_coins_ds d).`2 0).
op kg_t (A : polymat) (d : W8.t Array32.t) : polyvec =
  ntt_mmul A (kg_s d) + nttv (noisev eta1 (G_coins_ds d).`2 kvec).
op kg_out (A : polymat) (d : W8.t Array32.t) : pkey * skey =
  ((encode12_vec (toipolyvec (kg_t A d)), (G_coins_ds d).`1), encode12_vec (toipolyvec (kg_s d))).

op en_r (r : W8.t Array32.t) : polyvec = nttv (noisev eta1 r 0).
op en_u (A : polymat) (r : W8.t Array32.t) : polyvec =
  invnttv (ntt_mmul A (en_r r)) + noisev eta2 r kvec.
op en_v (tv : W8.t BytesPKVec.t) (m r : W8.t Array32.t) : poly =
  invntt (ntt_dotp (ofipolyvec (decode12_vec tv)) (en_r r))
    &+ cbd_poly eta2 (PRF eta2 r (W8.of_int (2 * kvec))) &+ decompress_poly 1 (decode1 m).
op en_out (A : polymat) (pk : pkey) (m r : W8.t Array32.t) : ciphertext =
  (encode_vec (compress_polyvec du (en_u A r)), encode_poly (compress_poly dv (en_v pk.`1 m r))).

op de_out (sk : skey) (c : ciphertext) : plaintext =
  encode1 (compress_poly 1 (decompress_poly dv (decode_poly c.`2)
    &+ ((&-) (invntt (ntt_dotp (ofipolyvec (decode12_vec sk))
                               (nttv (decompress_polyvec du (decode_vec c.`1)))))))).

module KF = {
  proc keygen (d : W8.t Array32.t) : pkey * skey = {
    var a;
    a <@ MatrixA(XOF).gen((G_coins_ds d).`1, kvec, false);
    return kg_out (amat a) d;
  }
  proc encrypt (pk : pkey, m : plaintext, r : W8.t Array32.t) : ciphertext = {
    var a;
    a <@ MatrixA(XOF).gen(pk.`2, kvec, true);
    return en_out (amat a) pk m r;
  }
}.

op cells (A : int * int -> poly) (M : polymat) (n : int) =
  forall i j, 0 <= i < kvec => 0 <= j < kvec => i * kvec + j < n => M.[(i, j)] = A (i, j).

lemma cells_set A M i j c :
  0 <= i < kvec => 0 <= j < kvec => cells A M (i * kvec + j) =>
  cells (fun ij => if ij = (i, j) then c else A ij) M.[(i, j) <- c] (i * kvec + j + 1).
proof.
move=> hi hj h i' j' hi' hj' hn; rewrite get_setmE //=.
case: (i' = i /\ j' = j) => // hne; apply h => //.
by have := cell_uniq kvec i j i' j'; smt().
qed.

lemma cells_amat A M : cells A M (kvec * kvec) => M = amat A.
proof.
move=> h; apply eq_polymatP => i j hi hj; rewrite h //; first by have := cell_bnd kvec i j; smt().
rewrite /amat /"_.[_]" KMat.initiE; first by have := cell_bnd kvec i j; smt().
by rewrite /= divzMDl 1:/# divz_small 1:/# modzMDl modz_small 1:/#.
qed.

(* the noise loops of the specification                                       *)
op noi (e : int) (sig : W8.t Array32.t) (c : int) (V : polyvec) (n : int) =
  forall j, 0 <= j < n => V.[j] = cbd_poly e (PRF e sig (W8.of_int (c + j))).

lemma noi_set e sig c V n x :
  0 <= n < kvec => noi e sig c V n => x = cbd_poly e (PRF e sig (W8.of_int (c + n))) =>
  noi e sig c V.[n <- x] (n + 1).
proof. by move=> hn h -> j hj; rewrite KVec.get_setE //; case: (j = n) => [-> // | hj']; apply h => /#. qed.

lemma noi_end e sig c V : noi e sig c V kvec => V = noisev e sig c.
proof. by move=> h; apply KVec.tP => i hi; rewrite h // /noisev KVec.initiE. qed.

lemma mmul_row (M : polymat) (v : polyvec) i :
  0 <= i < kvec => (ntt_mmul M v).[i] = ntt_dotp (KVec.init (fun j => M.[(i, j)])) v.
proof.
move=> hi; rewrite /ntt_mmul KVec.initiE //= /ntt_dotp.
rewrite -/(dotk kvec (fun j => basemul M.[(i, j)] v.[j])).
rewrite -/(dotk kvec (fun j => basemul (KVec.init (fun j => M.[(i, j)])).[j] v.[j])).
by apply eq_dotk => j hj /=; rewrite KVec.initiE.
qed.

lemma noi0 e sig c V : noi e sig c V 0.
proof. by move=> j hj; smt(). qed.

equiv kf_keygen : KF.keygen ~ KPKE.keygen : arg{1} = arg{2} ==> ={res}.
proof.
proc; inline{1} MatrixA(XOF).gen.
wp; while{2} (0 <= i{2} <= kvec /\ _N{2} = kvec + i{2} /\ noi eta1 sig{2} kvec e{2} i{2}) (kvec - i{2}).
+ move=> _ z; wp; exists* sig, _N; elim* => sg n0.
  call (samplePolyCBD_ph eta1 (PRF eta1 sg (W8.of_int n0))); auto => /> &2 h0 h1 hn hi; split;
    first by smt(gt0_eta1).
  by move=> _; rewrite (noi_set _ _ _ _ _ _ _ hn) //; smt().
wp; while{2} (0 <= i{2} <= kvec /\ _N{2} = i{2} /\ noi eta1 sig{2} 0 s{2} i{2}) (kvec - i{2}).
+ move=> _ z; wp; exists* sig, _N; elim* => sg n0.
  call (samplePolyCBD_ph eta1 (PRF eta1 sg (W8.of_int n0))); auto => /> &2 h0 h1 hn hi; split;
    first by smt(gt0_eta1).
  by move=> _; rewrite (noi_set _ _ _ _ _ _ _ hn) //; smt().
wp; while (={i, rho} /\ k{1} = kvec /\ !tr{1} /\ 0 <= i{1} <= kvec /\ cells a0{1} a{2} (i{1} * kvec)).
+ wp; while (={i, j, rho} /\ k{1} = kvec /\ !tr{1} /\ 0 <= i{1} < kvec /\ 0 <= j{1} <= kvec /\
             cells a0{1} a{2} (i{1} * kvec + j{1})).
  + rcondf{1} 1; first by auto.
    wp; call (: ={XOF.state}); first by sim.
    inline *; auto => /> &1 &2 _ h0 h1 h2 _ hc h3 c; split; [by split; smt() | by rewrite addzA;
      apply cells_set].
  by auto => /> &1 &2 *; smt(gt0_k).
auto => /> &2; split; first by smt(gt0_k).
move=> A M i hi _ h0 h1; have ->: i = kvec by smt().
move=> hc; rewrite (cells_amat _ _ hc) noi0 /=.
move=> i1 s1; split; first by smt().
move=> hi1 h10 h11; have -> hs: i1 = kvec by smt().
rewrite noi0 /= => e1 i2; split; first by smt().
move=> hi2 h20 h21; have -> he: i2 = kvec by smt().
by rewrite (noi_end _ _ _ _ hs) (noi_end _ _ _ _ he).
qed.

equiv kf_encrypt : KF.encrypt ~ KPKE.encrypt : arg{1} = arg{2} ==> ={res}.
proof.
proc; inline{1} MatrixA(XOF).gen.
wp; ecall{2} (samplePolyCBD_ph eta2 (PRF eta2 coins{2} (W8.of_int _N{2}))).
wp; while{2} (0 <= i{2} <= kvec /\ _N{2} = kvec + i{2} /\ noi eta2 coins{2} kvec e1{2} i{2}) (kvec - i{2}).
+ move=> _ z; wp; exists* coins, _N; elim* => sg n0.
  call (samplePolyCBD_ph eta2 (PRF eta2 sg (W8.of_int n0))); auto => /> &2 h0 h1 hn hi; split;
    first by smt(gt0_eta2).
  by move=> _; rewrite (noi_set _ _ _ _ _ _ _ hn) //; smt().
wp; while{2} (0 <= i{2} <= kvec /\ _N{2} = i{2} /\ noi eta1 coins{2} 0 rv{2} i{2}) (kvec - i{2}).
+ move=> _ z; wp; exists* coins, _N; elim* => sg n0.
  call (samplePolyCBD_ph eta1 (PRF eta1 sg (W8.of_int n0))); auto => /> &2 h0 h1 hn hi; split;
    first by smt(gt0_eta1).
  by move=> _; rewrite (noi_set _ _ _ _ _ _ _ hn) //; smt().
wp; while (={i} /\ ={rho} /\ k{1} = kvec /\ tr{1} /\ 0 <= i{1} <= kvec /\ cells a0{1} aT{2} (i{1} * kvec)).
+ wp; while (={i, j} /\ ={rho} /\ k{1} = kvec /\ tr{1} /\ 0 <= i{1} < kvec /\ 0 <= j{1} <= kvec /\
             cells a0{1} aT{2} (i{1} * kvec + j{1})).
  + rcondt{1} 1; first by auto.
    wp; call (: ={XOF.state}); first by sim.
    inline *; auto => /> &1 &2 _ h0 h1 h2 _ hc h3 c; split; [by split; smt() | by rewrite addzA;
      apply cells_set].
  by auto => /> &1 &2 *; smt(gt0_k).
auto => /> &2; split; first by smt(gt0_k).
move=> A M i hi _ h0 h1; have ->: i = kvec by smt().
move=> hc; rewrite (cells_amat _ _ hc) noi0 /=.
move=> i1 s1; split; first by smt().
move=> hi1 h10 h11; have -> hs: i1 = kvec by smt().
rewrite noi0 /= => e1 i2; split; first by smt().
move=> hi2 h20 h21; have -> he: i2 = kvec by smt().
split=> [| _]; first by smt(gt0_eta2).
rewrite /en_out /en_u /en_v /en_r -(noi_end _ _ _ _ hs) -(noi_end _ _ _ _ he) /=.
by have ->: 2 * kvec = kvec + kvec by ring.
qed.

phoare kf_decrypt (_s : skey) (_c : ciphertext) :
  [ KPKE.decrypt : arg = (_s, _c) ==> res = de_out _s _c ] = 1%r.
proof. by proc; auto => />; rewrite /de_out; case: _c. qed.

(* ------------------------------------------------------------------------- *)
(* Values in memory: a vector or a polynomial at p with a coefficient bound   *)

op [opaque] vfact (m : global_mem_t) (p : int) (V : polyvec) (B : int) =
  pv m p = V /\ forall j, 0 <= j < kvec => cbnd (vec_at m p j) B.
op [opaque] pfact (m : global_mem_t) (p : int) (P : poly) (B : int) =
  liftw (coefs_at m p) = P /\ cbnd (coefs_at m p) B.

(* the scaling left by basemul_acc                                            *)
op sc169 (p : poly) : poly = scale p (incoeff 169).

lemma vec_ext m m' p j :
  (forall x, p <= x < p + 1024 * kvec => m'.[x] = m.[x]) => 0 <= j < kvec => vec_at m' p j = vec_at m p j.
proof. by move=> h hj; rewrite /vec_at; apply coefs_ext => x hx; apply h; smt(). qed.

lemma vfact_fr m m' p V B :
  (forall x, p <= x < p + 1024 * kvec => m'.[x] = m.[x]) => vfact m p V B => vfact m' p V B.
proof.
rewrite /vfact; move=> h [e hb]; split; last by move=> j hj; rewrite (vec_ext m) //; apply hb.
by rewrite -e; apply KVec.tP => i hi; rewrite !pvE // (vec_ext m).
qed.

lemma pfact_fr m m' p P B :
  (forall x, p <= x < p + 1024 => m'.[x] = m.[x]) => pfact m p P B => pfact m' p P B.
proof. by rewrite /pfact => h [e hb]; rewrite (coefs_ext m) // e. qed.

lemma vfact_of m p V B :
  (forall i, 0 <= i < kvec => pfact m (p + 1024 * i) V.[i] B) => vfact m p V B.
proof.
rewrite /pfact /vfact => h; split; last by move=> j hj; have [_ ] := h j hj.
by apply KVec.tP => i hi; rewrite pvE //; have [-> _] := h i hi.
qed.

lemma kv_int : to_uint (W64.of_int kvec) = kvec.
proof. by rewrite to_uint_small //=; smt(kvec_rng). qed.

(* hoare forms of the statements whose postcondition is weakened below          *)
hoare polyvec_add_sh (_r _a _b _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_add :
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
    frameN _m Glob.mem (to_uint _r) (1024 * kvec) /\ UGhost.safe.
proof. by conseq (polyvec_add_spec _r _a _b _k _m). qed.

hoare polyvec_frombytes_sh (_r _a _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_frombytes :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ to_uint _k = kvec /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 * kvec <= W64.modulus /\ to_uint _a + 384 * kvec <= W64.modulus /\
    disjN (to_uint _r) (1024 * kvec) (to_uint _a) (384 * kvec)
    ==>
    pv Glob.mem (to_uint _r) = ofipolyvec (decode12_vec (bytesv _m (to_uint _a))) /\
    (forall i j, 0 <= i < kvec => 0 <= j < 256 =>
       W32.to_sint (vec_at Glob.mem (to_uint _r) i).[j]
       = (decode12_vec (bytesv _m (to_uint _a))).[256 * i + j]) /\
    (forall i, 0 <= i < kvec => cbnd (vec_at Glob.mem (to_uint _r) i) 4095) /\
    frameN _m Glob.mem (to_uint _r) (1024 * kvec) /\ UGhost.safe.
proof. by conseq (polyvec_frombytes_spec _r _a _k _m). qed.

hoare polyvec_decompress_sh (_r _a _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_decompress :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ to_uint _k = kvec /\ v_du = W64.of_int du /\
    Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 * kvec <= W64.modulus /\ to_uint _a + 32 * du * kvec <= W64.modulus /\
    disjN (to_uint _r) (1024 * kvec) (to_uint _a) (32 * du * kvec)
    ==>
    pv Glob.mem (to_uint _r) = decompress_polyvec du (decode_vec (bytesu _m (to_uint _a))) /\
    (forall i j, 0 <= i < kvec => 0 <= j < 256 =>
       0 <= W32.to_sint (vec_at Glob.mem (to_uint _r) i).[j] < 3329) /\
    frameN _m Glob.mem (to_uint _r) (1024 * kvec) /\ UGhost.safe.
proof. by conseq (polyvec_decompress_spec _r _a _k _m). qed.

hoare poly_decompress_sh (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_decompress :
    v_r = _r /\ v_a = _a /\ v_d = W64.of_int dv /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 * dv <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) (32 * dv)
    ==>
    liftw (coefs_at Glob.mem (to_uint _r))
      = decompress_poly dv (decode_poly (bytesd _m (to_uint _a))) /\
    (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j] < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof. by conseq (poly_decompress_spec _r _a _m). qed.

hoare ntt_w (p B : int) (V : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_ntt :
    to_uint v_v = p /\ v_k = W64.of_int kvec /\ Glob.mem = m /\ UGhost.safe /\
    p + 1024 * kvec <= W64.modulus /\ 0 <= B <= 4095 /\ vfact m p V B
    ==> vfact Glob.mem p (nttv V) 1664 /\ frameN m Glob.mem p (1024 * kvec) /\ UGhost.safe.
proof.
exists* v_v, v_k; elim* => v k; conseq (polyvec_ntt_spec v k m B).
+ by move=> &hr; rewrite /vfact /pfact => />; smt(kv_int).
by move=> &hr; rewrite /vfact /pfact => />.
qed.

lemma invnttv_sc (W : polyvec) : mapv (fun p => scale p (incoeff 65536)) (invnttv (mapv sc169 W)) = invnttv W.
proof.
apply KVec.tP => i hi; rewrite {1}/mapv KVec.mapiE //= !invnttvE // /mapv KVec.mapiE //=.
by rewrite /sc169 invntt_scale scale_cancel.
qed.

hoare invntt_w (p : int) (W : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_invntt :
    to_uint v_v = p /\ v_k = W64.of_int kvec /\ Glob.mem = m /\ UGhost.safe /\
    p + 1024 * kvec <= W64.modulus /\ vfact m p (mapv sc169 W) 1664
    ==> vfact Glob.mem p (invnttv W) 3328 /\ frameN m Glob.mem p (1024 * kvec) /\ UGhost.safe.
proof.
exists* v_v, v_k; elim* => v k; conseq (polyvec_invntt_spec v k m).
+ move=> &hr; rewrite /vfact /pfact => /> -> hs hp hV hb; rewrite kv_int /= => j h0 h1 i hi.
  by have := hb j _ i hi; smt().
by move=> &hr; rewrite /vfact /pfact => /> _ hs hp hV hb mem safe; rewrite hV invnttv_sc.
qed.

hoare reduce_w (p B : int) (V : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_reduce :
    to_uint v_v = p /\ v_k = W64.of_int kvec /\ Glob.mem = m /\ UGhost.safe /\
    p + 1024 * kvec <= W64.modulus /\ B <= 74902 /\ vfact m p V B
    ==> vfact Glob.mem p V 1664 /\ frameN m Glob.mem p (1024 * kvec) /\ UGhost.safe.
proof.
exists* v_v, v_k; elim* => v k; conseq (polyvec_reduce_spec v k m).
+ move=> &hr; rewrite /vfact /pfact => /> -> hs hp hB hb; rewrite kv_int /= => j h0 h1 i hi.
  by have := hb j _ i hi; smt().
by move=> &hr; rewrite /vfact /pfact => />.
qed.

hoare add_w (r b Ba Bb : int) (X Y : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_add :
    to_uint v_r = r /\ to_uint v_a = r /\ to_uint v_b = b /\ v_k = W64.of_int kvec /\
    Glob.mem = m /\ UGhost.safe /\ r + 1024 * kvec <= W64.modulus /\ b + 1024 * kvec <= W64.modulus /\
    disjN r (1024 * kvec) b (1024 * kvec) /\ Ba <= 65536 /\ Bb <= 65536 /\
    vfact m r X Ba /\ vfact m b Y Bb
    ==> vfact Glob.mem r (X + Y) (Ba + Bb) /\ frameN m Glob.mem r (1024 * kvec) /\ UGhost.safe.
proof.
exists* v_r, v_a, v_b, v_k; elim* => r0 a0 b0 k; conseq (polyvec_add_sh r0 a0 b0 k m).
+ move=> &hr; rewrite /vfact /pfact => /> e1 -> hs hr hb hd hBa hBb h1 h2; rewrite kv_int e1 /=.
  split; first by smt().
  split; first by rewrite /sepN.
  split; first by rewrite /sepN hd.
  move=> i j hi0 hi1 hj0 hj1; have := h1 i _ j _ => //; have := h2 i _ j _ => //; smt().
move=> &hr; rewrite /vfact /pfact => /> e1 _ hs hr hb hd hBa hBb h1 h2 mem safe; rewrite e1 /= => -> h3 _ _;
  split => //.
move=> j hj0 hj1 i hi; rewrite h3 //.
by have := h1 j _ i _ => //; have := h2 j _ i _ => //; smt().
qed.

hoare tobytes_w (r a B : int) (V : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_tobytes :
    to_uint v_r = r /\ to_uint v_a = a /\ v_k = W64.of_int kvec /\ Glob.mem = m /\ UGhost.safe /\
    r + 384 * kvec <= W64.modulus /\ a + 1024 * kvec <= W64.modulus /\
    disjN r (384 * kvec) a (1024 * kvec) /\ B <= 3329 /\ vfact m a V B
    ==> bytesv Glob.mem r = encode12_vec (toipolyvec V) /\
        frameN m Glob.mem r (384 * kvec) /\ UGhost.safe.
proof.
exists* v_r, v_a, v_k; elim* => r0 a0 k; conseq (polyvec_tobytes_spec r0 a0 k m).
+ move=> &hr; rewrite /vfact /pfact => /> -> hs hr ha hd hB hb; rewrite kv_int /= => j h0 h1 i hi.
  by have := hb j _ i hi; smt().
by move=> &hr; rewrite /vfact /pfact => />.
qed.

hoare frombytes_w (r a : int) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_frombytes :
    to_uint v_r = r /\ to_uint v_a = a /\ v_k = W64.of_int kvec /\ Glob.mem = m /\ UGhost.safe /\
    r + 1024 * kvec <= W64.modulus /\ a + 384 * kvec <= W64.modulus /\
    disjN r (1024 * kvec) a (384 * kvec)
    ==> vfact Glob.mem r (ofipolyvec (decode12_vec (bytesv m a))) 4095 /\
        frameN m Glob.mem r (1024 * kvec) /\ UGhost.safe.
proof.
exists* v_r, v_a, v_k; elim* => r0 a0 k; conseq (polyvec_frombytes_sh r0 a0 k m).
+ by move=> &hr; rewrite /vfact /pfact => />; smt(kv_int).
by move=> &hr; rewrite /vfact /pfact => />.
qed.

hoare compress_w (r a B : int) (V : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_compress :
    to_uint v_r = r /\ to_uint v_a = a /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    Glob.mem = m /\ UGhost.safe /\
    r + 32 * du * kvec <= W64.modulus /\ a + 1024 * kvec <= W64.modulus /\
    disjN r (32 * du * kvec) a (1024 * kvec) /\ B <= 3328 /\ vfact m a V B
    ==> bytesu Glob.mem r = encode_vec (compress_polyvec du V) /\
        frameN m Glob.mem r (32 * du * kvec) /\ UGhost.safe.
proof.
exists* v_r, v_a, v_k; elim* => r0 a0 k; conseq (polyvec_compress_spec r0 a0 k m).
+ move=> &hr; rewrite /vfact /pfact => /> -> _ hs hr ha hd hB hb; rewrite kv_int /= => j h0 h1 i hi.
  by have := hb j _ i hi; smt().
by move=> &hr; rewrite /vfact /pfact => />.
qed.

hoare decompress_w (r a : int) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_decompress :
    to_uint v_r = r /\ to_uint v_a = a /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    Glob.mem = m /\ UGhost.safe /\
    r + 1024 * kvec <= W64.modulus /\ a + 32 * du * kvec <= W64.modulus /\
    disjN r (1024 * kvec) a (32 * du * kvec)
    ==> vfact Glob.mem r (decompress_polyvec du (decode_vec (bytesu m a))) 3328 /\
        frameN m Glob.mem r (1024 * kvec) /\ UGhost.safe.
proof.
exists* v_r, v_a, v_k; elim* => r0 a0 k; conseq (polyvec_decompress_sh r0 a0 k m).
+ by move=> &hr; rewrite /vfact /pfact => />; smt(kv_int).
move=> &hr; rewrite /vfact /pfact => /> _ _ hs hr ha hd mem safe _ h hf _ j h0 h1 i hi.
by have := h j i _ _; smt().
qed.

(* one polynomial                                                             *)
hoare acc_w (r a b Ba Bb : int) (X Y : polyvec) (m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_basemul_acc :
    to_uint v_r = r /\ to_uint v_a = a /\ to_uint v_b = b /\ v_k = W64.of_int kvec /\
    Glob.mem = m /\ UGhost.safe /\ r + 1024 <= W64.modulus /\
    a + 1024 * kvec <= W64.modulus /\ b + 1024 * kvec <= W64.modulus /\
    disjN r 1024 a (1024 * kvec) /\ disjN r 1024 b (1024 * kvec) /\
    0 <= Ba <= 4095 /\ 0 <= Bb <= 3328 /\ vfact m a X Ba /\ vfact m b Y Bb
    ==> pfact Glob.mem r (sc169 (ntt_dotp X Y)) 1664 /\ frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r, v_a, v_b, v_k; elim* => r0 a0 b0 k; conseq (polyvec_basemul_acc_h r0 a0 b0 k m).
+ move=> &hr; rewrite /vfact /pfact => /> -> hs hr ha hb hd1 hd2 hBa0 hBa hBb0 hBb h1 h2; rewrite kv_int /=;
    split; first by smt(kvec_rng).
  do 4! (split; first by []).
  move=> l hl0 hl1 i j hi hj; have h3 := h1 l _ i hi => //; have h4 := h2 l _ j hj => //.
  by rewrite normrM; have := ler_pmul _ 4095 _ 3328 _ _ (ler_trans _ _ _ h3 hBa) (ler_trans _ _ _ h4 hBb);
    smt(normr_ge0).
move=> &hr; rewrite /vfact /pfact => /> -> hs hr ha hb hd1 hd2 hBa0 hBa hBb0 hBb h1 h2 mem safe;
  rewrite kv_int dotp_hat => h3 h4 h5 _.
by rewrite h3 /sc169.
qed.

hoare tomont_w (r : int) (P : poly) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_tomont :
    to_uint v_r = r /\ Glob.mem = m /\ UGhost.safe /\ r + 1024 <= W64.modulus /\ pfact m r (sc169 P) 1664
    ==> pfact Glob.mem r P 3328 /\ frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r; elim* => r0; conseq (poly_tomont_h (coefs_at m r) r0 m); first by move=> &hr;
  rewrite /vfact /pfact => />.
move=> &hr; rewrite /vfact /pfact => /> hs hr h1 h2 mem safe h h3 _;
  rewrite h tomont_lift h1 scale_cancel /=; apply tomont_bnd; apply h2.
qed.

hoare pinvntt_w (r : int) (P : poly) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_invntt :
    to_uint v_r = r /\ Glob.mem = m /\ UGhost.safe /\ r + 1024 <= W64.modulus /\ pfact m r (sc169 P) 1664
    ==> pfact Glob.mem r (invntt P) 3328 /\ frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r; elim* => r0; conseq (uagl_poly_invntt_spec_h (coefs_at m r) r0 m).
+ by move=> &hr; rewrite /vfact /pfact => /> hs hr h1 h2 i hi; have := h2 i hi; smt().
move=> &hr; rewrite /vfact /pfact => /> hs hr h1 h2 mem safe h hb h3 _;
  by rewrite h h1 /sc169 invntt_scale scale_cancel /= => i hi; have := hb i _; smt().
qed.

hoare padd_w (r b Ba Bb : int) (X Y : poly) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_add :
    to_uint v_r = r /\ to_uint v_a = r /\ to_uint v_b = b /\ Glob.mem = m /\ UGhost.safe /\
    r + 1024 <= W64.modulus /\ b + 1024 <= W64.modulus /\ disjN r 1024 b 1024 /\
    Ba <= 65536 /\ Bb <= 65536 /\ pfact m r X Ba /\ pfact m b Y Bb
    ==> pfact Glob.mem r (X &+ Y) (Ba + Bb) /\ frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r, v_a, v_b; elim* => r0 a0 b0; conseq (uagl_poly_add_h (coefs_at m r) (coefs_at m b) r0 a0 b0 m).
+ move=> &hr; rewrite /vfact /pfact => /> e1 hs hr hb hd hBa hBb h1 h2; rewrite e1 /=; split; first by [].
  split; first by rewrite /sep32.
  split; first by move: hd; rewrite /sep32 /disjN /#.
  by move=> i hi0 hi1; have := h1 i _ => //; have := h2 i _ => //; smt().
move=> &hr; rewrite /vfact /pfact => /> e1 hs hr hb hd hBa hBb h1 h2 mem safe h h3 hf _ i hi.
by rewrite h3 //; have := h1 i hi; have := h2 i hi; smt().
qed.

hoare psub_w (r a b Ba Bb : int) (X Y : poly) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_sub :
    to_uint v_r = r /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = m /\ UGhost.safe /\
    r + 1024 <= W64.modulus /\ a + 1024 <= W64.modulus /\ b + 1024 <= W64.modulus /\
    disjN r 1024 a 1024 /\ disjN r 1024 b 1024 /\
    Ba <= 65536 /\ Bb <= 65536 /\ pfact m a X Ba /\ pfact m b Y Bb
    ==> pfact Glob.mem r (X &+ (&-) Y) (Ba + Bb) /\ frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r, v_a, v_b; elim* => r0 a0 b0; conseq (uagl_poly_sub_h (coefs_at m a) (coefs_at m b) r0 a0 b0 m).
+ move=> &hr; rewrite /vfact /pfact => /> hs hr ha hb hd1 hd2 hBa hBb h1 h2; split; first by move: hd1;
    rewrite /sep32 /disjN /#.
  split; first by move: hd2; rewrite /sep32 /disjN /#.
  by move=> i hi0 hi1; have := h1 i _ => //; have := h2 i _ => //; smt().
move=> &hr; rewrite /vfact /pfact => /> hs hr ha hb hd1 hd2 hBa hBb h1 h2 mem safe h h3 hf _ i hi.
by rewrite h3 //; have := h1 i hi; have := h2 i hi; smt().
qed.

hoare preduce_w (r B : int) (P : poly) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_reduce :
    to_uint v_r = r /\ Glob.mem = m /\ UGhost.safe /\ r + 1024 <= W64.modulus /\ B <= 74902 /\ pfact m r P B
    ==> pfact Glob.mem r P 1664 /\ frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r; elim* => r0; conseq (poly_reduce_h (coefs_at m r) r0 m); first by move=> &hr;
  rewrite /vfact /pfact => />.
move=> &hr; rewrite /vfact /pfact => /> hs hr hB h2 mem safe h h3 _; rewrite h reduce_lift /=;
  apply reduce_bnd => i hi; have := h2 i hi; smt().
qed.

hoare frommsg_w (r a : int) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_frommsg :
    to_uint v_r = r /\ to_uint v_msg = a /\ Glob.mem = m /\ UGhost.safe /\
    r + 1024 <= W64.modulus /\ a + 32 <= W64.modulus /\ disjN r 1024 a 32
    ==> pfact Glob.mem r (decompress_poly 1 (decode1 (bytes32 m a))) 1665 /\
        frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r, v_msg; elim* => r0 a0; conseq (poly_frommsg_h r0 a0 m); first by move=> &hr;
  rewrite /vfact /pfact => />.
move=> &hr; rewrite /vfact /pfact => /> hs hr ha hd mem safe h h3 hf _ i hi.
by have := h3 i _; smt().
qed.

hoare tomsg_w (r a B : int) (P : poly) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_tomsg :
    to_uint v_msg = r /\ to_uint v_a = a /\ Glob.mem = m /\ UGhost.safe /\
    r + 32 <= W64.modulus /\ a + 1024 <= W64.modulus /\ disjN r 32 a 1024 /\ B <= 3328 /\ pfact m a P B
    ==> bytes32 Glob.mem r = encode1 (compress_poly 1 P) /\ frameN m Glob.mem r 32 /\ UGhost.safe.
proof.
exists* v_msg, v_a; elim* => r0 a0; conseq (poly_tomsg_h r0 a0 m); last by move=> &hr;
  rewrite /vfact /pfact => />.
by move=> &hr; rewrite /vfact /pfact => /> hs hr ha hd hB h i hi; have := h i hi; smt().
qed.

hoare pcompress_w (r a B : int) (P : poly) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_compress :
    to_uint v_r = r /\ to_uint v_a = a /\ v_d = W64.of_int dv /\ Glob.mem = m /\ UGhost.safe /\
    r + 32 * dv <= W64.modulus /\ a + 1024 <= W64.modulus /\ disjN r (32 * dv) a 1024 /\
    B <= 3328 /\ pfact m a P B
    ==> bytesd Glob.mem r = encode_poly (compress_poly dv P) /\ frameN m Glob.mem r (32 * dv) /\ UGhost.safe.
proof.
exists* v_r, v_a; elim* => r0 a0; conseq (poly_compress_spec r0 a0 m); last by move=> &hr;
  rewrite /vfact /pfact => />.
by move=> &hr; rewrite /vfact /pfact => /> _ hs hr ha hd hB h i hi; have := h i hi; smt().
qed.

hoare pdecompress_w (r a : int) (m : global_mem_t) :
  UMlkem.f_mlkem_poly_decompress :
    to_uint v_r = r /\ to_uint v_a = a /\ v_d = W64.of_int dv /\ Glob.mem = m /\ UGhost.safe /\
    r + 1024 <= W64.modulus /\ a + 32 * dv <= W64.modulus /\ disjN r 1024 a (32 * dv)
    ==> pfact Glob.mem r (decompress_poly dv (decode_poly (bytesd m a))) 3328 /\
        frameN m Glob.mem r 1024 /\ UGhost.safe.
proof.
exists* v_r, v_a; elim* => r0 a0; conseq (poly_decompress_sh r0 a0 m); first by move=> &hr;
  rewrite /vfact /pfact => />.
move=> &hr; rewrite /vfact /pfact => /> _ hs hr ha hd mem safe h h3 hf _ i hi.
by have := h3 i _; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Addresses                                                                  *)

lemma of_intK (x : W64.t) : x = W64.of_int (to_uint x).
proof. by rewrite W64.to_uintK. qed.

lemma mul_ci (c : int) (x : W64.t) : u_mul (W64.of_int c) x = W64.of_int (c * to_uint x).
proof. by rewrite {1}(of_intK x) /u_mul W64.of_intM'. qed.

lemma mul_cc (c d : int) : u_mul (W64.of_int c) (W64.of_int d) = W64.of_int (c * d).
proof. by rewrite /u_mul W64.of_intM'. qed.

lemma add_cc (c d : int) : u_add (W64.of_int c) (W64.of_int d) = W64.of_int (c + d).
proof. by rewrite /u_add W64.of_intD'. qed.

lemma bytes32_ext m m' p :
  (forall x, p <= x < p + 32 => m'.[x] = m.[x]) => bytes32 m' p = bytes32 m p.
proof.
by move=> h; apply Array32.tP => i hi; rewrite /bytes32 !Array32.initiE //= /bat /loadW8 h /#.
qed.

lemma bytesv_ext m m' p :
  (forall x, p <= x < p + 384 * kvec => m'.[x] = m.[x]) => bytesv m' p = bytesv m p.
proof.
by move=> h; apply BytesPKVec.tP => i hi; rewrite /bytesv !BytesPKVec.initiE //= /bat /loadW8 h /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Loops                                                                      *)

lemma eta_ok : (eta1 = 2 \/ eta1 = 3) /\ eta2 = 2.
proof. by have := param_sets; smt(). qed.

hoare noise_w (r s c e : int) (sp0 : W64.t) (m : global_mem_t) :
  UMlkemGen.f_mlkem_getnoise :
    to_uint v_r = r /\ to_uint v_seed = s /\ v_nonce = W64.of_int c /\ 0 <= c < 256 /\
    v_eta = W64.of_int e /\ (e = 2 \/ e = 3) /\ Glob.mem = m /\ UGhost.safe /\ UStack.v_sp = sp0 /\
    688 <= to_uint sp0 /\ r + 1024 <= W64.modulus /\ s + 32 <= W64.modulus /\
    disjN (to_uint sp0 - 688) 688 r 1024 /\ disjN (to_uint sp0 - 688) 688 s 32
    ==> pfact Glob.mem r (cbd_poly e (PRF e (bytes32 m s) (W8.of_int c))) 3 /\
        fr2 m Glob.mem r 1024 (to_uint sp0 - 688) 688 /\ UStack.v_sp = sp0 /\ UGhost.safe.
proof.
exists* v_r, v_seed, v_nonce; elim* => r0 s0 n0; conseq (getnoise_h r0 s0 n0 sp0 e m); first by move=> &hr />.
move=> &hr; rewrite /pfact => /> -> hc0 hc1 _ he hs hsp hr hsd hd1 hd2 mem safe.
have ->: to_uint (W64.of_int c) = c by rewrite to_uint_small //=; smt().
move=> h1 h2 h3 _; split=> // i hi; have := h2 i hi; smt().
qed.

op [opaque] nois (m0 m : global_mem_t) (p L e : int) (sig : W8.t Array32.t) (c n : int) =
     (forall j, 0 <= j < n => pfact m (p + 1024 * j) (cbd_poly e (PRF e sig (W8.of_int (c + j)))) 3)
  /\ fr2 m0 m p 4096 (L - 688) 688.

lemma nois0 m p L e sig c : nois m m p L e sig c 0.
proof. by rewrite /nois /fr2; split => // j /#. qed.

lemma nois_step m0 m m' p L e sig c n :
  0 <= n < kvec => L <= p => nois m0 m p L e sig c n =>
  pfact m' (p + 1024 * n) (cbd_poly e (PRF e sig (W8.of_int (c + n)))) 3 =>
  fr2 m m' (p + 1024 * n) 1024 (L - 688) 688 => nois m0 m' p L e sig c (n + 1).
proof.
have hk := kvec_rng; rewrite /nois => hn hL [h hf] h' hf'; split; last by move=> x h1 h2;
  rewrite hf' 1,2:/# hf.
move=> j hj; case: (j = n) => [-> // | hne].
by apply (pfact_fr m); [move=> x hx; apply hf' => /# | apply h => /#].
qed.

lemma nois_end m0 m p L e sig c :
  nois m0 m p L e sig c kvec => vfact m p (noisev e sig c) 3 /\ fr2 m0 m p 4096 (L - 688) 688.
proof.
rewrite /nois => -[h hf]; split => //; apply vfact_of => i hi.
by rewrite /noisev KVec.initiE //=; apply h.
qed.

(* the k x k matrix A at p                                                   *)
op [opaque] matf (m : global_mem_t) (p : int) (A : int * int -> poly) =
  forall i j, 0 <= i < kvec => 0 <= j < kvec => pfact m (p + 1024 * (i * kvec + j)) (A (i, j)) 3328.

lemma matf_fr m m' p A :
  (forall x, p <= x < p + 1024 * (kvec * kvec) => m'.[x] = m.[x]) => matf m p A => matf m' p A.
proof.
rewrite /matf => h h1 i j hi hj; apply (pfact_fr m); last by apply h1.
by have := cell_bnd kvec i j hi hj; move=> hc x hx; apply h => /#.
qed.

op mrow (A : int * int -> poly) (i : int) : polyvec = KVec.init (fun j => (amat A).[(i, j)]).

lemma matf_row m p A i : 0 <= i < kvec => matf m p A => vfact m (p + 1024 * (i * kvec)) (mrow A i) 3328.
proof.
rewrite /matf => hi h; apply vfact_of => j hj; rewrite /mrow KVec.initiE //=.
rewrite /amat /"_.[_]" KMat.initiE; first by have := cell_bnd kvec i j hi hj; smt().
rewrite /= divzMDl 1:/# divz_small 1:/# modzMDl modz_small 1:/# /=.
by have := h i j hi hj; have ->: p + 1024 * (i * kvec) + 1024 * j = p + 1024 * (i * kvec + j) by ring.
qed.

lemma mmulE A v i : 0 <= i < kvec => (ntt_mmul (amat A) v).[i] = ntt_dotp (mrow A i) v.
proof. by move=> hi; rewrite mmul_row. qed.

(* polynomials 0 .. n-1 of the vector T at p                                 *)
op [opaque] rowv (m0 m : global_mem_t) (p : int) (T : polyvec) (B n : int) =
     (forall j, 0 <= j < n => pfact m (p + 1024 * j) T.[j] B) /\ frameN m0 m p 4096.

lemma rowv0 m p T B : rowv m m p T B 0.
proof. by rewrite /rowv /frameN; split => // j /#. qed.

lemma rowv_step m0 m m' p T B n :
  0 <= n < kvec => rowv m0 m p T B n => pfact m' (p + 1024 * n) T.[n] B =>
  frameN m m' (p + 1024 * n) 1024 => rowv m0 m' p T B (n + 1).
proof.
have hk := kvec_rng; rewrite /rowv => hn [h hf] h' hf'; split; last by move=> x h1; rewrite hf' 1:/# hf.
move=> j hj; case: (j = n) => [-> // | hne].
by apply (pfact_fr m); [move=> x hx; apply hf' => /# | apply h => /#].
qed.

lemma rowv_end m0 m p T B : rowv m0 m p T B kvec => vfact m p T B /\ frameN m0 m p 4096.
proof. by rewrite /rowv => -[h hf]; split => //; apply vfact_of. qed.

lemma nois_seed m0 m p L e sig c n s :
  nois m0 m p L e sig c n => disjN p 4096 s 32 => disjN (L - 688) 688 s 32 => bytes32 m s = bytes32 m0 s.
proof. by rewrite /nois /disjN => -[_ hf] h1 h2; apply bytes32_ext => x hx; apply hf => /#. qed.

lemma kk16 : 4 <= kvec * kvec <= 16.
proof. by have := kvec_rng; have := param_sets; smt(). qed.

lemma ik16 i : 0 <= i < kvec => 0 <= i * kvec /\ i * kvec + kvec <= 16.
proof.
move=> hi; have hk := kk16; have h0 := cell_bnd kvec i (kvec - 1) hi _; first by smt(kvec_rng).
by have := cell_bnd kvec i 0 hi _; smt(kvec_rng).
qed.

lemma rowv_keep m0 m m' p T B n :
  0 <= n < kvec => rowv m0 m p T B n => frameN m m' (p + 1024 * n) 1024 => rowv m0 m' p T B n.
proof.
have hk := kvec_rng; rewrite /rowv => hn [h hf] hf'; split; last by move=> x h1; rewrite hf' 1:/# hf.
by move=> j hj; apply (pfact_fr m); [move=> x hx; apply hf' => /# | apply h => /#].
qed.

(* loop counters                                                              *)
lemma lt_k (i : W64.t) : to_uint i <= kvec => (u_lt i (W64.of_int kvec) <=> to_uint i < kvec).
proof. by move=> h; have := kvec_rng; move=> hk; rewrite ltc /#. qed.

lemma inc_c (i : W64.t) : to_uint i <= 255 => to_uint (u_add i W64.one) = to_uint i + 1.
proof. by move=> h; rewrite /u_add W64.to_uintD_small //= /#. qed.

(* facts about memory outside the written regions [a, a+n), [b, b+l)          *)
lemma fr2N m m' a n : frameN m m' a n => fr2 m m' a n a n.
proof. by move=> h x h1 _; apply h. qed.

lemma vfact_out m m' p V B a n b l :
  fr2 m m' a n b l => (p + 1024 * kvec <= a \/ a + n <= p) => (p + 1024 * kvec <= b \/ b + l <= p) =>
  vfact m p V B => vfact m' p V B.
proof. by move=> hf h1 h2; apply vfact_fr => x hx; apply hf => /#. qed.

lemma pfact_out m m' p P B a n b l :
  fr2 m m' a n b l => (p + 1024 <= a \/ a + n <= p) => (p + 1024 <= b \/ b + l <= p) =>
  pfact m p P B => pfact m' p P B.
proof. by move=> hf h1 h2; apply pfact_fr => x hx; apply hf => /#. qed.

lemma matf_out m m' p A a n b l :
  fr2 m m' a n b l => (p + 16384 <= a \/ a + n <= p) => (p + 16384 <= b \/ b + l <= p) =>
  matf m p A => matf m' p A.
proof. by have := kk16; move=> hk hf h1 h2; apply matf_fr => x hx; apply hf => /#. qed.

lemma b32_out m m' p a n b l :
  fr2 m m' a n b l => (p + 32 <= a \/ a + n <= p) => (p + 32 <= b \/ b + l <= p) =>
  bytes32 m' p = bytes32 m p.
proof. by move=> hf h1 h2; apply bytes32_ext => x hx; apply hf => /#. qed.

lemma bv_out m m' p a n b l :
  fr2 m m' a n b l => (p + 384 * kvec <= a \/ a + n <= p) => (p + 384 * kvec <= b \/ b + l <= p) =>
  bytesv m' p = bytesv m p.
proof. by move=> hf h1 h2; apply bytesv_ext => x hx; apply hf => /#. qed.

lemma frN_2 m0 m m' P N a n b l :
  frameN m0 m P N => fr2 m m' a n b l => P <= a => a + n <= P + N => P <= b => b + l <= P + N =>
  frameN m0 m' P N.
proof. by move=> h0 hf h1 h2 h3 h4 x hx; rewrite hf 1,2:/# h0. qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_indcpa_keypair: frame [S - 28912, S), callees below it               *)

lemma g_split m p l :
  mbytes m p 64 = l =>
  bytes32 m p = Array32.of_list W8.zero (take 32 l) /\
  bytes32 m (p + 32) = Array32.of_list W8.zero (drop 32 l).
proof.
move=> <-; rewrite (_ : 64 =
  32 + 32) // mbytes_add // take_size_cat ?size_mkseq // drop_size_cat ?size_mkseq //.
by split; apply Array32.tP => i hi; rewrite Array32.get_of_list // nth_mkseq //= /bytes32 Array32.initiE.
qed.

op frw3 (m0 m : global_mem_t) (p n q l r k : int) =
  forall x, !(p <= x < p + n) => !(q <= x < q + l) => !(r <= x < r + k) => m.[x] = m0.[x].

op d33 (d : W8.t Array32.t) : W8.t list =
  to_list (Array33.init (fun i => if i < 32 then d.[i] else W8.of_int kvec)).

lemma d33E m p d0 m0 :
  (forall x, 0 <= x < 32 => m.[p + x] = m0.[d0 + x]) => m.[p + 32] = W8.of_int kvec =>
  mbytes m p 33 = d33 (bytes32 m0 d0).
proof.
move=> h1 h2; rewrite /d33 /to_list; apply eq_in_mkseq => i hi /=; rewrite Array33.initiE //= /bat /loadW8.
case: (i < 32) => hc; last by have ->: i = 32 by smt().
by rewrite /bytes32 Array32.initiE 1:/# /= /bat /loadW8 h1 /#.
qed.

lemma frw3_of m0 m p n q l r k : frameN m0 m r k => frw3 m0 m p n q l r k.
proof. by move=> h x _ _ h3; apply h. qed.

lemma frw3_2 m0 m m' p n q l r k a c b d :
  frw3 m0 m p n q l r k => fr2 m m' a c b d =>
  (forall x, a <= x < a + c \/ b <= x < b + d =>
     p <= x < p + n \/ q <= x < q + l \/ r <= x < r + k) => frw3 m0 m' p n q l r k.
proof. by move=> h0 hf h x h1 h2 h3; rewrite hf 1,2:/# h0. qed.

op [opaque] kgeo (pk sk S : int) =
     29648 <= S < W64.modulus /\ pk + (384 * kvec + 32) <= W64.modulus /\ sk + 384 * kvec <= W64.modulus
  /\ disjN (S - 29648) 29648 pk (384 * kvec + 32) /\ disjN (S - 29648) 29648 sk (384 * kvec)
  /\ disjN pk (384 * kvec + 32) sk (384 * kvec).

lemma kgeoP pk sk S : kgeo pk sk S =>
     29648 <= S < 18446744073709551616 /\ pk + (384 * kvec + 32) <= 18446744073709551616
  /\ sk + 384 * kvec <= 18446744073709551616
  /\ (S <= pk \/ pk + (384 * kvec + 32) <= S - 29648) /\ (S <= sk \/ sk + 384 * kvec <= S - 29648)
  /\ (pk + (384 * kvec + 32) <= sk \/ sk + 384 * kvec <= pk).
proof. by rewrite /kgeo /disjN /= /#. qed.

lemma loc32x (s0 : W64.t) (n o x : int) :
  n <= to_uint s0 => 0 <= o < n => 0 <= x => o + 4 * x < n =>
  to_uint (u_lea32 (u_frame (u_sub s0 (W64.of_int n)) o) (W64.of_int x)) = to_uint s0 - n + o + 4 * x.
proof.
move=> h1 h2 h3 h4; have /= h5 := W64.to_uint_cmp s0.
by have e := frame_o s0 n o h1 h2; rewrite lea32_at ?e //=; smt().
qed.

lemma loc32 (s0 : W64.t) (n o : int) :
  n <= to_uint s0 => 0 <= o < n =>
  to_uint (u_lea32 (u_frame (u_sub s0 (W64.of_int n)) o) W64.zero) = to_uint s0 - n + o.
proof. by move=> h1 h2; have := loc32x s0 n o 0 h1 h2 _ _; smt(). qed.

equiv keypair_kf (_pk _sk _d _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_indcpa_keypair ~ KF.keygen :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_d{1} = _d /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\
    arg{2} = bytes32 _m (to_uint _d) /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    kgeo (to_uint _pk) (to_uint _sk) (to_uint _sp) /\ to_uint _d + 32 <= W64.modulus /\
    disjN (to_uint _sp - 29648) 29648 (to_uint _d) 32
    ==>
    res{2} = ((bytesv Glob.mem{1} (to_uint _pk), bytes32 Glob.mem{1} (to_uint _pk + 384 * kvec)),
              bytesv Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (384 * kvec) (to_uint _sp - 29648)
      29648 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 28912).
seq 31 0 : (
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\
    d{2} = bytes32 _m (to_uint _d) /\ UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\
    kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho{1} = S - 28912 + 120 /\ to_uint v_pnoise{1} = S - 28912 + 152 /\ o_prho{1} = 0 /\
    o_pnoise{1} = 32 /\
    bytes32 Glob.mem{1} (S - 28912 + 120) = (G_coins_ds d{2}).`1 /\
    bytes32 Glob.mem{1} (S - 28912 + 152) = (G_coins_ds d{2}).`2 /\
    frameN _m Glob.mem{1} (S - 29648) 29648).
+ seq 24 0 : (
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\
    d{2} = bytes32 _m (to_uint _d) /\ UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\
    kgeo (to_uint _pk) (to_uint _sk) S /\ mbytes Glob.mem{1} (S - 28912 + 184) 33 = d33 d{2} /\
    frameN _m Glob.mem{1} (S - 28912) 28912).
  + auto => /> &1 hs hg hd hdd; have hG := kgeoP _ _ _ hg.
    have ->: u_addr8 (u_frame (u_sub _sp (W64.of_int 28912)) 184) (W64.of_int 32) = S - 28912 + 184 + 32.
    + by rewrite -(loc8x _sp 28912 184 32) /#.
    rewrite (loc8 _sp 28912 184) 1,2:/#; pose Z := u_zero _ (to_uint (u_frame _ 12512)) _.
    have hZ: frameN _m Z (S - 28912) 28912.
    + rewrite /Z (frame_o _sp 28912 120) 1,2:/# (frame_o _sp 28912 184) 1,2:/# (frame_o _sp 28912 224) 1,2:/#.
      rewrite (frame_o _sp 28912 4320) 1,2:/# (frame_o _sp 28912 8416) 1,2:/# (frame_o _sp 28912 12512)
        1,2:/#.
      by do 6! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
    have hD: forall x, to_uint _d <= x < to_uint _d + 32 => Z.[x] = _m.[x] by move=> x hx; apply hZ; smt().
    split.
    + apply d33E => [x hx |].
      + by rewrite storeW8E get_setE ifF 1:/# memcpy_get // 1:/# ifT 1:/# /= hD /#.
      by rewrite storeW8E get_setE ifT 1:/# /u_trunc8 kv_int.
    apply fr_store8; first by smt().
    by apply fr_memcpy => //; smt().
  wp; exists* Glob.mem{1}; elim* => m1.
  call{1} (sha3_512_ph (u_lea8 (u_frame F 120) W64.zero) (u_lea8 (u_frame F 184) W64.zero) F 33 m1).
  skip => &1 &2 [#] <- -> -> -> -> -> hs -> -> hg hd hf; have hG := kgeoP _ _ _ hg.
  have eF: to_uint F = S - 28912 by rewrite /F subc /#.
  rewrite (loc8 _sp 28912 120) 1,2:/# (loc8 _sp 28912 184) 1,2:/# (loc8x _sp 28912 120 32) 1..4:/# eF /=.
  rewrite hs hg kv_int /disjN /=; split; first by smt().
  move=> _ mem safe sp' [#] h hf2 -> -> /=; rewrite hd in h; have [h1 h2] := g_split _ _ _ h.
  have hk := kk16; rewrite h1 h2; do 3! (split; first by smt()).
  do 2! (split; first by rewrite /G_coins_ds /G_coins /SHA3_512_33_64 /d33).
  by move=> x hx; rewrite hf2 1,2:/# hf /#.
seq 1 1 : (
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\
    d{2} = bytes32 _m (to_uint _d) /\ UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\
    kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho{1} = S - 28912 + 120 /\ to_uint v_pnoise{1} = S - 28912 + 152 /\ o_prho{1} = 0 /\
    o_pnoise{1} = 32 /\
    bytes32 Glob.mem{1} (S - 28912 + 120) = (G_coins_ds d{2}).`1 /\
    bytes32 Glob.mem{1} (S - 28912 + 152) = (G_coins_ds d{2}).`2 /\
    matf Glob.mem{1} (S - 28912 + 12512) a{2} /\
    frameN _m Glob.mem{1} (S - 29648) 29648).
+ exists* Glob.mem{1}, v_prho{1}; elim* => m1 r1.
  call (gen_matrix_spec (u_lea32 (u_frame F 12512) W64.zero) r1 W64.zero F kvec m1).
  skip => &1 &2 [#] <- -> -> -> -> -> -> hs -> -> hg hr hn -> -> h1 h2 hf; have hG := kgeoP _ _ _ hg.
  have eF: to_uint F = S - 28912 by rewrite /F subc /#.
  have hk := kk16; rewrite (loc32 _sp 28912 12512) 1,2:/# hr eF -h1 /=.
  rewrite hs hg /disjN /=; split; first by smt().
  move=> _ A mem safe sp' [#] h hf2 -> -> /=.
  have hfr: forall x, S - 28912 + 120 <= x < S - 28912 + 184 => mem.[x] = m1.[x] by move=> x hx; apply hf2;
    smt().
  rewrite (bytes32_ext m1 mem (S - 28912 + 120)); first by move=> x hx; apply hfr => /#.
  rewrite (bytes32_ext m1 mem (S - 28912 + 152)); first by move=> x hx; apply hfr => /#.
  rewrite hn h2 /=; split; last by move=> x hx; rewrite hf2 1,2:/# hf.
  rewrite /matf => i j hi hj; rewrite /pfact; have [h3 h4] := h i j hi hj.
  by rewrite h3; split => // x hx; have := h4 x hx; smt().
exists* a{2}, Glob.mem{1}; elim* => A m1.
conseq (: _ ==> true) (:
    Glob.mem = m1 /\ v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    matf m1 (S - 28912 + 12512) A
    ==>
    (let sig = bytes32 m1 (S - 28912 + 152) in
     let s = nttv (noisev eta1 sig 0) in
     bytesv Glob.mem (to_uint _pk)
       = encode12_vec (toipolyvec (ntt_mmul (amat A) s + nttv (noisev eta1 sig kvec))) /\
     bytes32 Glob.mem (to_uint _pk + 384 * kvec) = bytes32 m1 (S - 28912 + 120) /\
     bytesv Glob.mem (to_uint _sk) = encode12_vec (toipolyvec s)) /\
    frw3 m1 Glob.mem (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (384 * kvec) (S - 29648) 29648 /\
    UStack.v_sp = _sp /\ UGhost.safe) _.
+ by move=> &1 &2 [#].
+ move=> &1 &2 [#] -> <- _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ hf mem safe sp' /= [#] e1 e2 e3 hf2 -> ->.
  rewrite /kg_out /kg_t /kg_s -h1 -h2 e1 e2 e3 /=.
  by move=> x hx1 hx2 hx3; rewrite hf2 // hf.
+ pose sig := bytes32 m1 (S - 28912 + 152); pose rho := bytes32 m1 (S - 28912 + 120).
  seq 3 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    v_nonce = W64.of_int kvec /\
    vfact Glob.mem (S - 28912 + 224) (noisev eta1 sig 0) 3 /\ matf Glob.mem (S - 28912 + 12512) A /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\ bytes32 Glob.mem (S - 28912 + 152) = sig /\
    frameN m1 Glob.mem (S - 29648) 29648).
  + while (
      v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
      UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
      to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
      v_nonce = v_i /\ to_uint v_i <= kvec /\
      nois m1 Glob.mem (S - 28912 + 224) (S - 28912) eta1 sig 0 (to_uint v_i)).
    + wp; exists* Glob.mem, v_i; elim* => m2 i.
      call (noise_w (S - 28912 + 224 + 1024 * to_uint i) (S - 28912 + 152) (to_uint i) eta1 F m2).
      auto => &hr [#] -> -> -> -> -> -> hs -> -> hg hr hn -> -> -> hi hv hc.
      have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have h0 := W64.to_uint_cmp v_i{hr}.
      have hlt: to_uint v_i{hr} < kvec by move: hc; rewrite lt_k.
      have eF: to_uint F = S - 28912 by rewrite /F subc /#.
      rewrite /= mul_ci (loc32x _sp 28912 224 (256 * to_uint v_i{hr})) 1..4:/# eF hs hr hn hg /=.
      have ->: to_uint (W64.of_int (256 * to_uint v_i{hr})) = 256 * to_uint v_i{hr} by
        rewrite to_uint_small //= /#.
      split; first by smt(eta_ok).
      move=> _ mem safe sp' [#] h hf -> -> /=; rewrite inc_c 1:/#; split; first by smt().
      rewrite (nois_seed _ _ _ _ _ _ _ _ _ hv) in h; 1,2: by rewrite /disjN /#.
      apply (nois_step m1 Glob.mem{hr}) => //; 1,2: smt().
    auto => &hr [#] -> -> -> -> -> hs -> -> hg hr hn -> -> hm /=.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng.
    rewrite hs hg hr hn nois0 /=.
    move=> mem safe sp' i n' hc [#] -> -> -> hi hv /=.
    have e: to_uint i = kvec by move: hc; rewrite lt_k // /#.
    move: hv; rewrite e => hv; have [h1 hf] := nois_end _ _ _ _ _ _ _ hv.
    rewrite -e -of_intK h1 /=.
    rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# (b32_out _ _ _ _ _ _ _ hf) 1,2:/# (b32_out _ _ _ _ _
      _ _ hf) 1,2:/# /=.
    do 2! (split; first by []).
    by apply (frN_2 _ _ _ _ _ _ _ _ _ (fr_refl m1 _ _) hf) => /#.
  pose sv := noisev eta1 sig 0; pose ev := noisev eta1 sig kvec.
  seq 2 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    vfact Glob.mem (S - 28912 + 224) sv 3 /\ vfact Glob.mem (S - 28912 + 4320) ev 3 /\
    matf Glob.mem (S - 28912 + 12512) A /\ bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frameN m1 Glob.mem (S - 29648) 29648).
  + exists* Glob.mem; elim* => m2.
    while (
      v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
      v_nonce = W64.of_int (kvec + to_uint v_i) /\ to_uint v_i <= kvec /\
      bytes32 m2 (S - 28912 + 152) = sig /\
      nois m2 Glob.mem (S - 28912 + 4320) (S - 28912) eta1 sig kvec (to_uint v_i)).
    + wp; exists* Glob.mem, v_i; elim* => m3 i.
      call (noise_w (S - 28912 + 4320 + 1024 * to_uint i) (S - 28912 + 152) (kvec + to_uint i) eta1 F m3).
      auto => &hr [#] -> -> -> -> -> -> hs -> -> hg hr hn -> -> -> hi hsg hv hc.
      have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have h0 := W64.to_uint_cmp v_i{hr}.
      have hlt: to_uint v_i{hr} < kvec by move: hc; rewrite lt_k.
      have eF: to_uint F = S - 28912 by rewrite /F subc /#.
      rewrite /= mul_ci (loc32x _sp 28912 4320 (256 * to_uint v_i{hr})) 1..4:/# eF hs hr hn hg hsg /=.
      have ->: to_uint (W64.of_int (256 * to_uint v_i{hr})) = 256 * to_uint v_i{hr} by
        rewrite to_uint_small //= /#.
      split; first by smt(eta_ok).
      move=> _ mem safe sp' [#] h hf -> -> /=; rewrite inc_c 1:/# add_cc addzA /=; split; first by smt().
      rewrite (nois_seed _ _ _ _ _ _ _ _ _ hv) in h; 1,2: by rewrite /disjN /#.
      rewrite hsg in h; apply (nois_step m2 Glob.mem{hr}) => //; 1,2: smt().
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> -> h1 hm hr1 hs1 hfr /=.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng.
    rewrite hs hg hr hn hs1 nois0 /=.
    move=> mem safe sp' i n' hc [#] -> -> _ hi hv /=.
    have e: to_uint i = kvec by move: hc; rewrite lt_k // /#.
    move: hv; rewrite e => hv; have [h2 hf] := nois_end _ _ _ _ _ _ _ hv.
    rewrite h2 (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    vfact Glob.mem (S - 28912 + 224) (nttv sv) 1664 /\
    vfact Glob.mem (S - 28912 + 4320) ev 3 /\
    matf Glob.mem (S - 28912 + 12512) A /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frameN m1 Glob.mem (S - 29648) 29648).
  + wp; exists* Glob.mem; elim* => m2; call (ntt_w (S - 28912 + 224) 3 sv m2).
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> h1 h2 hm hr1 hfr.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    rewrite /= (loc32 _sp 28912 224) 1,2:/# hs hg hr hn h1 kv_int /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    vfact Glob.mem (S - 28912 + 224) (nttv sv) 1664 /\
    vfact Glob.mem (S - 28912 + 4320) (nttv ev) 1664 /\
    matf Glob.mem (S - 28912 + 12512) A /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frameN m1 Glob.mem (S - 29648) 29648).
  + wp; exists* Glob.mem; elim* => m2; call (ntt_w (S - 28912 + 4320) 3 ev m2).
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> h1 h2 hm hr1 hfr.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    rewrite /= (loc32 _sp 28912 4320) 1,2:/# hs hg hr hn h2 kv_int /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  pose T := ntt_mmul (amat A) (nttv sv).
  seq 2 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    vfact Glob.mem (S - 28912 + 224) (nttv sv) 1664 /\
    vfact Glob.mem (S - 28912 + 4320) (nttv ev) 1664 /\
    vfact Glob.mem (S - 28912 + 8416) T 3328 /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frameN m1 Glob.mem (S - 29648) 29648).
  + exists* Glob.mem; elim* => m2.
    while (
      v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
      to_uint v_i <= kvec /\ vfact Glob.mem (S - 28912 + 224) (nttv sv) 1664 /\
      matf Glob.mem (S - 28912 + 12512) A /\
      rowv m2 Glob.mem (S - 28912 + 8416) T 3328 (to_uint v_i)).
    + seq 10 : (
      v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
      to_uint v_i <= kvec /\ vfact Glob.mem (S - 28912 + 224) (nttv sv) 1664 /\
      matf Glob.mem (S - 28912 + 12512) A /\
      rowv m2 Glob.mem (S - 28912 + 8416) T 3328 (to_uint v_i) /\
        to_uint v_i < kvec /\ o_p = 256 * to_uint v_i /\
        to_uint v_p = S - 28912 + 8416 + 1024 * to_uint v_i /\
        pfact Glob.mem (S - 28912 + 8416 + 1024 * to_uint v_i) (sc169 T.[to_uint v_i]) 1664).
      + wp; exists* Glob.mem, v_i; elim* => m3 i.
        call (acc_w (S - 28912 + 8416 + 1024 * to_uint i) (S - 28912 + 12512 + 1024 * (to_uint i * kvec))
                    (S - 28912 + 224) 3328 1664 (mrow A (to_uint i)) (nttv sv) m3).
        auto => &hr [#] -> -> -> -> -> -> hs -> -> hg hr hn -> -> hi h1 hm hv hc.
        have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have h0 := W64.to_uint_cmp v_i{hr}.
        have hlt: to_uint v_i{hr} < kvec by move: hc; rewrite lt_k.
        have h16 := ik16 (to_uint v_i{hr}) _; first by smt().
        have eF: to_uint F = S - 28912 by rewrite /F subc /#.
        have ek: kvec * (256 * to_uint v_i{hr}) = 256 * (to_uint v_i{hr} * kvec) by ring.
        rewrite /= !mul_ci (loc32x _sp 28912 8416 (256 * to_uint v_i{hr})) 1..4:/#.
        have ->: to_uint (W64.of_int (256 * to_uint v_i{hr})) = 256 * to_uint v_i{hr} by
          rewrite to_uint_small //= /#.
        rewrite ek (loc32x _sp 28912 12512 (256 * (to_uint v_i{hr} * kvec))) 1..4:/# (loc32 _sp 28912 224)
          1,2:/#.
        have ->: to_uint (W64.of_int (256 * (to_uint v_i{hr} * kvec))) =
          256 * (to_uint v_i{hr} * kvec) by rewrite to_uint_small //= /#.
        have hrow := matf_row _ _ _ (to_uint v_i{hr}) _ hm; 1: smt().
        rewrite kv_int hs hr hn hg h1 hrow hi hlt /disjN /=; split; first by smt().
        move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0.
        rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
        rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
        rewrite /T mmulE 1:/# h /=; split; last by smt().
        by apply (rowv_keep m2 Glob.mem{hr}) => //; smt().
      wp; exists* Glob.mem, v_i; elim* => m3 i.
      call (tomont_w (S - 28912 + 8416 + 1024 * to_uint i) T.[to_uint i] m3).
      auto => &hr [#] -> -> -> -> -> -> hs -> -> hg hr hn -> -> hi h1 hm hv hc -> hp hq.
      have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have h0 := W64.to_uint_cmp v_i{hr}.
      rewrite hs hr hn hg hp hq /=; split; first by smt().
      move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite inc_c 1:/#.
      rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
      rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
      split; first by smt().
      by apply (rowv_step m2 Glob.mem{hr}) => //; smt().
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> h1 h2 hm hr1 hfr /=.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    rewrite hs hg hr hn h1 hm rowv0 /=.
    move=> mem safe i hc [#] -> hi h1' _ hv /=.
    have e: to_uint i = kvec by move: hc; rewrite lt_k // /#.
    move: hv; rewrite e => hv; have [h3 hf0] := rowv_end _ _ _ _ _ hv; have hf := fr2N _ _ _ _ hf0.
    rewrite h3 h1' /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  pose U := T + nttv ev.
  seq 4 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    vfact Glob.mem (S - 28912 + 224) (nttv sv) 1664 /\
    vfact Glob.mem (S - 28912 + 8416) U 4992 /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frameN m1 Glob.mem (S - 29648) 29648).
  + wp; exists* Glob.mem; elim* => m2;
      call (add_w (S - 28912 + 8416) (S - 28912 + 4320) 3328 1664 T (nttv ev) m2).
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> h1 h2 h3 hr1 hfr.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    rewrite /= (loc32 _sp 28912 8416) 1,2:/# (loc32 _sp 28912 4320) 1,2:/# hs hg hr hn h2 h3 kv_int /disjN
      /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    vfact Glob.mem (S - 28912 + 224) (nttv sv) 1664 /\
    vfact Glob.mem (S - 28912 + 8416) U 1664 /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frameN m1 Glob.mem (S - 29648) 29648).
  + wp; exists* Glob.mem; elim* => m2; call (reduce_w (S - 28912 + 8416) 4992 U m2).
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> h1 h3 hr1 hfr.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    rewrite /= (loc32 _sp 28912 8416) 1,2:/# hs hg hr hn h3 kv_int /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    bytesv Glob.mem (to_uint _sk) = encode12_vec (toipolyvec (nttv sv)) /\
    vfact Glob.mem (S - 28912 + 8416) U 1664 /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frw3 m1 Glob.mem (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (384 * kvec) (S - 29648) 29648).
  + wp; exists* Glob.mem; elim* => m2; call (tobytes_w (to_uint _sk) (S - 28912 + 224) 1664 (nttv sv) m2).
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> h1 h3 hr1 hfr0.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    rewrite /= (loc32 _sp 28912 224) 1,2:/# hs hg hr hn h1 kv_int /disjN /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    have hfr := frw3_of m1 m2 (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (384 * kvec) _ _ hfr0.
    by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 3 : (
    v_pk = _pk /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_eta1 = W64.of_int eta1 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ kgeo (to_uint _pk) (to_uint _sk) S /\
    to_uint v_prho = S - 28912 + 120 /\ to_uint v_pnoise = S - 28912 + 152 /\ o_prho = 0 /\ o_pnoise = 32 /\
    bytesv Glob.mem (to_uint _sk) = encode12_vec (toipolyvec (nttv sv)) /\
    bytesv Glob.mem (to_uint _pk) = encode12_vec (toipolyvec U) /\
    bytes32 Glob.mem (S - 28912 + 120) = rho /\
    frw3 m1 Glob.mem (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (384 * kvec) (S - 29648) 29648).
  + wp; exists* Glob.mem; elim* => m2; call (tobytes_w (to_uint _pk) (S - 28912 + 8416) 1664 U m2).
    auto => &hr [#] <- -> -> -> -> hs -> -> hg hr hn -> -> hS h3 hr1 hfr.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    rewrite /= (loc32 _sp 28912 8416) 1,2:/# hs hg hr hn h3 kv_int /disjN /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (bv_out _ _ _ _ _ _ _ hf) 1,2:/# hS /=.
    rewrite (b32_out _ _ _ _ _ _ _ hf) 1,2:/# hr1 /=.
    by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  auto => &hr [#] -> _ -> _ hs _ -> hg hr hn -> _ hS hP hr1 hfr.
    have hG := kgeoP _ _ _ hg; have hk := kvec_rng; have eF: to_uint F = S - 28912 by rewrite /F subc /#.
    have ep := lea8_at _pk (384 * kvec) _ _; 1,2: smt().
    have e3: to_uint (W64.of_int (384 * kvec)) = 384 * kvec by rewrite to_uint_small //= /#.
    rewrite /= mul_cc e3 ep (loc32 _sp 28912 224) 1,2:/# (loc32 _sp 28912 4320) 1,2:/# (loc8 _sp 28912 120)
      1,2:/# hr hs kv_int frame_back /=.
    pose M := u_memcpy _ _ _ _; pose M1 := u_memset M _ _ _; pose M2 := u_memset M1 _ _ _;
      pose M3 := u_memset M2 _ _ _.
    have hf: fr2 Glob.mem{hr} M3 (to_uint _pk + 384 * kvec) 32 (S - 29648) 29648.
    + move=> x hx1 hx2; rewrite /M3 memset_get // ifF 1:/# /M2 memset_get // ifF 1:/# /M1 memset_get // ifF
        1:/#.
      by rewrite /M memcpy_get // 1:/# ifF 1:/#.
    rewrite (bv_out _ _ _ _ _ _ _ hf) 1,2:/# (bv_out _ _ _ _ _ _ _ hf) 1,2:/# hP hS /=; split.
    + do 1! (split; first by []); split; last by [].
      rewrite -/rho -hr1; apply Array32.tP => i hi; rewrite /bytes32 !Array32.initiE //= /bat /loadW8.
      rewrite /M3 memset_get // ifF 1:/# /M2 memset_get // ifF 1:/# /M1 memset_get // ifF 1:/#.
      by rewrite /M memcpy_get // 1:/# ifT 1:/#; congr; ring.
    by apply (frw3_2 _ _ _ _ _ _ _ _ _ _ _ _ _ hfr hf) => /#.
wp; call{1} polyvec_tobytes_ll; wp; call{1} polyvec_tobytes_ll; wp; call{1} polyvec_reduce_ll; wp;
  call{1} polyvec_add_ll; wp.
while{1} (true) (to_sint v_k{1} - to_sint v_i{1}).
+ move=> _ z; wp; call poly_tomont_ll; wp; call polyvec_basemul_acc_ll; auto => /> &hr h.
  by rewrite (sadd1 _ _ h) /#.
wp; call{1} polyvec_ntt_ll; wp; call{1} polyvec_ntt_ll; wp.
while{1} (v_eta1{1} = W64.of_int eta1) (to_sint v_k{1} - to_sint v_i{1}).
+ move=> _ z; wp; call (getnoise_ll eta1); auto => /> &hr h; split; first by smt(eta_ok).
  by move=> _; rewrite (sadd1 _ _ h) /#.
wp; while{1} (v_eta1{1} = W64.of_int eta1) (to_sint v_k{1} - to_sint v_i{1}).
+ move=> _ z; wp; call (getnoise_ll eta1); auto => /> &hr h; split; first by smt(eta_ok).
  by move=> _; rewrite (sadd1 _ _ h) /#.
by auto => /> *; rewrite /u_lt /#.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_indcpa_dec: frame [S - 11344, S)                                     *)

lemma cl_rng : 640 <= 32 * du * kvec <= 1408 /\ 128 <= 32 * dv <= 160.
proof. by have := param_sets; smt(). qed.

lemma mul_ccc : u_mul (u_mul (W64.of_int 32) (W64.of_int du)) (W64.of_int kvec) = W64.of_int (32 * du * kvec).
proof. by rewrite !mul_cc. qed.

lemma du_int : to_uint (W64.of_int du) = du.
proof. by rewrite to_uint_small //=; smt(param_sets). qed.

lemma dv_int : to_uint (W64.of_int dv) = dv.
proof. by rewrite to_uint_small //=; smt(param_sets). qed.

op [opaque] dgeo (msg ct sk S : int) =
     11344 <= S < W64.modulus /\ msg + 32 <= W64.modulus
  /\ ct + (32 * du * kvec + 32 * dv) <= W64.modulus /\ sk + 384 * kvec <= W64.modulus
  /\ disjN (S - 11344) 11344 msg 32 /\ disjN (S - 11344) 11344 ct (32 * du * kvec + 32 * dv)
  /\ disjN (S - 11344) 11344 sk (384 * kvec).

lemma dgeoP msg ct sk S : dgeo msg ct sk S =>
     11344 <= S < 18446744073709551616 /\ msg + 32 <= 18446744073709551616
  /\ ct + (32 * du * kvec + 32 * dv) <= 18446744073709551616 /\ sk + 384 * kvec <= 18446744073709551616
  /\ (S <= msg \/ msg + 32 <= S - 11344) /\ (S <= ct \/ ct + (32 * du * kvec + 32 * dv) <= S - 11344)
  /\ (S <= sk \/ sk + 384 * kvec <= S - 11344).
proof. by rewrite /dgeo /disjN /= /#. qed.

lemma bu_out m m' p a n b l :
  fr2 m m' a n b l => (p + 32 * du * kvec <= a \/ a + n <= p) => (p + 32 * du * kvec <= b \/ b + l <= p) =>
  bytesu m' p = bytesu m p.
proof.
move=> hf h1 h2; apply BytesCtVec.tP => i hi; rewrite /bytesu !BytesCtVec.initiE //= /bat /loadW8.
by apply hf => /#.
qed.

lemma bd_out m m' p a n b l :
  fr2 m m' a n b l => (p + 32 * dv <= a \/ a + n <= p) => (p + 32 * dv <= b \/ b + l <= p) =>
  bytesd m' p = bytesd m p.
proof.
move=> hf h1 h2; apply BytesPoly.tP => i hi; rewrite /bytesd !BytesPoly.initiE //= /bat /loadW8.
by apply hf => /#.
qed.

hoare indcpa_dec_h (_msg _ct _sk _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_indcpa_dec :
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) (to_uint _sp)
    ==>
    bytes32 Glob.mem (to_uint _msg)
      = de_out (bytesv _m (to_uint _sk)) (bytesu _m (to_uint _ct), bytesd _m (to_uint _ct + 32 * du * kvec))
        /\
    fr2 _m Glob.mem (to_uint _msg) 32 (to_uint _sp - 11344) 11344 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 11344).
pose cu := bytesu _m (to_uint _ct); pose cd := bytesd _m (to_uint _ct + 32 * du * kvec);
  pose sb := bytesv _m (to_uint _sk).
pose u := decompress_polyvec du (decode_vec cu); pose v := decompress_poly dv (decode_poly cd).
pose st := ofipolyvec (decode12_vec sb).
  seq 9 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    frameN _m Glob.mem (S - 11344) 11344).
  + auto => &hr [#] -> -> -> -> -> -> -> hs -> hg; have hG := dgeoP _ _ _ _ hg.
    rewrite /= hs hg -/F (frame_o _sp 11344 64) 1,2:/# (frame_o _sp 11344 1088) 1,2:/# (frame_o _sp 11344
      2112) 1,2:/#.
    rewrite (frame_o _sp 11344 3136) 1,2:/# (frame_o _sp 11344 7232) 1,2:/# /=.
    by do 5! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
  seq 3 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    vfact Glob.mem (S - 11344 + 3136) u 3328 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2; call (decompress_w (S - 11344 + 3136) (to_uint _ct) m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg  hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    have ecu: bytesu m2 (to_uint _ct) = cu by apply (bu_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    rewrite /= (loc32 _sp 11344 3136) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite /u -ecu h /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 6 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    vfact Glob.mem (S - 11344 + 3136) u 3328 /\
    pfact Glob.mem (S - 11344 + 64) v 3328 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2;
      call (pdecompress_w (S - 11344 + 64) (to_uint _ct + 32 * du * kvec) m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h1 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    have ecd: bytesd m2 (to_uint _ct + 32 * du * kvec) =
      cd by apply (bd_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    have e3: to_uint (W64.of_int (32 * du * kvec)) = 32 * du * kvec by rewrite to_uint_small //= /#.
    have ep := lea8_at _ct (32 * du * kvec) _ _; 1,2: smt().
    rewrite /= mul_ccc ep (loc32 _sp 11344 64) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite /v -ecd h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    vfact Glob.mem (S - 11344 + 3136) u 3328 /\
    pfact Glob.mem (S - 11344 + 64) v 3328 /\
    vfact Glob.mem (S - 11344 + 7232) st 4095 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2; call (frombytes_w (S - 11344 + 7232) (to_uint _sk) m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h1 h2 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    have esb: bytesv m2 (to_uint _sk) = sb by apply (bv_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    rewrite /= (loc32 _sp 11344 7232) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite /st -esb h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    vfact Glob.mem (S - 11344 + 3136) (nttv u) 1664 /\
    pfact Glob.mem (S - 11344 + 64) v 3328 /\
    vfact Glob.mem (S - 11344 + 7232) st 4095 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2; call (ntt_w (S - 11344 + 3136) 3328 u m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h1 h2 h3 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= (loc32 _sp 11344 3136) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h1 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  pose w := ntt_dotp st (nttv u).
  seq 4 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    pfact Glob.mem (S - 11344 + 64) v 3328 /\
    pfact Glob.mem (S - 11344 + 1088) (sc169 w) 1664 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2;
      call (acc_w (S - 11344 + 1088) (S - 11344 + 7232) (S - 11344 + 3136) 4095 1664 st (nttv u) m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h1 h2 h3 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= (loc32 _sp 11344 1088) 1,2:/# (loc32 _sp 11344 7232) 1,2:/# (loc32 _sp 11344 3136) 1,2:/# hs
      hg ?kv_int ?du_int ?dv_int /disjN h1 h3 /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    pfact Glob.mem (S - 11344 + 64) v 3328 /\
    pfact Glob.mem (S - 11344 + 1088) (invntt w) 3328 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2; call (pinvntt_w (S - 11344 + 1088) w m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h2 h3 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= (loc32 _sp 11344 1088) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h3 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  pose y := v &+ (&-) (invntt w).
  seq 4 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    pfact Glob.mem (S - 11344 + 2112) y 6656 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2;
      call (psub_w (S - 11344 + 2112) (S - 11344 + 64) (S - 11344 + 1088) 3328 3328 v (invntt w) m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h2 h3 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= (loc32 _sp 11344 2112) 1,2:/# (loc32 _sp 11344 64) 1,2:/# (loc32 _sp 11344 1088) 1,2:/# hs hg
      ?kv_int ?du_int ?dv_int /disjN h2 h3 /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    pfact Glob.mem (S - 11344 + 2112) y 1664 /\
    frameN _m Glob.mem (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2; call (preduce_w (S - 11344 + 2112) 6656 y m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h2 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= (loc32 _sp 11344 2112) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h2 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\ dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) S /\
    bytes32 Glob.mem (to_uint _msg) = encode1 (compress_poly 1 y) /\
    fr2 _m Glob.mem (to_uint _msg) 32 (S - 11344) 11344).
  + wp; exists* Glob.mem; elim* => m2; call (tomsg_w (to_uint _msg) (S - 11344 + 2112) 1664 y m2).
    auto => &hr [#] <- -> -> -> -> -> -> hs -> -> hg h2 hfr.
    have hG := dgeoP _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng.
    rewrite /= (loc32 _sp 11344 2112) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h2 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    by move=> x hx1 hx2; rewrite hf0 // hfr.
  auto => &hr [#] _ _ _ _ _ _ hs _ -> hg h hfr; have hG := dgeoP _ _ _ _ hg.
  rewrite hs /= (loc32 _sp 11344 7232) 1,2:/# (loc32 _sp 11344 2112) 1,2:/# (loc32 _sp 11344 1088) 1,2:/#
    frame_back /=.
  pose M1 := u_memset Glob.mem{hr} _ _ _; pose M2 := u_memset M1 _ _ _; pose M3 := u_memset M2 _ _ _.
  have hf: frameN Glob.mem{hr} M3 (S - 11344) 11344.
  + by move=> x hx; rewrite /M3 memset_get // ifF 1:/# /M2 memset_get // ifF 1:/# /M1 memset_get // ifF 1:/#.
  rewrite (b32_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# h; split.
  + by rewrite /y /w /v /u /st /de_out.
  by move=> x hx1 hx2; rewrite hf // hfr.
qed.

phoare indcpa_dec_ll :
  [ UMlkemKem.f_mlkem_indcpa_dec : v_du = W64.of_int du /\ v_dv = W64.of_int dv ==> true ] = 1%r.
proof.
proc; wp; call poly_tomsg_ll; wp; call poly_reduce_ll; wp; call poly_sub_ll; wp; call uagl_poly_invntt_ll.
wp; call polyvec_basemul_acc_ll; wp; call polyvec_ntt_ll; wp; call polyvec_frombytes_ll.
wp; call (poly_decompress_ll dv); wp; call (polyvec_decompress_ll du).
by auto => />; smt(param_sets).
qed.

phoare indcpa_dec_ph (_msg _ct _sk _sp : W64.t) (_m : global_mem_t) :
  [ UMlkemKem.f_mlkem_indcpa_dec :
    v_msg = _msg /\ v_ct = _ct /\ v_sk = _sk /\ v_k = W64.of_int kvec /\ v_du = W64.of_int du /\
    v_dv = W64.of_int dv /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) (to_uint _sp)
    ==>
    bytes32 Glob.mem (to_uint _msg)
      = de_out (bytesv _m (to_uint _sk)) (bytesu _m (to_uint _ct), bytesd _m (to_uint _ct + 32 * du * kvec))
        /\
    fr2 _m Glob.mem (to_uint _msg) 32 (to_uint _sp - 11344) 11344 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq indcpa_dec_ll (indcpa_dec_h _msg _ct _sk _sp _m). qed.

end KpkeLink.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemKpke_UAGL_Proof.ec ◇
║  kapsam ─ 78833 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a123471bc2da557fd848a28264b702251d21ddfab980924800034b2c17f19dd0893bcec496d7c6ce38d5ac6d3681b130742326ea89b7cabe074e3fb73d925806
║
║  0e00989e2333a2308ac1af2095cdb588ae30a721573b0db9bcb769ccbec6607faaa809e09bd5a796c470bbc9572ae5d774832f69acaeec81cf3d1dc21388f11e
║  4b1a6ad56d8a5c23dacdf7eaf44e4e2703f5b6564f7c92cd0f17452a3d2e47ee89cf6e65ad9af29ce45ce8cd7f77e42b20d6d036f8683b0e8900aae5d5147ce8
║  95ba85f124d16d6640141bfee93f2d3d9ca7d233a0bf640a96fcf5cbb30d7130787bcaec3b2f192e8f8d82b03181230230d48831c2b4b82d76bd4b1e3b35d93b
║  81bf7afb0570485a2d7a8d1bc2bc6c94c6fb2a2b9dff780e258f340ca4bb8e2e6fd34f700d491faf5f1dc398a9314857e0b1618a3c448053b91b383a222d22f9
║  ee58319ae3a83530f6cd872095494692737b413313f06759784ef5e0b91ad3a4e6ebffce95d0511cf91e824f0230a5c8853945e33afeceed0c842522101e6344
║  72f73c43e419c93a5fb8c3567da2a5909d8d3148d29a3fdc1ed870ac9b2ff4d87824fbaa680562ab08fb1b40e570ff57a4c0c16dc98dfc69cddad002a3789a9f
║  8baa762195f39785f030036af754781772be762c46d23e22b3ade0284525d81405ee78c5f496cc8310e5b8e5869724787e2709294c14cadbace005fb47b7b8ea
║  8ae7c9d30866efdf357dedf0886f4a7464e874d242f5df9c498e20669e3d248f2e024864c64e5949769136fcbe72bdf0a7b15ada8b5f910c4568e7119ebb1ba5
║  0ca0e0185966effe274eccad7ecbe813492ae84f9f1c5ed6d0e0da0708bd063000b139021e030c32f338c013f00bffdb35bed9e11b541605b8de0369a12799b6
║  2c5e61572d7170ee19198f8525b24aa48feef2ae8fb6fb1a6c0339493ac1ab4793d080a83fda6426575f1efb446b977f38fa2f4504af9b8d8d93b4109a0bf73a
║  8c029992110fb0f1be3c160a6f1f59770c1895ea69355939334da3d09e88849dbdf05deb6d6ecfc652ef307a83d2fd48e963b9c1613c8812ca88bedf67ed5216
║  5937de78a8f2a47d942d0e629d6f997cf23ee61c68d703e1cb64d648875ed2908eb277fd8e8058e951cad5054eb52e8688245dc9e79f6872d72621458374a10a
║  1bc996f9d1152853ff9444f9f0be244fb7d76a2d38094cf0709c7fb43f90d27daa2d034bdbcf0d18d0671ea20050eb16513500af4f64f0465f8f091696a90d1c
║  34659a691d07df3aa48c46ee2a6750cbbbe69c92a85322911d876eff4762279f33e930cd3d1caa1b0d76a0922f7c90e02a338f523840f43916f068ca5cdfcaaa
║  2bcfd9084c4de8e59b239797a6ac67c02a05d42ba26d7b12577b0ae6c10eff8332b7b6e993ee6cc44d3e8e32b03708beeb36cd06d563bd8c4cd44626670a498e
║  1a5c97d8e94061bd9822d7894e494b5315676ddaa33879a8953cd562347ab35c9fe667b6ab3820e6a0e9772651f034185886afef4357814b1535d125478b2c79
║  1479eff6a0721159a1274ed06e3bb643209329eaadf0388c2c02c3ab6ac2871cc53792e737a96d7a4fe925bd355cb1d03eebd86bf5df8391eb6e55c2ca0c2058
║  f07640bc14c79546a678d6e2f41350e66f8f714089632223d8cdf6dc60fc789dcce12785ed22722874f29468a72168ea31e63a665f08aac61ad4025bf2f10687
║  d68c40b0c471dbf94345a5c99dc0538ef1ba4907fa00707482d79df2ebefcf67b2230813124954db792f6c267284ca04404a7aa57e689062aca4b2ee0a1256d7
║  37ae5601c18ea2acf8441549a566c7bff0773e645f5a9b1a59fb9301acbf65d2fc29bf6d60739522aefbbf1f38f63e06abbb272e8e0766f213108514b86260aa
║  12e51969e60f3bcd7f2ed447654e8b27b6ccbfad8f020c7c8bf3de23384970a9c94d96387aa94fd090d36ab04ad3ff4948807c60304b332962a781e3c69d4ef1
║  018347efeab9b06269ae6727d5e0f0d0d9f174cf9ab398219a92342035bcecea8ab96806fa7101cd7fa54cc8744d627b417489b4b6b88991100f58be2ffeae35
║  88685826a9488ffebcfe801f509e12638c86611cecfbb522fd3cd093199a72f732655829f733f5cceefa309b0b88e4024f3078a45b698015646eada06628668f
║  acabf52ddfbc378fe6cf52e889dfcaf7586bf7a03591d277940aa03c50e56c28ba67651e29a3f6c1020b0a348263644582ff32f21310e6f6d2f9989fdca5548b
║  ceb362e0b249b0f70b32c76f55a192edb3ef37d247de98b113b56b77144bf779dbc3ae6f90fc04833016e2a150ee270dadf61470e96f8d88c5daf346687114d5
║  72ce789a1e8facef2b01f09032ba5a7260277f879d0c944cb72c8b3ac3a48a22a0be34ffedc1fc15c22274d085665972a692ccf51dac54eed1626a9946299749
║  dd95e278f113921fd58ac3fe22020cc64281f5884a713884cc5f27bfeb6631a2d17fef99948510a9df29bea82945d93e6ebef262285d9b9442520b051f53e302
║  b02b8d0b486a265180d6907075b6570100a0e2dd750d7d6844738bc5d2020208605bb19948ba7c881a1c421cb3c21e500a77e520b5cee1e489090b28d6696719
║  36ea4a3f2f602ee5e576a5c247ecf4ff253f17787d91dd89ed903495300059c082ebbd417b0eda6c1da36301ee45b29e080c2a05b7e8a16e5ab10c85c9fd3c13
║  11a173d62892ac8d2a80f5e614852435a24bf95427d932329b671fd447f3a54e3b5caea2f081d014f10dfa43806d2cbdbecfec971c1c56c4060679fd8766cb5a
║  3042b99432c91ca30aba5020e5b3fa6266066dbdd7c77c0b8dd3bc4a63d758338b57c4c162897b091a32070a41e33d0a6efcce0ccb9533b956e2cc1ec75f5cc8
║  1baf39458982b89dec892202dfcb8f2e6e9f54d2be91341fac85d3bec27502d4c663672de277e794ad5cfdaf694bdc78937e200708bf7795c90f7e82be2cc127
║  a1d2f848324f1d61f42d05dcd22e86803513f452bff6c03e4980acfed8a65b40b683be1be6831518aa140a39d417b03a485bde1dfdfdf7d470df4a5ea7fdc73d
║  4714bd0ce10b4065c41158ca75b1a7115ba2c25b8fc3e90cf3a794c66a5c5fff89b6d0717272efd2c97a73b79f68ff5b7e89bf5c9c66757d5ca093ba2422540f
║  2b3c57d9e8b54fcd882b5faa441eff704733e3386727862794fd77fc1f8a0303bac4a26217d55be5e2223241f0dab65842ff3f19b5a7dcfb7c1350b6f1a9b489
║  c0c255ec215eafacf352b500aa3e276d38b91d8a0f2365b8bcbe551633e3f6836dea72c17f3d371156c79d3c6c936a85d130434b0f8350a0d24f4233bd175de0
║  31c618049fff826e71f174ffa32d646c7f1253fba517d31f5a22214b220908b393eff7a55f3d9eb1aec473693040b5f42a59294f1b128cca270705737fb5e559
║  2d6a87cff4eb1c17257692eed0f7e72d0706d69640d75f538e12e230d6f7409060284ec9ae5d7059e59cc2f301f5c426f0b3bc56a1aa0931a8d32a0e4ef735c7
║  c8677c1dae56967966c44d6d23b9970b30313042fcf4a4bb628a5f83ed0a364ac72f433aac19fc295e3c30f58e613bc1d07a8b5cc081bbaca50cbe16a70229bd
║  fb6988582d05e39eabbb4dc6ab841909c75b52cb1b9cea5d442e939adfa21242164ecd88b12f2c93ca966c9dbaa038833de6c6842461402c25933fd63842628b
║  0aa775c15403b390621af83c488f7dd439a97cbca0b42a7aa04469a977655152c37c5b9d4a24934d7ae306aed42abdfdc3842ee50b49af513f5b618c4d85be40
║  afed0bd02ea8435d6fb4f7100b5f1d254789c0ca3843039e125bc8bf1d45b52a97ecbc62a141d71eac1df47a5285f3edb8f54b77f3fbaa2c63783f700effd99e
║  844084d7a1b619ee8f4cf0492543551829445f009f120ddae90b1795683e82a789599a602f01400c7d741275b2486265e3beb5b95c60f0bd8bb66483ec720ca2
║  99c03a272fca60cc902663dfb3467fff49ae1fa8f976d4e82b81745555abdecb803fa50ebf93b1eb8e5b28bbb51680c6644b06985fedf10a639a723a9c9fa7e8
║  e0a9b1c856ae810e5556a2a2c8e2b08903e33d8b5b72200da5df71a0f2095d8e65897efeeaadb836cf401fb7b11bb434373344cbcb62d7236c24d3c54fa96a3b
║  b731c6f90c6fa400e016d30b92bf14a24961a765eb75b0fe100e6b37648b61ec93cc50fc721b1454bd1e6cfbd0a067ff1ca527f809e7153aa866baa0eefa91ec
║  fba8bf799efc3c3d2eee135475eb80f0523119b8f2a0aa5043b8cd51b0e7162b2a3f3b5ffa57efda3c2111a3758503e6ee6ab2bad01f98c717f69dfb605019b3
║  5b75fdc27bf0789c64073b981ef767dde4ca75a52fe98fcfd53912932db5dd5169f1996d0aa9e8f741c1c3a68ef731fea03e969f77d1be7b261550df3a6e699a
║  f020e1631b414c51a481280297608520023b35ffa0a02ece2bf3f31b3553a4ce6981692310f2f2829dbdadc2da086b37ff77d85ead6e305b1c75668f944fd569
║  78581bd5e88597e07356916212916b44ba9e521fb6d7ef50941cfc9cc0a01e4ca04a1c4af8283711cdd92abf2da8bb62ca3b4358a75d6ded394c5986b0ff9051
║  573046a2818b42975f8448c72c85ffdaebe71c411399c6911239cf67ebdda4f2b95c5ab34b9596be805b1ed34becdb816b62b477a3ce6420b7b512cb2fcad2b6
║  3991ba2ecf645c83606e560dd187bf6f57cf2757cf5ae4fca5fa0cd86f2c1f320caa69bdd2d1cbb91e8c62fee4b4002f6f8d6883eb45ff02dc14cd0a8f5af253
║  7a4306ddc8fa7602487684507ac7c061f9e7ad1f0383d7fc68b012f2d8e761cb6dcd7cc5ba38f2faa88f8eb7415f62ae699fde9f26da77dd61d116da6a0ac4b7
║  82c36d88f230d32c99c49fbc5a9cda90e2a5c85ac787e25351a7a484e3f81d0b0e5d155ffdd6d3637869de7ec3789c2707fb46abe1dab312241431aa69a89ffc
║  754012acf8a84fd050b67f77ef51b317bf93e2faed9f42a214a75ca9481341c604984d43190a3ef97d3f6f4de90d9dad9ed18b9b394fa5c6db12fce9d78671d6
║  d529868a815cdca6adc7ea4f76ad25b64fbaace7c83a8235edacceeeea88331d9114f409530222ecfb76932e079abd021c5c9a5462ae3d6dfbf8f1b7a710a319
║  954affec2402ab3dc3468681e6106c635386522281caf7b267ddf05822c4a8bab80d13a5a0274a519004f6d9fd0511590b3d7cd12e48f091d794736ad0910810
║  04088dde1bf394731215748c857e0590f3fbfe2e8f7525d3d8ba5f10633ffb136a899f526b2ce0895374bfda5b9016d6258857e849dd7db246dd710b531b15b8
║  d79b3f8b2568b6ceffe47e44041a2fc22dd21493fd6dffcb523f9b8bdc5617d05ffce507d0c7ee6215d576c2c318a874b99dc6fb44ba4b18063ea4177d74434f
║  03d47459aa28f7606e3ec6588e536afcb4ea7485101deb3a080e0e65223f53d3c91a9f697f5b3ef4d3539df188acab12c5d9c7b22dee286147d625745d938213
║  44390e60831d04e5e5b7147d3ca551232ada830379b1cd911e6d5d866b85bce0c985b5e8905dfc8e26c4099d47e8b4ccdf5efec525a03454350573d0e7fc9334
║  bb14717b3819a31c463b97921684c8770ac64b6cef237b8125170e13abf78366897cdeb3872183e7b2beb320d17fed5a807f7e9dcdfe46892168fc061862bf16
║  8df9e2057ab62894279e92a82e25d3f4f2da1267ba943d8e76527c99ca876269dbf193736d185e0f7019dda8c67f6dac38f7d5ef3b93c4ed1764ba1e211d7844
║  5930e0fd47f0ded07094ca2be424c8985c48806062e9c4f6eefff5be5cc7ce1a7212b65a42b61267027142d435dbb9e557a9d062543dbf5538ad82bda35a1757
║  50f9f30735d1bb69733165ec515f5e6ee706320770b09d755a386fab8c62ce99a009bc8bef21fca3925577759bae56be2e98384badce32891fc36b12da6e2bb2
║  200f3a9effb9323b997613c526b0ec456e9799ab50a0c2cd695c595ddfafc17016ac1c0d66b3b04905cf5f5af346eebb320493738315a1d749b0715619c432e2
║  966d364a76d8c30ef63b8cbd762fd4876e4ca00536a5f9ea21b9a68367a514c2a3c967df2d0b83b5382128da5503c5722bccb67944280b5228ca82d570d0753c
║  2b12d185ed9b53af872d97704731c8a3b5d2dd7a71afca5a5603bc2fba5539182869f978dcd0ba74d17c2b8e9bbf7ab539f5d4602b925f5d7ab05889a3221f94
║  66791633029c28c768b2ea22237c6e3a610aee6f7daed54d04c848a69242f8206cb73ed4dd4985d047b6b94343164d20ccf24d0174492c79a2c9cf6481465875
║  388b4c23ddff132923841c801ddb7b913ccd215f077f641657898e6ac8f39713139f762ec9bbc9acca539099e59f30e4b4f06d58dd6134b7470c8b6d93eb9a8c
║  bc6d9a52c13bbd7acdd19f08d0a9521746734b4f9b497b30a6319c1c3e4348fc0263116eb6cc14c1d9d871773e74a402415ca848c3600f3eed5a737d186cfc49
║  152b6b9fafcc181d3e747681345c6791a0d90a2b2d41736768869da0c0e51d1f3f98b3eaeff0104451587da3d52224262bbec700000000000000000000000000
║  0000000000000000000000060c12171e262d33
╚═══ 1 ═══╝
*)
