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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4b38e13ce777db1409e665396a5f87835945221860fc8880d728c8e84c61aea16f0cf1b3afbda61b5a084b5de711456828039e6f29693a2d7e76db9047ffa701
║
║  b2b1101bec64d585788651290204d2cf243bcb450fe78f9805fe05cadea0620e340a8b4bd3026c9113b6600bfad6d53a18b24cf264c481af11d63784b512e0cf
║  63eefdafcfe39a455fc7cf9a75c88c0bbcfb84a757d296af919f8b9887c23a76f0d7746e799f0bebf9eb73535f3e101d7617f948aaf9f7a412a9d62f03158b5a
║  abd1943de1cebd14569cb2e762afcbbec843f7ab17dc07253af95ffef9fbc813110b141e648d60aee1fe086e27594ed3008960a063b7602e359d956c0e9791e9
║  80d83cd2093711565f868d3ba020fdb9f841733491e5ef4aeb771d5c3505444d9481f68e836bcc9115e4e704d6ebff41725ae6f87b712d765e9497f82d5efc84
║  1398da1c5f16d6d979eb00ffeb6e6f48798fe5b6212c505630338d28fd96821a8a9a3f1c8f897b60c5371b742e2bb569c01c24ad3e6cfd493b66d9ca2d62eeba
║  8c39b722c627bba4e3cd68c122ecfc1a172cbca108e332ce9f15e391421ae5afc290899217217c83886cb429be34e833c8f2fa2abf9aed352e97b550bfc24248
║  99c74c306fcd5d654b840ca5f4734c862481120e66629c007e836cddb56e12c7fe5ca5a250d4c349746492c7862afcde05f5ee5bc426e8126dfcfcc1b3d9ae6b
║  6a715a1b5e28d1d63389057a74e5084bba31eaf03bcbc46bb8e35711231446c55f4b2848eb658dad5ae226cd5302afbfe25831b8e078e24338d926c61782f47c
║  bafa518e582ec0ecc99db95b2c30a5602c07c4c15696740ff200fe4d18ff8c09998c0a11edc04c9590c41f78dfeaf1206f7394e34ce9548f843af784d7bc734f
║  c44672ff217591bec146a619cf65aa0d0c29fb835b85f8688f6c6a9140203ad471c53cefb42030d62b51062cd585a368c317f075448babb4c35e8bbb2f21c29f
║  644ccb4c6f3fcaac9b62e6cf680822a14f3027e9af43e371c18552de0956e26bca3e5d75705c90e8be3c0cd67f9a8221e48d371bdb8c1faf93933d318bcae30d
║  ac63b4054d9aa78ea7463a237fa4db8bbc477764784194320dc5571391e98e184087e9e71d7ae319fb2e34ae58761a215ea0d76beb0ad012411258ca2d523758
║  18c7c765fc15bc20b18ae5494831753b23d0070eeb63244f369051d37d2c06d778f63523ecf19aa8625cc5b851719bf1be6f2d0ab729ac7876d210462ba2b1c1
║  3dcfdac3e1280e43bea4ca41aa438e3db05abd4969ac53e6d7978159d3471ee9334f42fccf5c1d0b5ba58602d642d73bf4fd9d6e996b3b4d7521a7dbc346c957
║  ff27a0e10c8e787e1bd57d4785012ca2eeb53175085b1a82442d19ffcb7d5ea304f4f5a5507b13a9a62023a3822b75accd74bb2e1aeee9884a03227cc22cc131
║  41718e7adbdc2c45ff94d8a6d76ed2831da1163567a49c98c62eecd5821c9ec057e6e5e1f6e4dd500d67878c124e5c93d69bcf28f32fe8ab7bb459b37aa5c5c1
║  d35ff7b850ab4f128c0d8f8fb0a0c9417f1378c50172bb806a994cdbc251799af7d2f554876e8c2ec927e023496b63ec0489401dc315daf450b455abb8a801ff
║  376dc682aff9b4b5155f656a41569a227232c6668e34dfe9596919c76ced20f5779f6ca1a6fb4c6c350249528c0ba68080d06ba0ff003338cf9935bafe624746
║  70bb10b38d99f8f8fc3c04e04439fcfc6b7900a2bffe62bfb9d4d6df4bd6389b63680770027eb6e8e1ec7a957095a8cb313dffc15f8214ef6645a2debc8f37d7
║  8e9182de4b044ace9fcc2cad7d642cae1bfdfc26452f253c21bc84d8e402ee093b7e3504cfb4cf9bc0af108a6e36a9070d5753f5b655d547c2bb2c62b9056f9d
║  8dd8b39e1f6f0a62601d9f69c134eefaa256d4ec6adf7d1156cd08135410e3aa0e6a96fcc599ac42c17aaf8f995ad1fbf0ed2d15f536471bcf29d18a69aa35bc
║  0aa03075ce6554e19a4d28128c76c745654231a05e7812ebe7f431c26a1ae0e9b302222a164e2b22d9dbdbb97dfbc2987bbb9933152a963716a4ca707cf0c80a
║  506b97ca9e46ca49bbc21bd37609de6da8e1ad65de2a569b27b82bd16372a9629e8799762febc08a3ac0bfddc2d3de0e44112939a8a358b6550ea985638a6955
║  f07f699e79f6a479230c97955223be2bcf8abe4c6366f5e7f2a056bcf42d7a9ac6bf0391053c6cd1db1f2d9896ec230c2888e7117b07339f228319993e55d3bc
║  d189f39b3ae0d18ad408af5ce02e2fd5d6f68f1a3b3a820c8c03b5db5b5c514daa608393f173bbf66ea21e3e0ecdf0f5e33f3bee251984e9d772d2ba20dad1e8
║  b0476ace81fce94ab006c96f6b62d882d459c67e1434d1cb73429435bef692d46c338d6471ab3e04972d85bdc65969284e59507d1625f38224c1be07f82e0e66
║  043ba3b2898a118c2465fba4889904631b61f76d97f9494944c62d9bd76f8176404a89690c0a29f764e18715124ce2bc1a9cad2c1cc508f7b72cf09c26b2eeed
║  72d8cf4925d2d6b499258b33c356ebdca2521e221cd0e615c63b0a8240442eaff7addfb543f67e6480ba587935bf5008868959038c35dc95fc68e8ce3a5d57f3
║  18c82b9743b117d0dc4ac81ed0e13f7036999e2d5e7a304e5eb1da7d7a469d36275e06229940f1a4c76d1273b42e0946b172028c0c5b41e6011a8b108fceddb9
║  2a071130f8cfe1f8638e4c5069061a37596217ee24a07868010d644d39da1f42a3917c52bec3c0d60779ec6bf4bc53c536234d86f499abf1caebf51c5a5f5704
║  1e9afad6510aa0a825567db236ef381c7ea783b1684f6d7454668a026b2750409d8f85c2c340377d562f15e6be22ab2e3600eadb0130b3320dffe01b78d95a41
║  00504af051397be124b658abd260de78771daeb86c14e58d9d507eed4621cbf022b838df6a776a34a7ca21303c1e1a72dbf43144586f32f89b01ab3e4337167a
║  a9eeb2722c26e7fef024031e3821c6c85ab6526a745919b1754076da1eb3a455ef84fc23f0f545f18d020c2bc9e834a4bf80529fc04233e0b161cb6465fb85ba
║  2c94b921958aa669664336ecd9cb19be849745efd6d13362309bec14b19206a11e036e12e2251a6a4729ef6f9eaad84ccd85aa4eef1c179e624d6ab36e5c8e17
║  9bc407acd59e9e12631a153975d886a35f60b7980f5eeb65a0ca9a4e12cb5787c493beb4d5f21c120b8e3060874efb45395dc8c8141ea76432448033566a8d6b
║  04ef733a34cc881d409a523768357bf1821245c84fdcce63ac9c95e14a8ff4bd90a18c9ac549386f1700330de76c0fa5a2dffc1c604a6944857cc7ed3c2b3747
║  f15e909a4ab401369860a5e414a9a83b78afc4f8afe41a32002d538e6448ff704018e989498f69a7255878638729d57e1de9c93c16ca9aeedbfdbf329592e6cb
║  84fbb2db26c39879413e2ccc8e339b4305036222af37d9cefe81108b2fe4c5b62ba812e1eb953b808e41c3216f62391cfa11044874d70ace2f816a112d78df98
║  817b7735c2803b48f64202431a8c868a8c3d69452dad920f99872c65aaff651c61cd6b17d5d2d3ed1ab3db8afd764a3173b810f4c513b9e7824d96dfac29a02c
║  a362ddaecc2507e3800d905c4e0e6cad53b1996ac13e38f6cb41e0f26ed52adde76ad314a354fd0d865449744aadf3a6385c2b0b0b567d9af3dc8c45f4dd2d3c
║  0f817d4fefd8ae6888af8a8271e563aff28abd6d806b7d7e0626f2603d0a5a2ac34991ac15c1b0c3e9f0434831064439b138a0242443d226bbf520b5b898ffd7
║  0e53c2c321b42840d60c44d1a92d0e4103609468474442f932da783bb5627ff12967052d1d07c5bf4cf15f62c1b54c42b973fcce6b9dfdeb95659142b5ec3244
║  700168c2c8afd7df41e41e01b6a3d2ba80a369b2498d48ed74bd8b605c0044fe3eb3c111b8c784457f5a46b86618e634c80740547147efd7a9eba058c79284d9
║  b8b8917bdc6bc9052135665f94568cf312573040b8296b91e39a5bcb57fdf25a21cbcc2b77514af604b044061c974dccba9a8b9cfd0e688db46b124ec53387eb
║  b392c52fafbef4be32bc4bb5ef52b3f89db6f54046a573d828d38f6a8254fd7dd37ebd3241f701d58acbe0c902f4b8714b53f9feb12d04497166acda54d93c88
║  155b99e16efb1f59bfd1c5e35665212f5c68b10de7558ff0f340ed1cd8636fbbdebe945b56e0fa3e88a0baa3fb2ee4fc1e72bb3f9142bda1ebb2430394b2aaee
║  1ee65e16efd683f4571b3ff4d199be3e677cda00acca5a49798d70f88f7d55824637b38b5b1319386ef916538c707e2ea3a4c07430ff0d80484a0979c1a73c8f
║  03ea0da4e3e6c832ca72d76692200029d4e4c4fed67aabf6e5d356fe31c531aa95100031c246d89e11e13dbfbdfbfaea3f24f9fffd19fc6b3bd44d0263a45c67
║  5f31085e6ac2445a772a13255a44f1a2da350a8b5bb4b01193f346eeace4ca00eadecbf916e0e6db92b57898a5ca4cdd0e8b9a737f7d871544ce4df0b94f8276
║  c49171fc765e57f04cf76fb96fe5b5d160805db1ce6f2bf09d952b172b08357ce2ed1fc0f71583cf61c8d0d66e458db787b0958912a28adcef925ab75460e029
║  8b193278f538694c62e0121d4cbab4d86eb31f43034ba4b63de78ff300d7de114ad92960657870320c9e55a26d35c044061f94f1921a62a6ddbe84ec9755d15e
║  a1139e6da6b8736c4f32dc7310904e36ad84733e315da11a2df43c4c7e578b3be0d760feb3affdace5477e7ad00bdfc2a983567421f2c764339422c6a0922042
║  1ea8a4cdbc20f95b8509fa91d5e5a0b2363301255f0d808b5ed83e0c8d7148882d2a315f355696e9d538672056fcc420d4158a631ce13df16da74c36c4a870a7
║  dc28d61935b048d254e64f343916ca75b1038561ecc141f236a9596c434058dc4326e2537a6688c8a210bf17ab8f2d7a1ee62d77cabe5a9722d8a8adb3e95cb0
║  68b0f6ce3e159e797ee5a8c42222b6aa880df23abb924eceff9d3f8d9b3d66963ce26a411e8ef5ddf7218b16435d2ab0dc1bb76833a2850b610abae20b306656
║  a9aa1271e5fdd1e6ca7022ff4406da5f780c6c2b87b0265a169576f51bff912c3e2ab31b41109ff8ba55ec6ff0ea82fd8f2e38e37adecec7f4ce688d102b2f95
║  4468db510714cd13cb41f5174029a5e3762650d0c20957f1f5599720408b3f9a5004c8305807fcaf2cb76bb2bad1197e5a538066002e0c8424279c1e64962e11
║  084c4e3f78f5d183da05a2f7ac28dcf22d52e28c01ea195e446b45c1e6c5c3cef618efb30e3b19ed0c2912d83cb75f3d0d54a4f16567826831df5dbdd1dc4617
║  389134c16e30c6068ded7f4ba029325fa1d698630810f046b7067f7a1def4e29fb6e036f214fe6727c8d1d8ddcc211f771744f903a84ba171853e93f84de532c
║  78114c8e307dcae68afa7590806fb5b4dbebd668be961c83e5f8f31433b722811ff2b06739d66c2f52faea5af40775734e4f4699064ab878f9666ab465e4a835
║  27f2d510edd2adda60228a2a5cbbe3821a545a784a5cf09e26d75e86b0d2eef131658337ce0e1ce0ce734f0242e924a817ac1b9d44516c4e904ba22d010be89d
║  c3c03d4543fe7f1273ebeeaa67f59c374bbcb161a1a8a90af0b72724113073509cf9e3df4bad0dbae07604de66919b9b850ba18ec451085e34ebffdbe9db8f93
║  c583bcd27b008323555782c94559fbd087475a1502c99ca9f9de14838b1a117e802478c476e9f4c3cd1d2c3ff0c091474a756089e5a6923300ed5fa3dfd3554a
║  9fc74d578d6d4d4cf89d893a69352b9fbe82dcb7dd1971a5171f434067f82cf4eb5b366e34f035c38de89d5e840e0a5d37553145bad42bd3e6e3f769e472f779
║  29d0c4ed3967722472c54114afb9536c8b701ec86a5fc3dfa03aa3c569f3c1a0371a0c942f17621990a10a4f288e3c2792321fdd82f76ec2955e0ccdd0b744e0
║  7215b165f0479b7c72c0aada75721bab54cb7944295914d973b5d531fe242e89a51d4b1a73a0f45e0178fee930ca40dfda02bc2fe0fd4607be064266eba5e16a
║  cd1a3c81262d3ffa3d521336cfbdd2b9b77fe59ad89d0170ae4dd48b59de243da8517b3ccd934abce2d47d6389bc03aa2c4e8f5688f2c8a69458afa02e68c8e6
║  8784bcc391dceedeff025f72741ed520fc025a629b482be9a4765e4a6d888138813709769ebc74569ae14101d36b891deff0c464891d7180d1e6262430ef58d2
║  a889d26d33740c43a65f9b99d710fcee462caad0a5668f71c94b2b4866b06029fb29b8cb742fed16dbc47a386d99dc7e856d51d4926d975b4af7bb817c9a583d
║  f78c53573bb38ffd110324d7fe72d310095c56b82b1f3168a07bb128a4e76d6c4540110e68724a4b463d10f2a955e8c029792a59890c962a6b903607a72bc4d8
║  edbe6a43a90f17d1e67195859a06ff505c6363d71b292839656f7bf9b9fe3d3ef9d7ea4c0dfe13afc6c22de6fc7214f477f8e870c914d4abee92f7317badab5c
║  2a388d95bf0a203c7997a1b2cfd7e8f90c0d143b4f5662aeb0cbcfd4f508363d4357629297d1f40a28507087fa3c6870b1bfe9f2232f5c96db23363f528a9c9d
║  a0de00000000000000000005101d272d343942
╚═══ 1 ═══╝
*)
