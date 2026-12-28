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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c07f9e47ab07d7fe5d7ff315a866f2e61065949416af19be30659331d6361d985982d25d05cf16e9775601e59c16e80029da0478a342d1e7ced61b773796530f
║
║  558756b0556d62f61e184ebf0b12405a3f22e5b5ded8afa2c21303607f7c1be32b0a076c0c39dc0694955c88227a3105c09d71e17d19ac5954cb10737f43d1d0
║  b6c12711fbd9fc3d8e5e29db06b7e13f8246dd9e4fc417366bcffa4068ebc3184b12923045af26afcfcc018a3d301e02f84ac21fb43505065c6d829c672bff43
║  0e7ab0f12399d91eabc99921d04f061fbc2d4b5db559a79cd8807f1c52155b59db362be3bc8532d0dfc6f5ae3778b57de3583db84aace5d3fa8776faeef41a5f
║  a2b8e24b0114b7dd96a2409f77064555437f34ba2c4a3420cd1570761f681647daa676b011f559071cef6509c54766477a30bd2ec0813eec0ce6c68b221e2155
║  8ca12cc07cfe3c666664d5ef10b19a6e43533b819d0be4c8a59dff5cd81335a68603ee50a9eb854f9f67414350bfee088b510533b36f23c10af1791752408358
║  2fc4734404dffab592ee546a6ac51ef9b8ed1db1204ec8a7d04b95c24b6806d5c66e31b52cecd9ec20f720c5c83c447c7f4703241d74157cf0994cd36171c566
║  709716ce6c304758d73005f088bd73de858807812f857d66794d27bc3eab28dc46f338634eef8131fad80a1b037961b68a808a053f8dea4ee4e8741717b5b712
║  a19e2b5aacad5136036eeed88124a0da0d15aafdaea0cb98d83868655d238bfdf71acc556f639e6c4dcd3e227338649498dd86d7671b68b1e2010b5dbb524d57
║  d60bbb4218048cf4d2bd73ce1762d1dc8fb6c401710fded3bb7cf6dfdd710d719dac856f3343321454638bb2df1039dcdb8c7ba4cc4c9a987620caa259bd4775
║  498230e2dbd0509aad90f5f565e39e0b26978fc9dadd2f20cfdf36554189bc9e68d2ae613315c07914c24b1b69bcb92d6c92646c71cce1113a13558ace7b1742
║  3dce55a619db61b24755cd4de08fe23051b5871203bcb420ef50569c1ca12e8af94ce39e81a10c4cffe18a859e918c26376d338303b77d819cf1012261cad8d6
║  0513178edb307616884ae2a40da5e3895bc89bfd46108b4fdae6b0b3d531ea12df56429148b0e1d6e6ecc74d896e94f1eacb407fc53e3d6b5255858a2874f40c
║  c2fa9d758b9c4f72db1950e654548318ba6e56108608e008a9029fc2923177ab0ece01b2c58cb3193085ebbf8da8447bf98669938b1e195be07794ef865333fb
║  b50de56dd71e818103fab2d2ada1e74f5f00380df71211be807a31bdf108842cb35ba0b492e9061408e36c0f69a2d7a8de14bfea383a488fab12cde99d0210d1
║  7aab6505f6bcc752df25cfbdb2a8195234ea611a996f527c587964bae539cbc8ad22747095f2b536987dc14852ab73292b0da173c8bf92328d9d5521071d6c17
║  633fcb34c39227437fa3ec56999b03057278be810e1ebba5bb579c38f816fe7576007f41fd9d6eb9f95a6572ba7f3747d61398088a74de505b8534fa833fc26d
║  135beb1fdfd69e5533f199713c96552ad9ca9e8198ece6a6e0f8402744583203f095b4c11edafbcce61fdafc7ea516ad6d0db0090ecb2dba7f277aa04157b577
║  f61d87c2109a7c04d92199cd4710761fe9a6369e258f4055e2faa73e011e183520fac289f0aaf5fb9d3d9fd3febc3325931b7ad26cb867bcdc5803bbab24939f
║  8063c0f7b6657090276f9c19dc206d982ac2d9c18424b8ef5416dd219a879b5681469480c16ccb3e6b050b80fb1d225d36ade4c2b94d910fabb11bbf0d36f1de
║  8e23ab29e7ae9149b246bdf07380edb3462ab5206da9499c98a9f61283124834f21d7014318f16897b37c87f476e8f472f0382e256a844fbfa075898734df3d4
║  db00022a0cc24a0f09cee537eef2e2bb667e96ca56b3b142da105c7421bd0ea4735c996d435389a6c35a10ec8d6e80707fb8d589aca48efb556ca1073b2f0c6e
║  67eb3e6128fe4d06c6ce37f9544b4a4940e9334f14a345a30313071379c62e6e11ea0f36709d3fcbc869a50279b84706b6afade78e31fbe611ac84d961aae4e9
║  9e14292cb3f4cb25dcfaa91e93ca455f9c590948e5ef483d1baf8726d8a6799da9cf955f9954d2476477f33ef1a5f319b1936a24157d4f1309102bf7a790b613
║  d77c6bb507831acc2c32737427da48e0c9bdbd8145c97307d4d4b0adea1e47c9c07327a4af779de15e114e8bdf75af8fdd5d11d7f912f51d133722ae5e04db19
║  a5312b3116f26287b3d4d7b6c169fef6729972c5ca5e17beccaa1c00b8a9563568e0bcb90725ff69beb2e1680e2af09397c44882e0554e105f3d56983fdae818
║  96adcb73fb95e2652a6638a454f30263c05ca8924d84377d736a2c01c0a35b3db9ae15e5b97f97f815bf164d03bfe29b6c4fbd9dbeeb1bbc04ceabe8bb3021f7
║  3257320b033aef6098f01ff9da24750e93e4540f9394f8aea02584c274aa1d7006aac23d91056474ca3252669e5dced9d33d7095f3a02c71b8ab4fc6cb9a88a7
║  c4677e12dfc3a9abf239320789c08ff33704822818721491b87e1e33c406645418b35f7cc72cfca907820f1f743bb4cb1f1c9be41ab621a73f3c57944ade27e0
║  f799958ade4dd09bf68f7cc15e71fc90e3b1a4ec6eae32d33398c174cf96448dc6b67efcd21cc19fd10b66971b9926d2f5671778aa76ffe25d298d93a32ec076
║  36a1c8c17b8bdedc159a397099243f1ef5848f470d2bd8c893cb6089800523caf563e7bdcff88fb4d911437aff8da3847d9b92cc8106c2c02a284a140605639e
║  4744ec585312592dcb99dd0e00818fc1cd98794a8691ca28a3ffeb3bca158a7ffd32abbb6effa66554b0dc5096b93bd9a08a32e07dbe4e0c4b865645e5affc19
║  373de724e0e6ac9a2c56dedf460f6c5f3bf1c08891fe02f06fdc3cd1ca629df1446f915cb14c2f04573a78a55da30b299e74f6515f7290f890e4a80ad92dd7d8
║  d850c3c362af00a4103738e44cd9ae3e3199c3c9795490a9f957f97bf95cb173a4fc79f5e458b897313c01dc95c268d4d1e40d216d48799823ea1aca2a1137b8
║  95e8d9d86958bf44accf64b7669445448039e3982c2cccde95ce51ccb9366f77a1283080b244662745b0b461a6f04d765665d740dbd694e4f6609ab0f0839408
║  06a5f4283298dc840822c838c21302ff925396521c7c48c4ab288218e801bd138f3350e4b2aff5ac6a07cb450ab801322414b6ccbfc8e34c049e8e49c660a9c1
║  34cdbb58a4ffe36ce805d69e42967a179199304efee755cc8810f3a2cdc3b280b0f545ea18c3b49f168e0f79299cdbde1d4755280a0011e51135cce8dfa7ba80
║  d833fe0d3e63e94220cac364d4fbe97778685ad84e5d18d508ea137c9b914dafe8843492e096d46045bbb62e400d60711072ff1f346e5decb1162d5071c03f39
║  83b779b5d0a4f3ab23b910d0f073d12386daf436db13d963e8c534f36ee362dc3bcbbf1794bc603826e7ba7de53ff221c14d0643e4809731763cde6a569ca0e2
║  df092fe05f659cfba07b3f39712ad45c2a1dbe89fc1aad52cc8cb2011de009ff100f70cc851eba26ec6ab1e4067aa15fe80a60129f9977774532bb2e15dd1148
║  358327f42f4af12225333cb4ef7db9f951b61635550380d97a39d018cc226d5a2d9a6929a25526f44a160e76cae3ed6a34537cfc53f2b7ff2f9c503065cdc0e9
║  751a40a922239fdd4e575e33369408201cfff206a7297bcf2c621fe57e50f60923c7d3d98f43afcf25b3bde91066a0e2296b52df73868b826b9ad340bee063f5
║  66c917865bf85ad912652eaa766fdbb50edafd29eea7cf59060591923c2466a0a4faf175eef4a6a98f86268299b19cfa16822887692eba62528cbb645463d11d
║  ee3c3b12c2b21e56e02b736c9e1da7cb1ac7f5bef15f1ba63062c71fbc233890ce845fa617ce5d40208d3ec78abf676e5d156eaf23f0e025930b464e2b82d90e
║  e5440fc28b2da132b4ad336ce08da20fcb9119d5c37e1f3920120ebd3c72dbc773bb4a4a06016968276f9b0099217cb05324db50752fe3aa2f7cf917d2ee99a1
║  1ddbaf802ad11f039369e7d476b745d1603c06b5b23118153c45200f3820313fa26fc21e7a155687e64a86e336e601bde7ac221ceb6b5f11dec336b5ab0eeeb1
║  8f9ac8100c1de3b30a4963e7411743a23a3ee787e01b447288d25f0cfcf03a37f5a110fa256faed29ec98bf1117bad5a0fea09246ae4b9c226629026ee14c6bc
║  a3828bf955cc1529328ee716f2e9466eb2576eaf2075bfa4113f3ce8e79f906a18384aadb56acb0e583cc72d8af766d38068fe0399010af8c4b316252f8b5ea1
║  099689546e20982aba7f1ef86f0e4ec5fcac19fea42e9e664d05addd3b52f85a35711af92c849346c29fc20b917e4d7a467f89e40412b6ed1d6eea702bd2ff81
║  2b91bb249a3eaa959d0e202165a738525b8ec040526b9957c3ac3671b4f01b956ee9658a004fbf28bcff839f6345f7f9c2f3738c783bd7121edc7af2ee58c7ef
║  2bbb9b550e76a1b6a56709143cb510b4c7f8fc6d6ef786465802517ab40828053c947f9a9f8d70c27bc84bc560740fb0b4973b0c73b267a9a1deeece5127850f
║  e77ed06850a13a6a5064102eda519dc229974fbffbb432295579ab959d03a2e043d98eec5dda39d602e86509299c4d976f2b366bcb0aee2d6219eddbca9a00d9
║  745d2b79136c08dd3b7c74d1bbad147abd0525273cfadbf9bf3c3c7ee9b1634171d8d785bc578e692da7f22082b82ebadfe5ff22396fdae52618ddb9772fcd8a
║  676aa858e5a4c8ce9231743cef4027dca3d53d8179dd5154493217c88197b77000cda47a539d4e579d56d8b33ee09e7ff14c5a61bf85fe17efd45456791430d7
║  458eeab23c5e9c9e53746a4eac497428c736b3da2ca82aaa860c00df31c8841f7e1911bf22342b5e83224211c4c0f89e1d66bfa6d1e71907671716745f28eada
║  73e8432ce9f990f9e680609924a46f8422cfda757447a98ee82bd378c5d853d90451429fe7ecdd354c58a033a6ce9c0ba5fd24ff45d5af3ebda99765672a0bc1
║  5ba4ec88c9309b60efe4c38c0442936fa186187f0fb93484286fdda0b4cb209864dc3417117747a12085e2ee08976d5ac370d39506af7187278ae1482b194338
║  ff6f7fc7c381a51770cd10c0dc2e375fffc9207c5dbc95f31c0a418af32143ca4ab5a551ce396771f164f404db4ad25cb9ef70d4a62c4a22ff5a591fa5646b54
║  a2dbd60989c77e2ac7b4d00c0e5c5675fe38d45e5c1efd22817739f5750b2f38ee57fbbff33b9b9a0c81c7d3e09c98fde967176cc98be12f68f59b0343d0384f
║  bcba004a21abf1f4352f5d8d4686f4e283b8f9e54a7b32f023dac53b305ca2eba7fe5e2a6bb00cee1214e06f380f0287175974f0425319c99941200d4534f78b
║  fcccb70ab2fee5032659030880542851a86445b0f473078273a4aa6d992ac1ccc3c99d649f1e4e9cfefd732043120e235d1baaf9d3d36998d3c850ce6dd5097c
║  7e910dca5ed438bdb807e4129f32ae6d0a240fe27e5b4765dc68ed857be0b4fca41d8f601021143063124beaa2dbb315da359c61ac53f1314536d49dd836fed7
║  6b3965c2c61f63a9e12c9c0a8da69ef1a1cd70de17e5cae49d8da259130cebac2664d976e3568223674d6ff1f235152c3326baaf301a986a50b9d0b968a731f9
║  37162de7c6cfe85fe4aef0da8ab70460ef35855e04f4aa13243f3c5473d863b2168c802ce9eef05449f1def78cc2e9cc800f9b44a793968e96781800594f7fb4
║  ded48e86071742cba09faccbb8da102e6ab5e1fd61a39afa04e9a38c6cb8e11f6091de95a0023eb2b2c80d4c724ac231103f4973bcb9251526762be62dd4dc43
║  32b565b331d5f3dc57ce97045e917b2a4a50b25a5b68f5d4bb41972ddc4f14b9eb27fdf977722b82d1d1df9dcc63020681094221a473246d6a354535427f25ec
║  cd5a2e86fa1f460ef3927311fd932a05a1191541cd0b95f63ca02121279ecefd732c6b612fb2b6b3561bf22065c732b9eead404a97a808129062e08f97dd14d0
║  43740de5d36c135f30e53e9cfaee80561ff63d39f3329872b947e0f4c56eefba63a5632260c2090f4653666673c9c81c66361e6c7920afe72ab560da5533b72b
║  1e8b427c0260c4c8d649b7a82c46bf7f0c3f6575684c04684bdfd5fff8c0f56dd7fba0510b50c6b33a16b88ea7f01640b48c9d4b8f2bd8ad88eb3f37ead51600
║  755328f9d4785814e98c6ade73bf6c45d2ab97e6d1626fc443ad9c8ce5ad31a9e4e24dc07732ef3213158479259a69a2edd70b37c3bb0e0d950ad2056d7c37d8
║  e447d8e50f1630286a9dd522dd2b28e6cc2deefde73b0351905ea3e58ecace2a662e8b88612e645d1e1321da47da6a11b28fcf1f2766610155b9890014577163
║  701526c2865bd0c174cd6bae84cdc0bef6a8fad0f2a6f163fb0362a81635128572129d279e5df70836e28f3e468ec062bd5e682209d2aee32d46c00ea0c4c611
║  0f1055b0c1d4d9175059b6d0515e637d809ca6e323449da3addbeff21353558f9ca6b9c99394caf41e1f4d5d5f7f8bbe1516242a344c7986c2c9df0000000000
║  0000000000000000000000070c141c2428303b
╚═══ 1 ═══╝
*)
