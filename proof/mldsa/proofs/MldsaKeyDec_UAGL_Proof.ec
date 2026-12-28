(* unpack_pk and unpack_sk of ML-DSA-87 and ML-DSA-65: the seeds and the
   vectors written are those of FIPS 204, pkDecode and skDecode
   (Algorithms 23 and 25).

   unp U m s o c lo hi j A   A represents U applied to the c bytes of m at
                             s + o + c * j, coefficients in [lo, hi]          *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaPack_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof MldsaKeyEnc_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Regions                                                                    *)

lemma disjNC a n b l : disjN a n b l => disjN b l a n.
proof. by rewrite /disjN /#. qed.

lemma disjN_sub a n s N o l : disjN a n s N => 0 <= o => 0 <= l => o + l <= N => disjN a n (s + o) l.
proof. by rewrite /disjN /#. qed.

(* the source of a copy or of an unpacking call has not changed              *)
lemma bytes_src m0 m rs s N o l : frL m0 m rs => all (fun (r : int * int) => disjN r.`1 r.`2 s N) rs =>
  0 <= o => 0 <= l => o + l <= N => bytes m (s + o) l = bytes m0 (s + o) l.
proof.
move=> h ha ho hl hN; rewrite /bytes; apply eq_in_mkseq => i hi /=; rewrite /bat.
by apply (frL_keep m0 m rs s N) => // /#.
qed.

(* one copied byte, the source at offset o                                    *)
lemma copy_in m0 m a N s i : seg m0 m a N i (bytes m0 s i) => disjN a N s N => 0 <= i < N =>
  seg m0 (storeW8 m (a + i) (loadW8 m (s + i))) a N (i + 1) (bytes m0 s (i + 1)).
proof. by move=> h hd hi; have /= h1 := copy_step m0 m a N 0 [] s N i; apply h1 => // /#. qed.

op [opaque] unp (U : W8.t list -> poly) (m : global_mem_t) (s o c lo hi : int) (j : int) (A : W32.t Array256.t) : bool =
  reps A (U (bytes m (s + (o + c * j)) c)) lo hi.

(* ------------------------------------------------------------------------- *)
(* The unpacking functions of one polynomial, ML-DSA-87                       *)

op ut1_87 (l : W8.t list) : poly = MLDSA87.SimpleBitUnpack l 1023.
op ut0_87 (l : W8.t list) : poly = MLDSA87.BitUnpack l 4095 4096.
op ueta_87 (l : W8.t list) : poly = MLDSA87.BitUnpack l Params87.Eta Params87.Eta.

hoare t1unpack_87_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt1_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut1_87 (bytes _m (to_uint _a) 320)) 0 1023 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt1_unpack_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut1_87 /=; apply t1U_87.
qed.

hoare t0unpack_87_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyt0_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut0_87 (bytes _m (to_uint _a) 416)) (-4095) 4096 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt0_unpack_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut0_87 /=; apply t0U_87.
qed.

hoare etaunpack_87_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 96 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 96 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ueta_87 (bytes _m (to_uint _a) 96)) (-5) 2 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyeta_unpack_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ueta_87 /=; apply etaU_87.
qed.

(* ------------------------------------------------------------------------- *)
(* The unpacking functions of one polynomial, ML-DSA-65                       *)

op ut1_65 (l : W8.t list) : poly = MLDSA65.SimpleBitUnpack l 1023.
op ut0_65 (l : W8.t list) : poly = MLDSA65.BitUnpack l 4095 4096.
op ueta_65 (l : W8.t list) : poly = MLDSA65.BitUnpack l Params65.Eta Params65.Eta.

hoare t1unpack_65_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt1_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 320 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 320 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut1_65 (bytes _m (to_uint _a) 320)) 0 1023 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt1_unpack_65_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut1_65 /=; apply t1U_65.
qed.

hoare t0unpack_65_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyt0_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 416 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 416 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ut0_65 (bytes _m (to_uint _a) 416)) (-4095) 4096 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyt0_unpack_65_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ut0_65 /=; apply t0U_65.
qed.

hoare etaunpack_65_s (_r _a : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyeta_unpack :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ okp _r /\
    to_uint _a + 128 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _a) 128 /\ UGhost.safe
    ==>
    reps (coefs_at Glob.mem (to_uint _r)) (ueta_65 (bytes _m (to_uint _a) 128)) (-11) 4 /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
conseq (polyeta_unpack_65_h _r _a _m) => //.
by move=> &hr _ mem safe [h [-> ->]]; rewrite /ueta_65 /=; apply etaU_65.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_pk, ML-DSA-87                                                       *)

lemma unpack_pk_87_a (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => okv _t1 8 => to_uint _pk + 2592 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _t1, 8192); (to_uint _pk, 2592)] =>
  hoare [ UMldsa87Enc.f_unpack_pk : v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 8 => unp ut1_87 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j)) /\
    frL _m Glob.mem [(to_uint _t1, 8192); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_t1 k_pk; rewrite /pdisj /= => -[#] d01 d02 d12.
proc.
seq 2 : (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _pk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _pk) + 0) 32 by apply (disjN_sub _ _ _ 2592) => //; apply d02.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _pk) + 0 + to_uint v_i{hr} = (to_uint _pk) + (0 + to_uint v_i{hr}) by ring.
conseq (: _ ==> v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\
    frL _m Glob.mem [(to_uint _t1, 8192); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 8 => unp ut1_87 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\ to_uint v_i <= 8 /\
      vout (unp ut1_87 _m (to_uint _pk) 32 320 0 1023) m1 Glob.mem (to_uint _t1) 8 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t1, 8192); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    by move=> j h1 h2; apply hb.
  wp; ecall (t1unpack_87_s (u_leas v_t1 v_i 10) (u_lea8 v_pk (u_add (W64.of_int 32) (u_mul v_i (W64.of_int 320)))) Glob.mem).
  auto => /> &hr hs hL f0 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t1 v_i{hr} 8 k_t1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _pk v_i{hr} 32 320 8 2592 hi' _ _ _ _ _ k_pk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d12; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t1, 8192); (to_uint _rho, 32)] by apply (frL_step _ m1) =>
      //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _pk) 2592) [(to_uint _t1, 8192); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d12.
    by apply d02.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _pk) 2592 (32 + 320 * to_uint v_i{hr}) 320 hL2 hA) 1..3:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_sk, ML-DSA-87                                                       *)

lemma unpack_sk_87_a (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => to_uint _K + 32 <= 18446744073709551616 =>
      to_uint _tr + 64 <= 18446744073709551616 => okv _t0 8 => okv _s1 7 => okv _s2 8 =>
      to_uint _sk + 4896 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _K, 32); (to_uint _tr, 64); (to_uint _t0, 8192); (to_uint _s1, 7168);
      (to_uint _s2, 8192); (to_uint _sk, 4896)] =>
  hoare [ UMldsa87Enc.f_unpack_sk : v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\
      v_s2 = _s2 /\ v_sk = _sk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 8 => unp ut0_87 _m (to_uint _sk) 1568 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j)) /\
    frL _m Glob.mem [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_K k_tr k_t0 k_s1 k_s2 k_sk; rewrite /pdisj /= =>
    -[#] d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56.
proc.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _sk) + 0) 32 by apply (disjN_sub _ _ _ 4896) => //; apply d06.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 0 + to_uint v_i{hr} = (to_uint _sk) + (0 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _K) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 32) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _rho, 32)].
    + rewrite /=; by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4896 32 32 hL hA).
  auto => /> &hr hs hL f0 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 32 32 4896 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _K) 32 ((to_uint _sk) + 32) 32 by apply (disjN_sub _ _ _ 4896) => //; apply d16.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 32 + to_uint v_i{hr} = (to_uint _sk) + (32 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\ to_uint v_i <= 64 /\
      seg m1 Glob.mem (to_uint _tr) 64 (to_uint v_i) (bytes m1 ((to_uint _sk) + 64) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0 f1; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 64 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d02)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d12)) f1.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _K, 32); (to_uint _rho, 32)].
    + rewrite /=; split; first by apply d16.
      by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4896 64 64 hL hA).
  auto => /> &hr hs hL f0 f1 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 64 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 64 64 4896 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _tr) 64 ((to_uint _sk) + 64) 64 by apply (disjN_sub _ _ _ 4896) => //; apply d26.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 64 + to_uint v_i{hr} = (to_uint _sk) + (64 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\ to_uint v_i <= 7 /\
      vout (unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2) m1 Glob.mem (to_uint _s1) 7 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 7 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d04)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d14)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d24)) f2.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_87_s (u_leas v_s1 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 128) (u_mul v_i (W64.of_int 96)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 7 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s1 v_i{hr} 7 k_s1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 128 96 7 4896 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d46; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _s1, 7168); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4896 (128 + 96 * to_uint v_i{hr}) 96 hL2 hA) 1..3:/#.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at Glob.mem (to_uint _s2) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at m1 (to_uint _s1) j)) /\
      to_uint v_i <= 8 /\
      vout (unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2) m1 Glob.mem (to_uint _s2) 8 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d05)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d15)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d25)) f2.
    split; first by have h := vec_keep (unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2) m1 mem _ _ (to_uint _s1) 7 f3 hfr (disjNC _ _ _ _ d45); move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_87_s (u_leas v_s2 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 800) (u_mul v_i (W64.of_int 96)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s2 v_i{hr} 8 k_s2 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 800 96 8 4896 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d56; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _s2, 8192);
      (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d56. split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4896 (800 + 96 * to_uint v_i{hr}) 96 hL2 hA) 1..3:/#.
conseq (: _ ==> v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    v_sk = _sk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168);
    (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 8 =>
    unp ut0_87 _m (to_uint _sk) 1568 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] /\ bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 7 => unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2 j (vec_at m1 (to_uint _s1) j)) /\
      (forall j, 0 <= j < 8 => unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2 j (vec_at m1 (to_uint _s2) j)) /\
      to_uint v_i <= 8 /\
      vout (unp ut0_87 _m (to_uint _sk) 1568 416 (-4095) 4096) m1 Glob.mem (to_uint _t0) 8 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3 f4; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 8 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d03)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d13)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d23)) f2.
    split; first by have h := vec_keep (unp ueta_87 _m (to_uint _sk) 128 96 (-5) 2) m1 mem _ _ (to_uint _s1) 7 f3 hfr d34; move=> j h1 h2; apply h.
    split; first by have h := vec_keep (unp ueta_87 _m (to_uint _sk) 800 96 (-5) 2) m1 mem _ _ (to_uint _s2) 8 f4 hfr d35; move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (t0unpack_87_s (u_leas v_t0 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 1568) (u_mul v_i (W64.of_int 416)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 f4 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t0 v_i{hr} 8 k_t0 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 1568 416 8 4896 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d36; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t0, 8192); (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4896) [(to_uint _t0, 8192);
      (to_uint _s2, 8192); (to_uint _s1, 7168); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d36. split; first by apply d56. split; first by apply d46. split;
      first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4896 (1568 + 416 * to_uint v_i{hr}) 416 hL2 hA) 1..3:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_pk, ML-DSA-65                                                       *)

lemma unpack_pk_65_a (_rho _t1 _pk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => okv _t1 6 => to_uint _pk + 1952 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _t1, 6144); (to_uint _pk, 1952)] =>
  hoare [ UMldsa65Enc.f_mldsa65_unpack_pk : v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 6 => unp ut1_65 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j)) /\
    frL _m Glob.mem [(to_uint _t1, 6144); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_t1 k_pk; rewrite /pdisj /= => -[#] d01 d02 d12.
proc.
seq 2 : (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _pk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _pk) + 0) 32 by apply (disjN_sub _ _ _ 1952) => //; apply d02.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _pk) + 0 + to_uint v_i{hr} = (to_uint _pk) + (0 + to_uint v_i{hr}) by ring.
conseq (: _ ==> v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\
    frL _m Glob.mem [(to_uint _t1, 6144); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\
    (forall j, 0 <= j < 6 => unp ut1_65 _m (to_uint _pk) 32 320 0 1023 j (vec_at Glob.mem (to_uint _t1) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_t1 = _t1 /\ v_pk = _pk /\ UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _pk) + 0) 32 /\ to_uint v_i <= 6 /\
      vout (unp ut1_65 _m (to_uint _pk) 32 320 0 1023) m1 Glob.mem (to_uint _t1) 6 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t1, 6144); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    by move=> j h1 h2; apply hb.
  wp; ecall (t1unpack_65_s (u_leas v_t1 v_i 10) (u_lea8 v_pk (u_add (W64.of_int 32) (u_mul v_i (W64.of_int 320)))) Glob.mem).
  auto => /> &hr hs hL f0 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t1 v_i{hr} 6 k_t1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _pk v_i{hr} 32 320 6 1952 hi' _ _ _ _ _ k_pk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d12; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t1, 6144); (to_uint _rho, 32)] by apply (frL_step _ m1) =>
      //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _pk) 1952) [(to_uint _t1, 6144); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d12.
    by apply d02.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _pk) 1952 (32 + 320 * to_uint v_i{hr}) 320 hL2 hA) 1..3:/#.
qed.

(* ------------------------------------------------------------------------- *)
(* unpack_sk, ML-DSA-65                                                       *)

lemma unpack_sk_65_a (_rho _K _tr _t0 _s1 _s2 _sk : W64.t) (_m : global_mem_t) :
  to_uint _rho + 32 <= 18446744073709551616 => to_uint _K + 32 <= 18446744073709551616 =>
      to_uint _tr + 64 <= 18446744073709551616 => okv _t0 6 => okv _s1 5 => okv _s2 6 =>
      to_uint _sk + 4032 <= 18446744073709551616 =>
  pdisj [(to_uint _rho, 32); (to_uint _K, 32); (to_uint _tr, 64); (to_uint _t0, 6144); (to_uint _s1, 5120);
      (to_uint _s2, 6144); (to_uint _sk, 4032)] =>
  hoare [ UMldsa65Enc.f_mldsa65_unpack_sk : v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\
      v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\ Glob.mem = _m /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 6 => unp ut0_65 _m (to_uint _sk) 1536 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j)) /\
    frL _m Glob.mem [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] /\ UGhost.safe ].
proof.
move=> k_rho k_K k_tr k_t0 k_s1 k_s2 k_sk; rewrite /pdisj /= =>
    -[#] d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56.
proc.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ m1 = _m /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _rho) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 0) (to_uint v_i))); last first.
  + auto => /> &hr hs; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _rho, 32)] by apply frL1.
    split; first by apply hL2.
    by rewrite hb.
  auto => /> &hr hs hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  rewrite addr8 1:/# addr8 1:/# ei trunc_zext8; split; first by smt().
  split; first by smt().
  have hd : disjN (to_uint _rho) 32 ((to_uint _sk) + 0) 32 by apply (disjN_sub _ _ _ 4032) => //; apply d06.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 0 + to_uint v_i{hr} = (to_uint _sk) + (0 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\ to_uint v_i <= 32 /\
      seg m1 Glob.mem (to_uint _K) 32 (to_uint v_i) (bytes m1 ((to_uint _sk) + 32) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 32 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d01)) f0.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _rho, 32)].
    + rewrite /=; by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4032 32 32 hL hA).
  auto => /> &hr hs hL f0 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 32 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 32 32 4032 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _K) 32 ((to_uint _sk) + 32) 32 by apply (disjN_sub _ _ _ 4032) => //; apply d16.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 32 + to_uint v_i{hr} = (to_uint _sk) + (32 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\ to_uint v_i <= 64 /\
      seg m1 Glob.mem (to_uint _tr) 64 (to_uint v_i) (bytes m1 ((to_uint _sk) + 64) (to_uint v_i))); last first.
  + auto => /> &hr hs hL f0 f1; split; first by rewrite /bytes mkseq0; apply seg0.
    move=> mem safe i hn _ hi hsg; have e: to_uint i = 64 by move: hn; rewrite ltc // /#.
    move: hsg; rewrite e => /seg_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d02)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d12)) f1.
    have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _K, 32); (to_uint _rho, 32)].
    + rewrite /=; split; first by apply d16.
      by apply d06.
    by rewrite hb (bytes_src _ _ _ (to_uint _sk) 4032 64 64 hL hA).
  auto => /> &hr hs hL f0 f1 hi hsg hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 64 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 e2] := offb _sk v_i{hr} 64 64 4032 hi' _ _ _ k_sk => //; rewrite e1 e2 addr8 1:/# ei trunc_zext8; split;
      first by smt().
  split; first by smt().
  have hd : disjN (to_uint _tr) 64 ((to_uint _sk) + 64) 64 by apply (disjN_sub _ _ _ 4032) => //; apply d26.
  have := copy_in _ _ _ _ _ _ hsg hd _; first by smt().
  by have -> : (to_uint _sk) + 64 + to_uint v_i{hr} = (to_uint _sk) + (64 + to_uint v_i{hr}) by ring.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\ to_uint v_i <= 5 /\
      vout (unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4) m1 Glob.mem (to_uint _s1) 5 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 5 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d04)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d14)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d24)) f2.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_65_s (u_leas v_s1 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 128) (u_smull v_i (W64.of_int 128)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 5 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s1 v_i{hr} 5 k_s1 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 128 128 5 4032 hi' _ _ _ _ _ k_sk => //.
  rewrite smull_mul 1,2:/# e1 e2 e3 ei; split.
  + by have := d46; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _s1, 5120); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4032 (128 + 128 * to_uint v_i{hr}) 128 hL2 hA) 1..3:/#.
seq 2 : (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
    UGhost.safe /\ frL _m Glob.mem [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
    (to_uint _rho, 32)] /\ bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at Glob.mem (to_uint _s2) j))).
+ exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
      bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at m1 (to_uint _s1) j)) /\
      to_uint v_i <= 6 /\
      vout (unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4) m1 Glob.mem (to_uint _s2) 6 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
        (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d05)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d15)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d25)) f2.
    split; first by have h := vec_keep (unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4) m1 mem _ _ (to_uint _s1) 5 f3 hfr (disjNC _ _ _ _ d45); move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (etaunpack_65_s (u_leas v_s2 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 768) (u_smull v_i (W64.of_int 128)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _s2 v_i{hr} 6 k_s2 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 768 128 6 4032 hi' _ _ _ _ _ k_sk => //.
  rewrite smull_mul 1,2:/# e1 e2 e3 ei; split.
  + by have := d56; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _s2, 6144);
      (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d56. split; first by apply d46. split; first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4032 (768 + 128 * to_uint v_i{hr}) 128 hL2 hA) 1..3:/#.
conseq (: _ ==> v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\
    v_sk = _sk /\ UGhost.safe /\ frL _m Glob.mem [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120);
    (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)] /\
    bytes Glob.mem (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
    bytes Glob.mem (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
    bytes Glob.mem (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
    (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at Glob.mem (to_uint _s1) j)) /\
    (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at Glob.mem (to_uint _s2) j)) /\
    (forall j, 0 <= j < 6 =>
    unp ut0_65 _m (to_uint _sk) 1536 416 (-4095) 4096 j (vec_at Glob.mem (to_uint _t0) j))) => //.
exists* Glob.mem; elim* => m1.
  while (v_rho = _rho /\ v_K_seed = _K /\ v_tr = _tr /\ v_t0 = _t0 /\ v_s1 = _s1 /\ v_s2 = _s2 /\ v_sk = _sk /\
      UGhost.safe /\ frL _m m1 [(to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32);
      (to_uint _rho, 32)] /\ bytes m1 (to_uint _rho) 32 = bytes _m ((to_uint _sk) + 0) 32 /\
      bytes m1 (to_uint _K) 32 = bytes _m ((to_uint _sk) + 32) 32 /\
      bytes m1 (to_uint _tr) 64 = bytes _m ((to_uint _sk) + 64) 64 /\
      (forall j, 0 <= j < 5 => unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4 j (vec_at m1 (to_uint _s1) j)) /\
      (forall j, 0 <= j < 6 => unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4 j (vec_at m1 (to_uint _s2) j)) /\
      to_uint v_i <= 6 /\
      vout (unp ut0_65 _m (to_uint _sk) 1536 416 (-4095) 4096) m1 Glob.mem (to_uint _t0) 6 (to_uint v_i)); last first.
  + auto => /> &hr hs hL f0 f1 f2 f3 f4; split; first by apply vout0.
    move=> mem safe i hn _ hi hvo; have e: to_uint i = 6 by move: hn; rewrite ltc // /#.
    move: hvo; rewrite e => /vout_end [hb hfr].
    have hL2 : frL _m mem [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64);
        (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1).
    split; first by apply hL2.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d03)) f0.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d13)) f1.
    split; first by rewrite (bytes_frame m1 mem _ _ _ _ hfr (disjNC _ _ _ _ d23)) f2.
    split; first by have h := vec_keep (unp ueta_65 _m (to_uint _sk) 128 128 (-11) 4) m1 mem _ _ (to_uint _s1) 5 f3 hfr d34; move=> j h1 h2; apply h.
    split; first by have h := vec_keep (unp ueta_65 _m (to_uint _sk) 768 128 (-11) 4) m1 mem _ _ (to_uint _s2) 6 f4 hfr d35; move=> j h1 h2; apply h.
    by move=> j h1 h2; apply hb.
  wp; ecall (t0unpack_65_s (u_leas v_t0 v_i 10) (u_lea8 v_sk (u_add (W64.of_int 1536) (u_mul v_i (W64.of_int 416)))) Glob.mem).
  auto => /> &hr hs hL f0 f1 f2 f3 f4 hi hvo hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < 6 by move: hlt; rewrite ltc // /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc // /#.
  have [e1 o1] := leas_poly _t0 v_i{hr} 6 k_t0 _ _; 1,2: smt().
  have [hN [e2 e3]] := offp _sk v_i{hr} 1536 416 6 4032 hi' _ _ _ _ _ k_sk => //.
  rewrite e1 e2 e3 ei; split.
  + by have := d36; rewrite /disjN /= /#.
  move=> _ _ _ _ _ _ _ mem safe hl hb hf _; split; first by smt().
  apply (voutS _ _ _ _ _ _ _ hvo) => //; first by smt().
  have hL2 : frL _m Glob.mem{hr} [(to_uint _t0, 6144); (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64);
      (to_uint _K, 32); (to_uint _rho, 32)] by apply (frL_step _ m1) => //; apply (vout_fr _ _ _ _ _ _ hvo).
  have hA : all (fun (r : int * int) => disjN r.`1 r.`2 (to_uint _sk) 4032) [(to_uint _t0, 6144);
      (to_uint _s2, 6144); (to_uint _s1, 5120); (to_uint _tr, 64); (to_uint _K, 32); (to_uint _rho, 32)].
  + rewrite /=; split; first by apply d36. split; first by apply d56. split; first by apply d46. split;
      first by apply d26. split; first by apply d16.
    by apply d06.
  by rewrite /unp /vec_at /reps hl (bytes_src _ _ _ (to_uint _sk) 4032 (1536 + 416 * to_uint v_i{hr}) 416 hL2 hA) 1..3:/#.
qed.
