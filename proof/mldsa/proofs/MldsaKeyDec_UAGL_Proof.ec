(*
UAGL ─ MldsaKeyDec_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaKeyDec_UAGL_Proof.ec ◇
║  kapsam ─ 52254 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4a473ba40ac2fb357eaee9eb9e6275dcd1cba8b4612c67118dfb8ac3b8e45188bdae13a3e29f5ba7460308fe936b085aa4aafe95287f33d6adc9cc6685906a0b
║
║  257ba2ded936de9bce86de4eaca0fb72588cce953e2605499541e2de9fa9a1a9694e9f3bd57f8038bdb485055c5c6d99879e053b8f05d9f92d1086462ac1dad0
║  af893a259d8bc7c54f880a99a90c55f81357eea49af552756085926554d96e3195d3fb6b44d39546b087e9e7d093fd21e2c10abca3f8b5c8d4f8a7c644bdc735
║  6ce9e4c030a70231164ddc38255ea231099986066e5268be5f4c4baa438a7be2f934154766c3cc3d39ec8aea5496dc081e2f328df03d51a7febf343bbc2af7ac
║  85ec294037ad19bea4428ce8de60c04520b0515f566c738219cf06d1d412c095b598cb2f52ea1984850855845188363c3d227991be315994f7d3efd730b7dcfc
║  a71456045f7508ad1278428bbbb1b25122f6b9a690ca958602d580763ecbf280153923df7283e295c7e755ae4dd0c79fde3ad10741ffed7124e67d779f04266a
║  075dc48ef22165556df40e98afbf41a91d46ddcf387429600d4c3ceac3bc8bfdd227e00c4a3c4e4f6371533bdc8f91c17175fa781b2e620b43eba9fb62c536d6
║  349318d70b136a2e48eed5fbe965b3e321933cb5faf72ac718d896f948203c4bb7defcfbf30700f4381fea4bd02643695d0c8567d0cc7fd1559d624251575a9e
║  5a059e2ea7edb616456643304bd469760526cb18405c75e98066dfa90ac61c04136776cffd200ab838fd68730ff81a0c9f547646f8a0140a5a83d3e536f2f2d2
║  151310e30a3f1e8f78e0463555c65f206af931ac6d7bdf40307aa562dcffd9cb9feafc6c4c1b7db8503a4add3bc99043c76b1b5c2ceca932c3720ede6c352fae
║  8009dea67c09d3356c91adf24cd0c34675da34edf48a628e175ce15f3de560699064ec42613a21451377ac4b9237293c5a37b0948654adbf6ed341cbdb78f1ed
║  fe7cace0378b04763519cae64c152738f6796523e2c8d3a1a3eb0aa4cca0216d1cbaf0d53304dee9decf9238fe1bf37fc1bbd8659875dd548536717673019645
║  b1719d0a57d8e251ef7b3a6c0ee1e7e46d2b84676c5e9064e56f15c020d7570ff66561dede100bc15b9b098f8649dad28dd0eb2b0971f9fc7399bb347111c8ad
║  807dddd5069d30865a849728087cdfd7bc1c0056f61e2a66a17f1cdaa508d5311cad35221a45a70e64c0073301e655b720aa4c9ac785a819a152aded03e78c89
║  7a33578e725c44f58d481c95aa3fc138566c3ad06cc7a25ff87fe524eb0420eebd0cc8878d31b421b0ca247133d22dc930f27fc78f0b6ff5927ae587ae38c06d
║  d74bf291fa87c1b099a6dd3dd75508d0712d5c763d09886761fd64823c76f40c4a4ed1a660bfd5a7df6729f39444539aeb651e493bddfc0ac62f74f6b922057f
║  be31ec76daa46c7bbd6961a2db281c83eb53607a84447b84bdaf3e09cfebdc28eab0f3851e13eac0b2408dc5e7d1b53d6fd98587e9e1cafd40daad40ec50781e
║  a3a69d4920a68a28e59b8e8a7d1442811792f6710046de24af20e1cdcc099df9f6708552efb5cc6b571ae3a2b9bd519c885788a0c7e79338aafc6027e06a2ca7
║  ce4bdf88080a410c6be43d5039787315536177c516373b3845827e696f11e2d1a6dc0fadd47d3446608bdf84e0a2b6e4edf07a27afc800fd4353080e637d1d31
║  6a4f251b2346d07fe43c055e6b609417d9b4cb090249339b64f203cdf43b78f5df667f647a0a3115372c19b8f2579cb1bd8437818b45fc14a9cf5cce38556534
║  8a9732004b2be09e75edb092bd255222d5a64a7c59902bc20f12f60adcd92512c41d2208303051da1cf065fb8af21e3ae73f35cda57a5a8b5601c2f3e586458d
║  fa8c3e699ca2044fc2cf2ba93a0e623af18b88be708183c088def2e4c3efaab291fee1311987edbd60248bfb414523e902df15f6479424bbf2df52aea27ae1bd
║  ae0bdf33e23ccfd0bf36178ba3d84363b2c73a7aa40c837cd3524c484e06473264ad0fe6292d92d8aeb6d3623001ef177fb83ff116b0bc943c0ba3b0299d78ad
║  d08be5e77ed698c3f96a65fc955e1a7d1c45370646b737cb3cac00576e3d320aaf8ed809ef4d80c09b07f61faacb73069038dae27545d2d6a8cec178102ca775
║  55e2ef4490c734bf984c2ed64d8a189888c81a717aca3ef7b50a727db1d35faa4c2de75e7908cbfb2a255632786856bcc09c7312c266399a4705d19b4783d4b5
║  383675fdb0400f3bc7dde53373c3c74922c26ff1a47139f26004c5e2f91a0e44ebf5ba61c64473ea8f9f03a34b9d208d866f1d99bebc4c8cf91044ba13314f78
║  e74b033915bb5fd9bf5162bfd966c1717e106b58603e77d96747f4958993b26b367c19ad7010f4fd709d636e392e54a6e37eb3e0a659b21a58ee1d64ba1678ef
║  0a95e4601db6022d5a7edf779c7446b3e70c8310c2f55b7b806e1ad1968fb0bac319328e8becd8ec1112d807d572009eb016e7819a8089df7e9e72fd1f616595
║  2ca0cd3eac4519e93ee8ec90617b0b733ae9c51e6782056ba0a1a678382cc248609ff14f25b970c3c142d97018d5f84ddd4a375602c5bf4f147ecb1ebbbde80a
║  d1febf77bfd7b9d246ff4fd11b5a13799551f7912c96c9ace21c208b8f3440ee005d5f966e440fc4537bf936d0f54daa754e608e3eb76b6f6029874ab47cd854
║  55a64d443686551bc32cd24314a82ab05da57f962a3df4aeae8ac6f85d55c80569234c470e00c4f089b51f685da6dfb96eebea9991fcd4a4327826aebae900cd
║  49c63110a3ebb81fe34f8590a4d3be9956d7768756a38ed3cff029ad60ca5bea8e55e414262927f56c6801edd374cf641530c9e5bb233dd720b5078349849ab8
║  99c561972f60fe8dfbdf36bca92e12898dc442ee11bfd9e3f028689470b7fb7197267f04abb4b685d09a8582b2005a771814ab651ccce76a057a0b029fabd76b
║  cd0d9aef2d1434e4643f254a6dc31360e6942803e18f47b99c5a7d40ffd6aba36c7d0a5f59f1a5ede3dc1cec427785025b639e39f37cf08ec747e3e890163d9c
║  d87570b0b24890f48b9078a0ade2ad619b84c3e83dbdf6e05d7fa8e2b0565094125ed1571563468e3790662dd119e1edcf0056d1c0e255ff58d45928bfe5695e
║  a370b8dc155fd26d3e488b05022299cf66769134e3bdf268e81b7fc2cd23dfc84235c28b5be84ee800a0573e713dcd759c185ef94e4448b15e96e0bf90804999
║  bec062eae970d55bb56a459a22dfb88e4cef5f1a2862999dc5542900512fbb0d531e2afefe6d590c1a8305278e88410d6eb9c3a45c10f4f0d9ff383af0811b5a
║  69d7498d9c84f6abf56c5ea389b15c68aa417b959099f315cdaafca00fada3bda9ca013ea833a4f40f2357c2b253b8dbb272637177b342a55b392e4ad3a17b5b
║  8d3694e9822200a539f0a55d869a1d9aa9148cac553ed88f149481f0d0ff8fd065d6c073ebe29ae54a7764db6b790d357c3e779e87f561117ac040d1712dc9b5
║  a65780139b48c557bab1df05ed29fa6e5d8943ba8a2e4bbe01c3ce56b64b425a4d7ad90d7985f7dbc296207992a683de6abf0c4e40c7d58ff296c307fb4ce7b5
║  fc2f02a9d2820fbae9a5bc1ea0e74325eda00b0ca8724ab3ca07035909576a43fb875c00247ac427458c9ec29343660253e736dedfa1b64ffb4b4b7286970125
║  36e752c06ddfc30efcbe7aaedc8f92f851ee323803a5bdb04a07869819675957eb20313d3bc20b5c68abeee9a867662c448b3259a2ed59d06047aa76ae613d4f
║  a106620ee3188b487b17f78c178ebb19ba0b2bebcc1ca5c6986e9d85257c2f1195e928c3b0b3865856c01509be378898970e9d1f9d9b96a6c5db7a89d4da51a6
║  b64b47d104ca02fa6607d0966ca4d0c229d3bb17911b5446770f0b2ac34349a34faa7bb78a4366c27f2861eb414d6956bd3c47cacdbdadbccf60a525f78d840b
║  ac9f763434f39172df5bb5044575cfa500ee9bf8099d3c4f0e26493c74defadd43a2b238c7ea1745a2ac733ef93269eb8b094437ecb89689eaeec104e634ff89
║  a58311a3ff29c62481e1069a0c5309d02edd0facebf266e7f6a3d0b425cac1d289051ed132c06c76953f4726702f6467e8398d820db21b8796cd66bc7a2ad2ab
║  0f9c63af879ac9ffe6fc557454c1228df6b7289ee9f456bf62629d4e6fa137bfa80abe26ed391d3c032cb68b6f5808f6053455322b8c308dc188d8413d55f7c1
║  8d6128fb0d4b69cd41a6dc9c6ac62cb7d0788e7d23ad97b0c46d7d7dcba38e7c863d147672cfd041155486e7212c3fa97e142d4cd71748d858aab08916cc6f1d
║  e2dba4f6b563ffc566b0cd094682155bf91403163b3a82b00d5d96316688fc2d7adc79fc238d592b3c6a1d14d39806811a18a03c208625f667653110d86524e0
║  22d4373381042f05d27c54a54196d87cb314c74807551e6cc566283a490ea64cca3ee8a36b9979088564d95626ef0e0df10f08742c37e848a32b400bee187ad4
║  77e4f50c12951959bc5c6d1956c4b0219fe80353362dcf9f60e7bdd02e60a2a6e28851158f5c46e0646ab8400ea860cb34c9a49635c8e76a7ae1a31ed4722b4b
║  0fd30d82ddb8820e106ec795e8fde1be46a79c51794f37804c6d468467cf2d793e003d7a1fd19acd54d94d0c0b03291fd4801e74c489dd75815cbbab67fcb10b
║  32089d6d0dc8017bd4590748f680c3d67db3c8c13db8994dfa1f61df04de6a720bdea979c4dc477737d61cd17a8a7490a697863432a9da80823670426f2e23ac
║  caaf28ef8bfe9d04186668043fce6dce31b566fba079fdf834794725256b5f276c44c7194de3357b2fe7ae1b99265df0826f54577a8781301ed3641b924bd9a4
║  5f1b2ec41d3c4f3c60a018eb045b93ea79645d9dfe0d14e641676f36f537374dd588ad3b887819252f15c6bbf633c465c9a68e789318a53e70d3eed30bc88da7
║  3a36f6bab643e646fd7d2be329f288f900c77e3b1f527dacac242c7bf0ccf90521ce6a1b8e82575f1cc86ea14a8510cfe28480ab703e2b095fef64298b126010
║  9787fa316667c6b06040d7b8a994897d0689bbc7326f85de76deb2047f916d8a71e37126a9f6a7b0940615e6fa3d83c1bbd7c9943bc447d52763ae9660293f60
║  275ed86c38f3f1a1db047ad69c6010034362663406c2758b15ddcdf3823d6a427df558dfd9d05fce9e668d060b59d82076e6b0c2d278f456590746d176db1443
║  49eea7852ecdbbcb6ab5d912f5fd75f03fb236e774afc399b3fa93a603d24f14d7f8a24bb8b5dafca067923689e951673d1c9437774198f6757dc27276b33cbf
║  5f469d843fdccb4f303131ba6807dfc31d60338055481d1393a0c9c5affd2fe68664d068d1722465818267bfcd8ee75fe2813e61c11ad1c2f96b77c9c1e13282
║  b7565db7c4a7ef4acfff63a18975052273042bb9352b664b3894f630407094f9ce68781b9b34c553e50184b9ed79997492f9ed35eebd59626aef9f36e957354e
║  65d0b0e8bdd8dee6b68762793165b5a59f9d98883667365e10cdee91c7d664bdbe7903fe4598dd1cb90a2520973ccd7eb8a57593cdb3b8e1eef070aed6745ae6
║  60b976f2e764f393a84f0f8335861a468d1b236f9dc0be0c9f3b8c91673d6ae72126a5282971c8fabfa656869550d8f02657ae58e0a9ec606914d2adf6257298
║  ba34974fa73c59a8f51c89e1bd5ab3f35620569f89b3a48d5de97fa997788bdff404ab703019e7205b7ccac56d66235de06abd96e7917ce68a44564a31fce49c
║  ed8ada7d5cea17290baac0d4bc122de3a960b36ceae0be070c3c52c47ee57c187fb4cef2230e16728b0b5e188957ebb9765af8a294b8e9621be7f10c383cc1f6
║  dc40b22307384da6f77eef668009698d4c32de8d5a1f08b5ccf051a23c7e1c95c6b0be8eab4c2462bc66057cfa2e219f39e71475896bf82b64bf6d7b8443bc61
║  22bfd1d1d6d5f90c8a2e58f6bbb8c430f86bf011b93066986181dcfc1d9b364b1d105571f9b4094d2ce88c6e60d93196197bb0daf9cb5205cb98e0ebdc0e3e58
║  3d671469259cbe20f21f0b2ed55491fbb0be95704171ab969f8847dae4ad31bd4701a62af8b1e6cc1f5b6d0ca5ea60000b3ec96b80e70ed6411025b9b3ed763b
║  19dd701b272bcfd48da273e5bbadc3d941ce843c6e09675b09d5a55ed5287901be700bd34962161a68e120b0978646a30217bfd30956b71b1a9e17d72905cfe1
║  9cf08128c691a713c7ee14d9cf69722dd82415c6d52d9db2cad1f02bf08b149e1673d7890844023409132501c209a21fca3f1e7997d02e3ead460ce8d60576c5
║  5f82fa3b92176cf289921c2a2ff755dfcc918787fd9b5522ca9c716f9ceec926c071ab65e9332060daa31a4348661389df7f5a3df90dff488ddaca63927c9a6e
║  3e39e9c2f9f87067577f7676ab814a0454c072ae4d3d13d515d72b63cf6a2bcbd828926c1d0a54428110fb8c439811753eb4300e16c199dffbec8e4fbef1337f
║  02134b5d8da8e7181c395c6f7288568ab2f0f2f9fa011d2c515e6c73c0c9424477bfdc0b3a4379f9183e4fafec4f63cbddf70000000000000000000000000000
║  0000000000000000000000070e151e23282d32
╚═══ 1 ═══╝
*)
