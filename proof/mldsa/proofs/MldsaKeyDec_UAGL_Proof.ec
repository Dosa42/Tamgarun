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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  98bcef7d860e203431020e5dc8c68398fb302ae4d468f99d9bb84f89e28332a805aa7e467452f76300305d03ac9cc9134518f9a8cafcbb7755a1d29080837e09
║
║  de7e4e1940f6e30de5bfed67ba7f1838bbca7ffd2e8a09864abb7378460ecfea385b3c12df738a4f24b5cf86ea89577f14194f8026466e1d38452dcf7e8fe05e
║  e901ab5dd60f30454165519c33d6f8166c4a0f68b8884ba9e7e1f45dcf27898be89f7bc9f4b8f14459052cde3b66442933434080f10210d1ea47c749ce55c9bb
║  9081ee0ca3d77a14e2ad02c496b9ee05ed4a304bc8bc8bb90df38f69a048c751111f19dad26bc1b206cf14e0c1c98f8728730812ac896f7ccb34f737deb3711f
║  e92ac1dc79bbf8a52eb2e69f73210a64893fff0a7a66fa23da9521d5e18efcfa0ccdca0fd93977d7c8f27d0bd50268a456230eea36febfb5bb225af0b623de57
║  650f3251ca34b59fbc3b077e72626e5489566d2c74ce52fc2f475c908503d58273de294894237168a78f81e30f49c18a7bbe6380df3d24bc65bd50cf7fba80b9
║  15a4678bc72cc5d450025cc6bcf66d3539464021bdf40c1699250c8bc5fc7bcf810f3610a4deb2485a4ad7c3a7c31a6fa3a1b1147a9f522a175b33ab0a2d6f34
║  62a64b03099a4bce3c4c34106c7cac6cd2b76121458ed5531ec57731bc41872e0a42194235ffa307c7327101792874dd72109cec56f6c8cb166287bcbe9b17eb
║  df81f7a6b72d8875be4a04b38f7099c7bbb14696b133e4caab88e884df67198d12f02c9473d3b56060e143980f6f2b4e59f3e88e6d09e164c602af638ebdb7d7
║  e6649762ced1262b4ddddfd417086b26b748c678cbf7bc8d5d81dca57060abdb729908e530be33ed8de34facec86ffca7843c3637254d495998e0f9517d6db8a
║  c90615b2455d36f7dfb5e3bf60315b1d9622d0d04a003e1a8ef73ff092d6fbf6c548c7f4e0b54cfbceb8ff2e8abefc3b739ad4d173ad4c34b71b6f21d385770c
║  2df3a62fe2e4c7f15202fd72e9bac70f896c7b1cbd1c665a3741e320bf844f3948f95f4d69db831c3d89d72dfcd66d2eeaa205535b839d53456637e3f3cff3dc
║  a4a00514456c299d833b38ee966fe930ca6a3b45192bea9b750930155c1c59ce62bb0a9bc6e0fa2a5d48321cfdc70dd97b7b561a380164c381d56e3e26373f44
║  f5f7c851206853fe40b384e9c73d8b3630dd69294667767549e6e1763f92114df61af4e804607ebc51e0611e4610f76578e74d52ecd7410e2538cb99866c4858
║  9160e9dad6939f7ae61568887d16f8bc37660dba2b7b197ac4bcaefb86b3f08574006946b57e34c76c9b9c268081f3d3edad4c1d79ad581bffa9e572cf96b3dd
║  259d2dd897fa194daa67b749151ac8d7eb171c3ad3821c4e97fdc48b6a70c79d4d539ea40d43734c34eeb1132ce808c1a6cf4b6b77ed41a2c7aba9805f8cda36
║  cd990f88fecf44fd3dbee6fadde8b4a73fc7f569241cc00cb5f70bf29a1c7cc7777bc0499d68674f3b1d5024920f152993d68cf1b2a0db294bbaf82631c09401
║  7a521e75216baaff9f30fa664d4435d7f1022300ffa8bf48b10cc9d6848d406eb3de813bad532789c35d5e404020d4f865e79d0a413e6b990ba9c610dfda0511
║  e0ed3eee5a0d71e767a8a084d08b4489434054cc02208b3fcc308b0a7bdd3da8023d745546ed615506de94be8ed7371c0bf51fab69a992fb85ed321571077915
║  a5ee14f52a446a0ba33fcee4653fcd7e3eeeb83915e7af55d74cf3b50e61cf07ce31a17e891eb24efcc412773fa371b971f7a76174cb1a98d99008001c9c4c5b
║  c7b632676db855a33ff858d2e77951f6985781f525da7af4513c860847c765c6f5bb628a74616a512af4c359e08511ee969c3222c86ad32e1176e8f1fdbec7ba
║  7dbdb555117897eaa398190d9034a570852fc860a2618ad1ca217f0613b99a896a4f1bd64fc286a8cb7ca1973dd9a5ee9dad9caa4a0849f8e5306a26c73dc941
║  8bc8aba2b88a15f1d4657dceab0ed422ade4680f71818f5a808b8d35cd4d4b57eb68d29c68f205c66027caef04cea795d5a1ec12b4cbb221236139468e7afaec
║  1e6a1d14ef125e1d1376a6da30c77453f440f9253566d4a4cfe9179224049677a73fb99cf187bf543f7ef01d630e682a749e227279a606c8e6e58191f570cf50
║  85beb80843cfbc8838c30c928387c6f3314f836f3badd4622e2fcb5e06ed53691093e1a3430f414ccfab77fde34a273c3fffeae5bac2bd288bc1bda1f6769634
║  da3d8cec0c8abab0a3e404380ca247b0968215ef135af611d14523e458fbe33188f0f68adaf46311dc939cbee2e99b86f660e890534b79789413ce4ff4c26c81
║  ec2585abeabd4d824b7ac8a2b6ff2032d22427f2a549afa21d68f0731a620c5ecd1cf61375033931528d82cc75bd61554a31385f9674069eceb43f26d76280cb
║  81158e5e51f5e772157f51f30aec21c159efa0a1dbc600f133f0c8da64c7088beeaf9d37fafbc3bfdbaff48939529fc6e2129e9e414818fdbd38420d27d7a5cc
║  0f745d58fde829f2e3799d44c0250df0863d6a101a5bad7611338475b2860b17b59f40115a62a34ba9f66fdc49523453a5f07ee20be3ab5b6cd99643323397bb
║  b12b6fa20dc4970d2077b42433d35b6b634bba3f874372536dd1543e0e5fd82c7483a6257fc9e7e05f56036c9c2e94b2d5a43dad402f6b2b64c6367a2bc04d92
║  3a47516c02120e7f6035d34eefc340465c9f4b507c34d7ced1820bbc4c15a8842cbb9f7879cb0e18b6d2601fa094b277780a380ba3e3e9b8fa14a614b2aabd92
║  a5e490d410af39a7dfeb3cad8d983e2d90d005cf2bef9303d1aeef6a34530e6c8efd73f02abea0bc1640405326c21bf73374e4e96fa1790a56b04be1ae6a2ebc
║  4e4e5d4119c55a06776553b34fc9342b620c4803662c021200cadfb1199b14a006303d8f74b66a7a3855f145bbddcf211ab4566b027136331c6a4f615b557afc
║  8c3a4c1caf2099999d23b81df88c68e4dc3301bd5320eb750a08e212b337cccafc50546035488e875c331c669cd852a204e62198e8cd26dbbec7bff2ec00a93f
║  3a5bdbe75742f1c447da8ba277aeadf1d9ae57aa0ced474248c7aa19702901ea160723aebda13f328a365e1414ba15b415f9af0fb3ac1aeddea4b1642ff9876f
║  cfbe2db87f909f842c144c37036fb43b2bd74d71c65d878f73231a09cc3c0e12ccdfaf2d7788bd6660ec4f593d5486e774e6bfdf6c2414c11a20758f9b064377
║  daa772f0cec9ce61df9f5a130da3caacd84ca836a15511662827bfbceaf001fc745106092d818a78f3c409ac16abe88b5d3c7016307649ca73043c325b363f78
║  7e69a5a15cb189f8869f31fc3cce55d446a78cfa4f9b86dc201a521d805ee4aad0ff168dd6f79f844c26e0e4f15038d05da11c41a978e96d61dde8da85aaf49c
║  39c91e5e679bdb5e453b2b768ca275b5ca3e01bdffac2a30713f8eec8c7fd80172930139cd8eabae4ebe49e8380e2c5bc936e69b941bb589147f70d9f09c0b3c
║  3e01380d1fc33116e3f9b3e5a639e7566d7ebafc3ad0cdcdd51c0ecde66188f472c65f6a58a8288c94d4d491d1131381d315200cd67a815082deb0963198cbb2
║  5b01481203c57507645e43a1388a4ed833cc8c05e304d9939a27787e8499bff22c40140f47af0e8afbc06107e1deb0661debcda6748620c015c8746fbc69b8e2
║  bb9cdddd2a40ce8a9ef935bae5e4f0da0affad515024318441580daf7d54fac805ae477934edee5cadb1eb01d2a15de834a78d22ed9acbee46e4e5dee3168cc1
║  5a04d6b4cc04b1bee4c2213afb1e258e20b50e05ff583bc5be663c88250ff35bf8fbbea95c8114988cb571ddc18cbc521b8c4977e46673fb6b9e0a41c1a7cf59
║  3ab28d0fecbddbf566c911ae8005dec1f51cd85ca06e90f3cc65694d3b4123224c8f507938755bc8bea5858bdf5cea9d97eb334207f096f516a1a017533522db
║  e91ffdb32147479c468d4a15401a0b5cd1da5439028b745354fec7318e281c5e7f1b48a4f9b44e820d2c1d54db4d5af366c3bdd59556754bf1cc69ff71e35b51
║  0b992fc2c0f883cc95ee8455a00c28f84b44db965c4dcb8457721273a8b4b7e2fb4cae79113be5cd43827b9c60bb144eba7f61235b5f1560cae0140d3dea2a93
║  18f7b069cd80b895b836c90c44dd337813d7c4a1f71f67774ea15f1508c5159614f955addb7f29d76fbaa32dfb3b301521be6cdb220b6c1eed71810bea337bd8
║  2deffe611ee3a230a776e857d383df4df3eb16b514d4c629e10e5d3ebb2a0879ab303234b5288c8d9957f3e5a56b9b328206e9fd24d742c94c9741964ccd1966
║  2496474ce92febdfabd625314cd6f01eeda4b70224db5020ff1f782847ec32c66de3b4e8a5d9bed6ca83303fb6be414ea94e65d53cd4cfedb42d917fd6b5e267
║  c1077f62b64c479d1304be03b1615cd87cefbef8793729c8e4bdbfcfbf7f387cc80d5d7e5698894c87d3f333f252bc4108e91260a538a02a140f0ebe75c247ee
║  9d8b1c0f42988c42a850804dd8b737dd2076f70ada01065c8277135d70f79ba0685490df4a2cc285db4156cfd3e8dc6b63d8bce997620e81bb4755260de55a76
║  8c75560b0ae7320f9f127911981dabad364b4eb0a273981dd969f980fb806f84b1598b8a476fd9d8d04d93d222f5d12a52f04be373d8dc4a1eef0fd6f59f607f
║  366327ebefbd86213b75d70260660d21a42b15dc181122b795f579ead6971c291a04da18d79f48643d9723fe19de612137350f6e8d630a36282e99a2b8e9410c
║  2b4f703d276d34662f99173eddb08eeecf9b91676c80ef0f9cca53c13c866679bbcc15cbb55fcd583f00009fec31c6ee64cd2a643c7efb3fc6b5103ca6ccea90
║  28e39db05610cff5ed0f1b7501cdd24e9efd87b899f17337ecb9b5113a9c95ed7cb77a6ab40679a9a4aab3b61e7c02ea9501763feb28685a318abef86c7fb856
║  399da4d383aec94e3e3a7a438ecde64ec0d234b9321a38b61c3300106d7a74241bb7b22121cc203192db9a2c07b09eb47105bd4fa462c2c15ce45315251bee45
║  18a0c23ec44098137571de530845c5a6a6c2440b6541368e03874e929fa26cc9b46caf844ed503ab471ae28e6a187fc808961d10d3ac9168d45618f869b673b7
║  c3bec4647c435b80ee00f1eadc825fbba63d24095a378f5fee27a0b8420571746c8ee9f2798bd6e572dbea62a8784fe0eda316f670d484c05169a9a6d709aab4
║  c7c8c7be929b5d6b00c5c83b6668b4e513ab6597e199e24b2a252f014adfcd6bc008557ee5e346282566111ded1aaf4d1a694e62d4fab7f1da5d73a389bf2339
║  87cd3ff7bb0c27b9c4756ae9dd5b208ceb8e06afcfb3b82d56637d50092a728dc8336b6417524b9f19cfe9cd46e80e010bc5cf86c93f76bce0a3dcd411f0fcc7
║  b7aeeeec674c63976251970845336fb01eb6846d90c031f75736e7013f51f2f664d055a40bcfd14282c207ecb1490470d048fa6456770a910cdb2991b522a25d
║  8ab55e9bef17f9d7db118bdea8fd32f69cfa730c61fbe4fbc09f705dac05b66a0edf47e943c7fc9053b20d655bba5646fb3214425699ea01d704a6383293e647
║  9b55491266149ea54ff8eefb87a9552934bd984a523a976647b433c2e83f4f56afad871098834749d410889ff4676c892727b0519ab91b322d28fde705e1b0bb
║  0e94df9b9dd6a32dfe6924950bd89ea35703fbffaf0c7779d9a4ad0762bb5b16894800c2e714df5ab3c4d442862c5c995945417eb95c51e409c08f7a3d8ee0f4
║  7221916eba89bfdd753048c20db84caabba46a69bfe7a7524fff649b7dd748f1f78b7a2de0767656b920ed7b430644de3b440b0ed5ca79ddcf4e4d74c38f1821
║  afdba4e13d071125bdf2eebbf43a41cc8d74b47128ed6027ba3c0fa62406b34b6e20e6a99b90ea1d76db7c965355838a548add162a5072d5942428506776a231
║  66afdd13bb2b314f808a538beddd6e14dfd51fd1f656472cf764973fc24bb3868ffb5b9cf8eb7467c6bddc764591e43caadefc1038c660b46a1d5985fd301bf5
║  407c015620453336b5b19f4335f85d1ae8dcc0e6e8dc440ba98145ddf437035f34f7fe5d7964f0c1cf0a2e0fa52d020d2d45fc681b70e920d9219a290110e29c
║  2d67f7f7390adeb573007ae1e2f92043dda4146fb88b9bcae95f25cca23c8e18bb4cca04ac9ab86b9ca97189195ffdd538e13d9ddbc80235a0b958352d6479a3
║  aa9253f190edcd9bb64fb142e71e9de9212fa8f70a53428964dfa9641f452e673d39afe99b7920fd942d738a00c0f2efc0efb977b09f822a7f4ecaf2c7838c1a
║  51676ee9499ac0c5a2fcf6b53a32bb0eb248972a6416db242c6f1a5dbadade16b5f7ce8d880e70d61dfbf34923a41c544bf009eb5026d4a766247ed6cf9be404
║  e350500fb4a853df4e82bf486efbd3ef7266f7924b49733ae052239fef30224fa9c8844c637c130aaea85614288585bf61288c28f486c025ddbb5440495379ef
║  034377819acfedf803232f6385c9cfdfe32189b9e0e3f21f233141445dce196fd0d4e0f8104649798e9cafb0b8cafe1da2ae5000000000000000000000000000
║  00000000000000000000000811171e242f3233
╚═══ 1 ═══╝
*)
