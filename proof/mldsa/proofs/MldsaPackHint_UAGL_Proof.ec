(*
UAGL ─ MldsaPackHint_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* pack_h of ML-DSA-87 (k = 8, omega = 75) and ML-DSA-65 (k = 6, omega = 55)
   against HintBitPack of FIPS 204.

   hw            number of ones in rows 0..i-1 and coefficients 0..j-1 of row i
   pack_h_*      the output is the byte string of hintBitPack, for a hint vector
                 with at most omega ones; memory frame, array bounds
   *_ll          termination                                                  *)
require import AllCore IntDiv List StdOrder StdBigop.
(*---*) import IntOrder Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
(*---*) import MLDSA87.KArray MLDSA65.KArray.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaPoly_UAGL_Proof.
require import MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Number of ones                                                             *)

op cntp (p : poly) (j : int) : int = count (fun t => p.[t] <> Zq.zero) (iota_ 0 j).

lemma cntpS p j : 0 <= j => cntp p (j + 1) = cntp p j + b2i (p.[j] <> Zq.zero).
proof. by move=> hj; rewrite /cntp iotaSr // -cats1 count_cat. qed.

lemma cntp0 p : cntp p 0 = 0.
proof. by rewrite /cntp iota0. qed.

lemma cntp_bnd p j n : 0 <= j => 0 <= n => 0 <= cntp p j <= cntp p (j + n).
proof.
move=> hj; have h0: 0 <= cntp p j by rewrite /cntp count_ge0.
elim: n => [// | n hn ih]; have ->: j + (n + 1) = (j + n) + 1 by ring.
by rewrite cntpS /#.
qed.

op hw (f : int -> poly) (i j : int) : int = vweight i f + cntp (f i) j.

lemma vweightS n f : 0 <= n => vweight (n + 1) f = vweight n f + weight (f n).
proof. by move=> hn; rewrite /vweight BIA.big_int_recr. qed.

lemma vweight0 f : vweight 0 f = 0.
proof. by rewrite /vweight BIA.big_geq. qed.

lemma vweight_bnd n m f : 0 <= n => 0 <= m => 0 <= vweight n f <= vweight (n + m) f.
proof.
move=> hn; have hw: forall p, 0 <= weight p by move=> p; rewrite /weight count_ge0.
have h0: 0 <= vweight n f.
+ by elim: n hn => [|n hn ih]; [rewrite vweight0 | rewrite vweightS // /#].
elim: m => [// | m hm ih]; have ->: n + (m + 1) = (n + m) + 1 by ring.
by rewrite vweightS /#.
qed.

lemma hw0 f i : hw f i 0 = vweight i f.
proof. by rewrite /hw cntp0. qed.

lemma hwE f i : 0 <= i => hw f i 256 = vweight (i + 1) f.
proof. by move=> hi; rewrite vweightS. qed.

lemma hwS f i j : 0 <= j => hw f i (j + 1) = hw f i j + b2i ((f i).[j] <> Zq.zero).
proof. by move=> hj; rewrite /hw cntpS //; ring. qed.

lemma hw_bnd f i j k : 0 <= i < k => 0 <= j <= 256 => 0 <= hw f i j <= vweight k f.
proof.
move=> hi hj; have h1 := cntp_bnd (f i) j (256 - j) _ _; 1,2: smt().
have h2 := vweight_bnd i 0 f _ _; 1,2: smt().
have h3 := vweight_bnd (i + 1) (k - (i + 1)) f _ _; 1,2: smt().
move: h3; rewrite vweightS 1:/# => h3; have e: weight (f i) = cntp (f i) 256 by done.
by rewrite /hw; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Words and memory                                                           *)

lemma one_neq0 : Zq.one <> Zq.zero.
proof. by rewrite -incoeff1 -incoeff0 -eq_incoeff. qed.

lemma nez_sext (w : W32.t) : 0 <= W32.to_sint w <= 1 =>
  u_nez (u_ldrsw (u_sext32 w)) <=> W32.to_sint w = 1.
proof.
move=> hw; rewrite ldrsw_sext /u_sext32 /u_nez; case: (W32.to_sint w = 1) => h.
+ rewrite h; have // : W64.of_int 1 <> W64.zero by apply (contraNneq false) => // /(congr1 W64.to_uint).
by have -> : W32.to_sint w = 0 by smt().
qed.

(* a nonzero coefficient is one                                               *)
lemma hbit m a p j : reps (coefs_at m a) p 0 1 => 0 <= j < 256 =>
     u_nez (u_ldrsw (u_sext32 (cf m a j))) = (p.[j] = Zq.one)
  /\ (p.[j] <> Zq.zero) = (p.[j] = Zq.one).
proof.
move=> [<- hb] hj; have := hb j hj; rewrite lifts_wpolyE // -!cf_coefs // => h.
rewrite nez_sext //; have [-> | ->] : W32.to_sint (cf m a j) = 0 \/ W32.to_sint (cf m a j) = 1 by smt().
+ by rewrite incoeff0 /=; smt(one_neq0).
by rewrite incoeff1 /=; smt(one_neq0).
qed.

lemma bytes_put m r N n w : 0 <= n < N => bytes (storeW8 m (r + n) w) r N = put (bytes m r N) n w.
proof.
move=> hn; apply (eq_from_nth witness); first by rewrite size_put /bytes !size_mkseq.
move=> i; rewrite {1}/bytes size_mkseq => hi; rewrite nth_put; first by rewrite /bytes size_mkseq /#.
by rewrite /bytes !nth_mkseq 1,2:/# /= bat_store (eq_sym n).
qed.

lemma nth_bytes m r N j : 0 <= j < N => nth witness (bytes m r N) j = bat m r j.
proof. by move=> hj; rewrite /bytes nth_mkseq. qed.

lemma trunc8_u (w : W64.t) : u_trunc8 w = W8.of_int (to_uint w).
proof. by rewrite /u_trunc8. qed.

lemma cadd (c : int) (x : W64.t) : 0 <= c < 1000 => to_uint x < 1000 =>
  to_uint (u_add (W64.of_int c) x) = c + to_uint x.
proof. by move=> hc hx; rewrite /u_add W64.to_uintD_small to_uint_small //; smt(W64.to_uint_cmp). qed.

lemma cf_frameN m0 m p n a j : frameN m0 m p n => disjN p n a 1024 => 0 <= j < 256 => cf m a j = cf m0 a j.
proof. by move=> hf hd hj; rewrite !cf_coefs // (coefs_frameN _ _ _ _ _ hf hd). qed.

(* ------------------------------------------------------------------------- *)
(* pack_h, ML-DSA-87                                                         *)

op rw87 (H : MLDSA87.PolyKVec.polykvec) (t : int) : poly = H.[t].

equiv pack_h_87 (_r _h : W64.t) (_m : global_mem_t) (_H : MLDSA87.PolyKVec.polykvec) :
  UMldsa87.f_pack_h ~ MLDSA87.HintPackUnpack.hintBitPack :
    v_r{1} = _r /\ v_h{1} = _h /\ Glob.mem{1} = _m /\ h{2} = _H /\ UGhost.safe{1} /\
    okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75
    ==>
    bytes Glob.mem{1} (to_uint _r) 83 = res{2} /\
    frameN _m Glob.mem{1} (to_uint _r) 83 /\ UGhost.safe{1}.
proof.
proc.
seq 9 3 : (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75 /\
           to_uint v_i{1} = i{2} /\ i{2} = 0 /\ to_uint v_k{1} = index{2} /\ index{2} = 0 /\
           bytes Glob.mem{1} (to_uint _r) 83 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 83).
+ wp; while{1} (v_r{1} = _r /\ to_uint _r + 83 <= 18446744073709551616 /\ UGhost.safe{1} /\
              0 <= to_uint v_i{1} <= 83 /\ frameN _m Glob.mem{1} (to_uint _r) 83 /\
              (forall j, 0 <= j < to_uint v_i{1} => bat Glob.mem{1} (to_uint _r) j = W8.zero))
             (83 - to_uint v_i{1}).
  - move=> &2 z; auto => /> &1 hr hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    rewrite uaddc 1,2:/# (adr8 _ _ 83 (to_uint v_i{1}) hr) 1,2:/#; split; last by smt().
    split; first by smt().
    split; first by smt().
    split; first by apply frameN_store8 => // /#.
    by move=> j hj0 hj1; rewrite bat_store; case: (j = to_uint v_i{1}) => [_ | ne]; [rewrite trunc8_u | apply hz; smt()].
  auto => /> &1 hs hv hr hd hp hw; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 83 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by apply eq_in_mkseq => j hj /=; apply hz; smt().
while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} <= 8 /\ to_uint v_k{1} = index{2} /\
       index{2} = vweight i{2} (rw87 _H) /\
       bytes Glob.mem{1} (to_uint _r) 83 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 83);
  last by auto => /> &1 hs hv hr hd hp hw ei ek hf; rewrite ei ek vweight0 ltc 1,2:/# ei.
wp; while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 8 /\ to_uint _r + 83 <= 18446744073709551616 /\ disjN (to_uint _r) 83 (to_uint _h) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 8 (rw87 _H) <= 75 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} < 8 /\ to_uint v_k{1} = index{2} /\
       v_poly_ptr{1} = u_leas _h v_i{1} 10 /\ to_uint v_j{1} = j{2} /\ 0 <= j{2} <= 256 /\
       index{2} = hw (rw87 _H) i{2} j{2} /\
       bytes Glob.mem{1} (to_uint _r) 83 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 83).
+ auto => /> &1 hs hv hr hd hp hw hi0 hi1 hj0 hj1 ek hf _ hj.
  have hi: 0 <= to_uint v_i{1} < 8 by smt().
  have hjj: 0 <= to_uint v_j{1} < 256 by smt().
  have [e1 o1] := leas_poly _h v_i{1} 8 hv hi _ => //.
  have [h1 h2] := hbit _ _ _ (to_uint v_j{1}) (hp _ hi) hjj.
  have eJ: to_uint (u_add v_j{1} W64.one) = to_uint v_j{1} + 1 by rewrite uaddc /#.
  have hB1 := hw_bnd (rw87 _H) (to_uint v_i{1}) (to_uint v_j{1} + 1) 8 hi _; 1: smt().
  have hB0 := hw_bnd (rw87 _H) (to_uint v_i{1}) (to_uint v_j{1}) 8 hi _; 1: smt().
  have hS := hwS (rw87 _H) (to_uint v_i{1}) (to_uint v_j{1}) hj0.
  rewrite addr32 // e1 -/(cf Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1}) (to_uint v_j{1})).
  rewrite (cf_frameN _ _ _ _ _ _ hf) 1:/# // h1 eJ ltc 1,2:/# eJ.
  move: hS; rewrite /= h2; case: (_H.[to_uint v_i{1}].[to_uint v_j{1}] = Zq.one) => hc hS; last first.
  + by rewrite /b2i /= in hS; smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite (adr8 _ _ 83 (to_uint v_k{1}) hr) 1,2:/# eK bytes_put 1:/# trunc8_u /=.
  have hf2: frameN _m (storeW8 Glob.mem{1} (to_uint _r + to_uint v_k{1}) (W8.of_int (to_uint v_j{1}))) (to_uint _r) 83.
  + by apply frameN_store8 => // /#.
  by smt().
auto => /> &1 hs hv hr hd hp hw hi0 _ ek hf _ hi; have {hi} hi: to_uint v_i{1} < 8 by exact hi.
rewrite hw0 ek ltc //=; move=> m s j k _ hj hs' _ hj0 hj1 ek' hf'.
have ej: to_uint j = 256 by smt().
have e5: to_uint (u_add (W64.of_int 75) v_i{1}) = 75 + to_uint v_i{1} by apply cadd; smt().
have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
have hK: vweight (to_uint v_i{1} + 1) (rw87 _H) = to_uint k by rewrite ek' ej hwE.
rewrite (adr8 _ _ 83 (75 + to_uint v_i{1}) hr) 1,2:/# e5 eI ltc 1,2:/# eI hK bytes_put 1:/# trunc8_u /=.
have hf2: frameN _m (storeW8 m (to_uint _r + (75 + to_uint v_i{1})) (W8.of_int (to_uint k))) (to_uint _r) 83.
+ by apply frameN_store8 => // /#.
by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* pack_h, ML-DSA-65                                                         *)

op rw65 (H : MLDSA65.PolyKVec.polykvec) (t : int) : poly = H.[t].

equiv pack_h_65 (_r _h : W64.t) (_m : global_mem_t) (_H : MLDSA65.PolyKVec.polykvec) :
  UMldsa65.f_mldsa65_pack_h ~ MLDSA65.HintPackUnpack.hintBitPack :
    v_r{1} = _r /\ v_h{1} = _h /\ Glob.mem{1} = _m /\ h{2} = _H /\ UGhost.safe{1} /\
    okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55
    ==>
    bytes Glob.mem{1} (to_uint _r) 61 = res{2} /\
    frameN _m Glob.mem{1} (to_uint _r) 61 /\ UGhost.safe{1}.
proof.
proc.
seq 9 3 : (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55 /\
           to_uint v_i{1} = i{2} /\ i{2} = 0 /\ to_uint v_k{1} = index{2} /\ index{2} = 0 /\
           bytes Glob.mem{1} (to_uint _r) 61 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 61).
+ wp; while{1} (v_r{1} = _r /\ to_uint _r + 61 <= 18446744073709551616 /\ UGhost.safe{1} /\
              0 <= to_uint v_i{1} <= 61 /\ frameN _m Glob.mem{1} (to_uint _r) 61 /\
              (forall j, 0 <= j < to_uint v_i{1} => bat Glob.mem{1} (to_uint _r) j = W8.zero))
             (61 - to_uint v_i{1}).
  - move=> &2 z; auto => /> &1 hr hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    rewrite uaddc 1,2:/# (adr8 _ _ 61 (to_uint v_i{1}) hr) 1,2:/#; split; last by smt().
    split; first by smt().
    split; first by smt().
    split; first by apply frameN_store8 => // /#.
    by move=> j hj0 hj1; rewrite bat_store; case: (j = to_uint v_i{1}) => [_ | ne]; [rewrite trunc8_u | apply hz; smt()].
  auto => /> &1 hs hv hr hd hp hw; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 61 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by apply eq_in_mkseq => j hj /=; apply hz; smt().
while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} <= 6 /\ to_uint v_k{1} = index{2} /\
       index{2} = vweight i{2} (rw65 _H) /\
       bytes Glob.mem{1} (to_uint _r) 61 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 61);
  last by auto => /> &1 hs hv hr hd hp hw ei ek hf; rewrite ei ek vweight0 ltc 1,2:/# ei.
wp; while (v_r{1} = _r /\ v_h{1} = _h /\ h{2} = _H /\ UGhost.safe{1} /\ okv _h 6 /\ to_uint _r + 61 <= 18446744073709551616 /\ disjN (to_uint _r) 61 (to_uint _h) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _h) j) _H.[j] 0 1) /\ vweight 6 (rw65 _H) <= 55 /\
       to_uint v_i{1} = i{2} /\ 0 <= i{2} < 6 /\ to_uint v_k{1} = index{2} /\
       v_poly_ptr{1} = u_leas _h v_i{1} 10 /\ to_uint v_j{1} = j{2} /\ 0 <= j{2} <= 256 /\
       index{2} = hw (rw65 _H) i{2} j{2} /\
       bytes Glob.mem{1} (to_uint _r) 61 = y{2} /\ frameN _m Glob.mem{1} (to_uint _r) 61).
+ auto => /> &1 hs hv hr hd hp hw hi0 hi1 hj0 hj1 ek hf _ hj.
  have hi: 0 <= to_uint v_i{1} < 6 by smt().
  have hjj: 0 <= to_uint v_j{1} < 256 by smt().
  have [e1 o1] := leas_poly _h v_i{1} 6 hv hi _ => //.
  have [h1 h2] := hbit _ _ _ (to_uint v_j{1}) (hp _ hi) hjj.
  have eJ: to_uint (u_add v_j{1} W64.one) = to_uint v_j{1} + 1 by rewrite uaddc /#.
  have hB1 := hw_bnd (rw65 _H) (to_uint v_i{1}) (to_uint v_j{1} + 1) 6 hi _; 1: smt().
  have hB0 := hw_bnd (rw65 _H) (to_uint v_i{1}) (to_uint v_j{1}) 6 hi _; 1: smt().
  have hS := hwS (rw65 _H) (to_uint v_i{1}) (to_uint v_j{1}) hj0.
  rewrite addr32 // e1 -/(cf Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1}) (to_uint v_j{1})).
  rewrite (cf_frameN _ _ _ _ _ _ hf) 1:/# // h1 eJ ltc 1,2:/# eJ.
  move: hS; rewrite /= h2; case: (_H.[to_uint v_i{1}].[to_uint v_j{1}] = Zq.one) => hc hS; last first.
  + by rewrite /b2i /= in hS; smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite (adr8 _ _ 61 (to_uint v_k{1}) hr) 1,2:/# eK bytes_put 1:/# trunc8_u /=.
  have hf2: frameN _m (storeW8 Glob.mem{1} (to_uint _r + to_uint v_k{1}) (W8.of_int (to_uint v_j{1}))) (to_uint _r) 61.
  + by apply frameN_store8 => // /#.
  by smt().
auto => /> &1 hs hv hr hd hp hw hi0 _ ek hf _ hi; have {hi} hi: to_uint v_i{1} < 6 by exact hi.
rewrite hw0 ek ltc //=; move=> m s j k _ hj hs' _ hj0 hj1 ek' hf'.
have ej: to_uint j = 256 by smt().
have e5: to_uint (u_add (W64.of_int 55) v_i{1}) = 55 + to_uint v_i{1} by apply cadd; smt().
have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
have hK: vweight (to_uint v_i{1} + 1) (rw65 _H) = to_uint k by rewrite ek' ej hwE.
rewrite (adr8 _ _ 61 (55 + to_uint v_i{1}) hr) 1,2:/# e5 eI ltc 1,2:/# eI hK bytes_put 1:/# trunc8_u /=.
have hf2: frameN _m (storeW8 m (to_uint _r + (55 + to_uint v_i{1})) (W8.of_int (to_uint k))) (to_uint _r) 61.
+ by apply frameN_store8 => // /#.
by smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Termination                                                                *)

lemma pack_h_87_ll : islossless UMldsa87.f_pack_h.
proof.
proc; while true (8 - to_sint v_i).
+ move=> z; wp; while true (256 - to_sint v_j).
  + by move=> z2; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  auto => /> &hr h; have [-> ?] := lt_step _ _ _ h => // j.
  by split; [rewrite /u_lt (sint_small 256) // /# | smt()].
wp; while true (83 - to_sint v_i).
+ by move=> z; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
by auto => /> i; split => [| _ j]; rewrite /u_lt sint_small // /#.
qed.

lemma hintBitPack_87_ll : islossless MLDSA87.HintPackUnpack.hintBitPack.
proof.
proc; while true (MLDSA87.kvec - i).
+ move=> z; wp; while true (256 - j); first by move=> z2; auto => /> /#.
  by auto => /> /#.
by auto => /> /#.
qed.

lemma pack_h_65_ll : islossless UMldsa65.f_mldsa65_pack_h.
proof.
proc; while true (6 - to_sint v_i).
+ move=> z; wp; while true (256 - to_sint v_j).
  + by move=> z2; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  auto => /> &hr h; have [-> ?] := lt_step _ _ _ h => // j.
  by split; [rewrite /u_lt (sint_small 256) // /# | smt()].
wp; while true (61 - to_sint v_i).
+ by move=> z; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
by auto => /> i; split => [| _ j]; rewrite /u_lt sint_small // /#.
qed.

lemma hintBitPack_65_ll : islossless MLDSA65.HintPackUnpack.hintBitPack.
proof.
proc; while true (MLDSA65.kvec - i).
+ move=> z; wp; while true (256 - j); first by move=> z2; auto => /> /#.
  by auto => /> /#.
by auto => /> /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaPackHint_UAGL_Proof.ec ◇
║  kapsam ─ 17937 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c1d90719435a29aafbefb265519b28fae2814ccf15ec087dad7ab12b7d7dae93c2019d990a18687b7297ca82ccc035f2eb893a3655dfea97e54bfbb5b47fdd02
║
║  344ec47630db5bfc2fc9d20d92faa0ea8bcca2205e7259e00e5fdc61b82cf442af8935c8db498a7e04cab3346ff253a937b632de876335dea38c492e5cd5e30a
║  3aa0ad143efa5b282f1a4541bb66153513f26186e53b4672463d332bfb42a61a930aed366370a223cfd18dc377f1ae15da00b828ff75be575212e43b22a3d01d
║  ff020aab2185c5b8c37e17bb4e32748813ddcbb0bb0097c0a5edb501fe3fca41f2a4655922142d692a29db4b403a448aea01b0bf5e50555afef6ad4fa65e162d
║  7a523774e08981250d3a71856bead85dee4b50a1a20cdc0d1f70b221885ffc61cdff20a00c41f8f8d818fcee77a758622b3f44c91f1f8ea1a6fb025fd0d1869d
║  cb54bc4870f7c418c74d3ace99394a56633e8c4abb1d06eb4c0b7e9c52f1955bfce3cb2016bf8d60f1f7f73e7b007495b87fce5eeccfc13622400a864f2c368a
║  3c4781645bed017aac28e1e157cb83d5fbdbed7e3d56ce3ba5c7d11d409dfad39facdb5ea05b71059b72ee65488adf6f79d56f039fc5ed14cdb7337cb958e982
║  d2eef106981e41ab7715848fed14910fb3603f3f966da4b4f7e5c5737ec90a79208568e374d716fb34170b08f4c0296962bb8c3166e60457f4d28c5a37c71d0c
║  5efe86775ccdd5af449417d73f58149aa7bbea315d19c2c4dcbfe96fb3cbe58abb60121c5420c69a1082673f5aaf80955fa93aa61bf2090d2a69785eb2825c97
║  e3f4fde2d0c4fd34104549d8bbb9cb27e484cb4b57ac4aa100b977fa7f49d5cc17ef04ae9692851813cf6b8999d7a7b561124b0bc30ffcb9f6f6c42c0c33c8cf
║  68d5228497d0bb90d9501fc81d81df377e7d970269256dd6eab13cc057ee6d8df6f46597004d11c940de9960705db67f58f4b6de87031bd4be12bfcf78549f9e
║  fe0f0d2c13d0d49e3a053a1fa4cc45b7e2bcce929c7c2189fb097829d3d95723919e9aa26a54696f5e39e5113dcfb5b11332243ab8a5880d0c17982ab5517ed0
║  27460e6fdabe8e259d2617261789df667eefa39ace0ca4de055a9fef014987a2c049be6cecf2754e9ce7fdd52d3fabd29fac6417ef01cf9635d08eabe4e8c666
║  2718caa5090770a13b02385d28e10cde9f3a7900b6f8edcfb86ced1edae9ed35391c347d114e475021095c30db6787fa0687e5e65981006e1fa3a0a649c843d6
║  ae25f3c50ed4b6d172a79d97da99db31ccc2e0fe7e0d8d13e6a4ec634bbe894f6daf0217a30464a93571bb03347a250d400ae4dd4d1160369bcf40591d483e86
║  d9b4405c403b642dc7738b2da09216de8bf727228a358581e6bf52506164e14984658114529b31b27e3dd291907ad116096d4a5c935f238bb645300d7309f1cd
║  7372dfea6ec3d2d5b926a78f223fbc76de936e27ed88a9cdcf3dbaff6c566a8d6272f17c554a47a04090c207833320adc7afed1cf09ddc2a9f70b4ef1b4834cc
║  daff5226b85e797587c63a954e21be2dd52b2892d78dcf1ac5dead898362c588094b0f9f40e6e4bb1b020ad253db881ee272b0528c48182c1c36db30f8b77c2c
║  268051a3c91347e7385793df1b42fa71010a33983e71c2239eac3ce647193d0f53cccfc01330aaf658c86b1093995b3449b0c622116c50ba233a795db831f39e
║  c29a739d1db4cb4e2b420367363bc4dbb5aa70ad26cf79dfafa35420ce3565d8b1b10c947727085585e420daf0df040a06df9ee26113d33a537fee183cbdbb6b
║  29573a07466b77e2f9e35ff72aed38bd68f2c9a1d883395a290d18e989936a6618cec4282ed07b66c978e87b3652d221050fea3760ec0d0374c158f42fe8120e
║  48bc3bae8b12b831afe4630b70fe1446a1b2d554f396c84cfe5d192cadbfb4c6a6e86a5ef8df1cdd168c3aca510b94d50f17c652c6d7a2f21c1aae7414acdcc0
║  0c5472914252dd8b6d69069e0942cb8c706824e501340e7beb4127e1f2298d9a8fb9ddb09a859c4fcd2efd683589b63a48bf70870e565c863f0b8695c75c80cb
║  509053affb533b8eb966c92be083025f1c001cb8a7a6034bf4514bf55f9a794b1a21c0816cf9566aa6e462b67dd730b423bc432a0f477e42e88f5fdc6cc8b116
║  90d6382bd2dc20af24b30574a324a90406cc3b0f2292054c17647ce8da741fd06b0b19f4eac46c96b22bcf212db9dba59e9c3dea66d48f91eef641e37ae7eeb7
║  384b51f6d9de8b7d1000f40e7f90511d62748fc0df15abead29c9c4012fc92b09faaa340ff6ebac7347c0eb937db0dda777fdd35d63f056569433618c10dc6ba
║  4104f2908dd739c5f6a2d7e2ba4a3543e3db71c7450617b855a16b842992f6b1d1862f06074480ad3883eb12c7b9c87e19adf1435439db888b622803bc902b56
║  32586b404ac031f5c442f0f1f7d996113fb5e976777c6fb3419370a9f9013f80439e9d53912ea7cc336fd028baee5210fb15705117540ae60c4121525f530cd6
║  8e90971b14b5084cc3e352e2df75d1ac3c932db826df2f8b72c69130e38a50dd4b0396bbbb0ee7e1ddf9ea5d8196572fc3eedeae55115162e2b78b399cd5e7aa
║  6db98e08bb0744766c6fe1455fb3544669cf008ae0e2990483fab235d6cccdca2fea6b0a246e1ef42a2a50839d99700a5b5d1f47e17f646afeba22f4f2004528
║  bfba2bb016accf50e159b10436ed7f6fe1407bfc9440a75fa4d04ecd0b8ed42a6749dc30e7419241241980eebb3dce93acb7c4352f76fd805a1ec69e3ce34836
║  cc1e1e16dde47937e262a5437fe54b78c997b24016e72b90033a17fd24afb206db8246fcfb1079b655cd19fa07b2c2914ebfc843d67e8459ab1a4bfad27af965
║  00d7a909c126b8484e202084fc82d4d18c99f37a3a746dd7d801eeaa3838b8cac0462b36259b1d0a7c5876b474d280b5ffdb5e7191954f464363b67f73b595fd
║  847518941046faf802378740e6dfbe4512245964fca75e5234450df3885c44fc3e2c615c6f739fa1b1e85ee39b145f8ef0113932e97ce8f7a763bd161bc5c279
║  6fe1e8d7571a6056b943e5d1193345d95853c162a8a3a3b9723509e8314c562c87bc87c5e344253bf7fa81097fded0027eec204432d00d9eb7b97908fd0316c8
║  699a2b4986b4edff461392b1125f3ce3591ed1e0509c31dcc709d3c17b66e45a2471e5a9154105576638bb28ed14334eeb49a20d0a1a9958bdbee34c0db32960
║  0cba3872935637f772df2c58d01dd0005b07165b42c589adb4c87ed26f8a1740171e6360ce9586da9c00bd7a98c87644e36d66fbff383ee83e07bc6d6518ad34
║  1b618f983005c6cabbd65fa5ecf475b5351ed79047bb4a73eeeac99e38fea8c3729aa64ebfb82d73786f20c5e18a936f43ecb1d4363928bc68b9bee477afbd42
║  53b1a0fca41938dafe918cc139ee3d2323c03105c3f28a92c689944022f350293a7bce8a408c9b1413e1f7441a7a835a3748ba90ab23779c2135584a96d19445
║  e791bb6fd8b7979f06704b15cfcb631f813a67603e2b670844164199323d38df899a968c33aef051fa9e048acccc40af39fac653b3e82fcbb52d874e587ae980
║  611cbc1acba25f74ea4dadc9145e81e2816069fb044576c37bce3fd341461e52efd1e261cec6b69e0924de9361cd01344d6858735ba7db4e0e046c7375b96ebf
║  2a65f592c8e61eec6b815b640f1adc584530be1fcfa7c536680aedf52d12dd9e9c9d535c1c234167a0c013f8237244f2bd90eb25c198bf59912ef1ced2d31de0
║  1cb01da35f66a0bfc3719c22f4db43ec1f115e02fb3b605d3ec0239a11617bb8568298625d5187e16b579793875c699e78c6cd18a7f49ed8f1ecf24d2c22c404
║  5a83eafe0469db04b2ca1b3fc04b406355a58a8010ddb4f05f17348e7b3caa4383fdd8c1cc74ef07414987013267077e1a61a7e5351daeedb365472ce4bb2051
║  19b9e54703a2b5748dcbbb34d7dfce31cf7157df020b13ebd0fee97019958f53e76fdad9050d597048deb9901171dd3fdacaa357ccb88dba0bc45436252cec7e
║  5eb19d1bd76a8e4a9565ee876ce9b4c1433ee7bc8ce88d7fa6cd682c68502be2d080d1042f0962bb64427e8762d608e2d81e9fa24d273b86812c448756800f27
║  e93d475edb39ff908dc29d0fc0b4153baabe9ee1d66c19b18f1161cb4c2aed0340aa5f6e2a590284b68f4b0e53137fefd623a43c13bb26377bad112cc841d06b
║  ed1ca8014c7161b3c49abfc9cf4e92f7c6fa014e087a0de7f7d62eddaed859269d1cf7a6b2354425c976dadd8026476a97429bdbe7ef3cd25e33c1c202b621ba
║  1f8c18bea89b45a6a12ebd94ab53343d70ce1ad728525630d4efc173e1d8992fcb1d2683aec14ccb7e6ff591ef225140709a9122b4976a58799282288da6919b
║  3e3a878d392a0b6951a297f6a48f1015acdded5b7c9219232d60d4bb0e2e99050ad6de2dee544c383123a9e233dde53e025dffa783f91ad2b8636814879e088c
║  1687626d3812e7fcd6aaf0617c96c92f473188b7273116b8af86d6b56b33d7375ca42dfb9db2291bc556b5ae96ad93a74c847285f0e2cc3f89dd2d13030c2059
║  b3495be3f1be00f787a93e1b9bdfa4f5de095e53329bd45c3b3a7313b0fcd5de072c555a91f91eafa6842c42c868d9345a40ab89ce64072892232d3cae9d137f
║  edf563c32ad6433d84c23c16c21d78acf6c59c8805b3c7bf1b4b0aa1be397cdf44b2df29a99ad1048ffcec473eb137c067c7ddbc9d94dd561ceba4ffddf62e68
║  8d023dfb37344ca22681be7277c004ad54902612b5567821bef33f1d70dcb31bfbfa6752fd5faa995c61ab02227847f2762052787fdd5eaee1b502484a89fad6
║  ad513a0460e68ebe6ae3c22e7ecc5ad3735b9441577b81e8ac4ec15c21592c09c9a62183c059e201de048996f2558d3e58a32182b561909c792a66325e3abfba
║  f5bac9deaca8ef86e3aa6ca0be34107bc613e2d3fe127ed8ab9ca5fda8fef59236591ddc89266590157f35f52d494e21153c504f7e16fbb6c1312efdbe30c27e
║  9869dab70bfb48bac108aa2aee4ade21edfa2af949764249b3cf08e39c67b88d0c9c3792b025e79706d22cbe31fd1edcc9c0d7422723b2c1d5dfb014b441d2fe
║  a70054f6723c635ffe35f2dd6ec1211af6a45fae60d0a42fd29392470904215395bdbd7d1da42c4b301e9f741974a3d09d4732d04fa01898d13091a516ad6a04
║  33c974b2c7ea1ad0d38299d2749484340871d302b114fc9f0760cf57489183edb6e6011d62c7eafac6e59c7cef2be974985534374f33b3b6d87fb17b8262211a
║  fd65001b8bc197ddc8b057d08f0d8f116a60ea1e4ef034711ff5cbb6b62ff120ab92f355db6b6f0f5337fdbad8b31ca146c0bde25f59f60d86e38cfe1360c8cb
║  bce442abdc02c0eebff8dc5884cbe405743358bc2b00da32625e309b2c17afa23eeb630d011fa93f727ad6c96932f75be1eb62d16dc0ed9874c3da2393659794
║  1420067eeb9c299beb0646ace7ce4297ec27f3f917449181925be90b1912573b9156b2f08ea993e6d457e64cd1b3cf0d1a920ec838ab1c85c5cfa8573c8071a8
║  7d8e23766defc5a524bf2f887a7d97294f8a72a01d26235f6abb7e8817df766fa367b0f453c14bbdfa687d9517e0b5256e7df35610e8fd4d3c9bf1773d556e92
║  088e5a51d8d3903595719d474f31b4307579cd8b4e8526516a1d2d950e7f370b20f31cbafab48e00b5e42d1622cefb6fe9e0ea6b7f07d521d7aa8c36c988f23c
║  d6cc944b609d746cbee0507e25049f61885e69e9cf428a63546cd08bf83c5886cd4b3cd151927862dd0db635d78d7176e589bff5958656db6105bd221a3d1384
║  4377ca7aec1363fbea921b84864444a3774882164813a89ad182dc1ebb4d09d06139a35d79e0cf398684fa93653a1e51fafe51545abf866b8777e1c370616974
║  4d69313091e5c6f4966953f85c27e267792ab6e103c3ae1551984e7dc9aec74328152e90c40ca4d68264b94232fbce3175a55bd9d309f0dfb15d7e4a9ae6f214
║  d69532543b41b831f07eeded343a034c0aaf43940f3aad730244b313952bb6b142dbbb3aba2b94009ea000cbd74b1d206019205e5f5d8e8290fd426bd61fbe18
║  71dd16bafad31694bffe31994d836900749e30b5e6e8f47416e9cbfbce8365a2b9f2f8a81ee0069182362bb2d3e4f7d4f7ead9079189c31e8dea8320c548f3d9
║  5c12bc72baa94a2a5c7cc4d94ccd6bfd4df18bced1059f2e8c8d88b9e455e71fc8a15083bfa525cef82c906916cf09214c1ce1b80d077eb9e3fe059165c511d0
║  a8a0c879051480a729151bb1d22d348a755b65c02e81c90bde9ec45736943baa5c814c3e95019b0b5fe5b3ece4cf9d0e6bdf99e92d9d7859c3ccc20660775815
║  e004d2c37ead6f969296c50ada62d9937e44a897e631f4e652a92adc15055e09d6d244df07cb4d268030b4178ca01f7762465c950af44fce670b71dffede51fa
║  07142b2e3c6f748f92a0ce088efb294bb6f31516212e64707e86c3c4465e7410667e8fa6b5306699de21434b8ca3d10000000000000000000000000000000000
║  00000000000000000000000b0e121c1f25292f
╚═══ 1 ═══╝
*)
