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
