(* polyveck_pack_w1 of ML-DSA-87 (k = 8) and ML-DSA-65 (k = 6): the output is
   w1Encode of FIPS 204; memory frame, array bounds, termination.              *)
require import AllCore IntDiv List StdOrder StdBigop.
(*---*) import IntOrder Bigint.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
(*---*) import MLDSA87.KArray MLDSA65.KArray.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* n * k bytes as k blocks of n bytes                                         *)

lemma bytes_flat m r n k : 0 <= n => 0 <= k =>
  bytes m r (n * k) = flatten (mkseq (fun j => bytes m (r + n * j) n) k).
proof.
move=> hn; elim: k => [|k hk ih]; first by rewrite /bytes !mkseq0 flatten_nil.
rewrite mkseqS // -cats1 flatten_cat -ih flatten_cons flatten_nil cats0 /=.
have ->: n * (k + 1) = n * k + n by ring.
rewrite /bytes mkseq_add 1:/# 1:/#; congr; apply eq_in_mkseq => j hj /=.
by rewrite /bat; congr; ring.
qed.

lemma bytes_frame m m' p n r l : frameN m m' p n => disjN p n r l => bytes m' r l = bytes m r l.
proof. by move=> hf hd; apply eq_in_mkseq => j hj; rewrite /bat /loadW8 hf // /#. qed.

lemma frameN_sub m0 m m' p n q0 l : frameN m0 m p n => frameN m m' q0 l => p <= q0 => q0 + l <= p + n =>
  frameN m0 m' p n.
proof. by move=> h1 h2 ha hb x hx; rewrite h2 1:/# h1. qed.

(* blocks 0..n-1 of c bytes written                                           *)
op [opaque] blk (c N r : int) (F : int -> W8.t list) (m0 m : global_mem_t) (n : int) =
  frameN m0 m r N /\ forall j, 0 <= j < n => bytes m (r + c * j) c = F j.

lemma blk0 c N r F m0 : blk c N r F m0 m0 0.
proof. by rewrite /blk; split => // /#. qed.

lemma blkS c N r F m0 m m' n :
  blk c N r F m0 m n => 0 <= c => 0 <= n => c * n + c <= N => frameN m m' (r + c * n) c =>
  bytes m' (r + c * n) c = F n => blk c N r F m0 m' (n + 1).
proof.
rewrite /blk => -[hf h] hc hn hN hf' hF; split.
+ by apply (frameN_sub _ _ _ _ _ _ _ hf hf'); smt().
move=> j hj; case: (j = n) => [->> // | ne].
have hjn: c * j + c <= c * n by smt(ler_wpmul2l).
by rewrite (bytes_frame _ _ _ _ _ _ hf') 1:/# h /#.
qed.

lemma blk_end c N r F m0 m n k : blk c N r F m0 m n => k <= n => 0 <= k => 0 <= c => N = c * k =>
  bytes m r N = flatten (mkseq F k) /\ frameN m0 m r N.
proof.
rewrite /blk => -[hf h] hn hk hc ->>; split; last by exact hf.
by rewrite bytes_flat //; congr; apply eq_in_mkseq => j hj /=; apply h; smt().
qed.

lemma blk_rd c N r F m0 m n v k i :
  blk c N r F m0 m n => disjN r N v (1024 * k) => 0 <= i < k => vec_at m v i = vec_at m0 v i.
proof. by rewrite /blk => -[hf _] hd hi; rewrite /vec_at (coefs_frameN _ _ _ _ _ hf) /#. qed.

lemma lea128 (r i : W64.t) k : to_uint r + 128 * k <= 18446744073709551616 => 0 <= to_uint i < k => k <= 8 =>
     to_uint (u_mul i (W64.of_int 128)) = 128 * to_uint i
  /\ to_uint (u_lea8 r (u_mul i (W64.of_int 128))) = to_uint r + 128 * to_uint i.
proof.
move=> hr hi hk; have h0 := W64.to_uint_cmp r.
have e: to_uint (u_mul i (W64.of_int 128)) = 128 * to_uint i.
+ by have := mulc 128 i _ _ _; [ | smt() | | rewrite /u_mul W64.WRingA.mulrC].
by split => //; rewrite /u_lea8 W64.to_uintD_small e /#.
qed.

hoare polyveck_pack_w1_87_h (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA87.PolyKVec.polykvec) :
  UMldsa87.f_polyveck_pack_w1 :
    v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 8 /\
    to_uint _r + 1024 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _w1) 8192 /\
    (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 1024
      = flatten (mkseq (fun j => MLDSA87.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params87.gamma2) - 1)) 8) /\
    frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_w1 = _w1 /\ okv _w1 8 /\
       to_uint _r + 1024 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _w1) 8192 /\
       (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe /\
       0 <= to_uint v_i <= 8 /\
       blk 128 1024 (to_uint _r) (fun j => MLDSA87.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params87.gamma2) - 1))
           _m Glob.mem (to_uint v_i)).
- wp; ecall (polyw1_pack_h (u_lea8 v_r (u_mul v_i (W64.of_int 128))) (u_leas v_w1 v_i 10) Glob.mem).
  auto => /> &hr hv hr hd hp hs hi0 hi1 hb; rewrite ltc 1,2:/# => hn.
  have hn2: 0 <= to_uint v_i{hr} < 8 by smt().
  have [e1 e2] := lea128 _r v_i{hr} 8 hr hn2 _ => //.
  have [e3 o3] := leas_poly _w1 v_i{hr} 8 hv hn2 _ => //.
  have hR: reps (coefs_at Glob.mem{hr} (to_uint _w1 + 1024 * to_uint v_i{hr})) _w.[to_uint v_i{hr}] 0 15.
  + by have := blk_rd _ _ _ _ _ _ _ _ 8 _ hb hd hn2; rewrite /vec_at => ->; apply (hp _ hn2).
  have [hV hE] := w1P_87 _ _ _ hR.
  rewrite e1 e2 e3; split; first by smt().
  move=> _ _ _ _ _ _ _ m' s' hw hf _; rewrite uaddc 1,2:/#; split; first by smt().
  by apply (blkS _ _ _ _ _ _ _ _ hb) => //; [smt() | rewrite hw hE].
auto => /> &hr hv hr hd hp hs; split; first by apply blk0.
move=> m s i hi _ hi0 hi1 h; have hn: 8 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
by have [e1 e2] := blk_end _ _ _ _ _ _ _ 8 h hn _ _ _.
qed.

lemma polyveck_pack_w1_87_ll : islossless UMldsa87.f_polyveck_pack_w1.
proof.
proc; while true (8 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
by move=> z; wp; call polyw1_pack_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

phoare polyveck_pack_w1_87 (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA87.PolyKVec.polykvec) :
  [ UMldsa87.f_polyveck_pack_w1 :
      v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 8 /\
      to_uint _r + 1024 <= 18446744073709551616 /\ disjN (to_uint _r) 1024 (to_uint _w1) 8192 /\
      (forall j, 0 <= j < 8 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 1024 = MLDSA87.BytesW1.to_list (MLDSA87.w1Encode _w) /\
      frameN _m Glob.mem (to_uint _r) 1024 /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_pack_w1_87_ll (polyveck_pack_w1_87_h _r _w1 _m _w) => // &hr _ mem safe.
split => // -[_ [h1 [h2 h3]]]; do! split => //.
rewrite /MLDSA87.w1Encode map_mkseq MLDSA87.BytesW1.of_listK; last by rewrite h1.
by have <-: size (bytes mem (to_uint _r) 1024) = 1024; [rewrite /bytes size_mkseq | rewrite h1].
qed.

hoare polyveck_pack_w1_65_h (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA65.PolyKVec.polykvec) :
  UMldsa65.f_mldsa65_polyveck_pack_w1 :
    v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 6 /\
    to_uint _r + 768 <= 18446744073709551616 /\ disjN (to_uint _r) 768 (to_uint _w1) 6144 /\
    (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
    ==>
    bytes Glob.mem (to_uint _r) 768
      = flatten (mkseq (fun j => MLDSA65.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params65.gamma2) - 1)) 6) /\
    frameN _m Glob.mem (to_uint _r) 768 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_w1 = _w1 /\ okv _w1 6 /\
       to_uint _r + 768 <= 18446744073709551616 /\ disjN (to_uint _r) 768 (to_uint _w1) 6144 /\
       (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe /\
       0 <= to_uint v_i <= 6 /\
       blk 128 768 (to_uint _r) (fun j => MLDSA65.SimpleBitPack _w.[j] ((q - 1) %/ (2 * Params65.gamma2) - 1))
           _m Glob.mem (to_uint v_i)).
- wp; ecall (polyw1_pack_65_h (u_lea8 v_r (u_mul v_i (W64.of_int 128))) (u_leas v_w1 v_i 10) Glob.mem).
  auto => /> &hr hv hr hd hp hs hi0 hi1 hb; rewrite ltc 1,2:/# => hn.
  have hn2: 0 <= to_uint v_i{hr} < 6 by smt().
  have [e1 e2] := lea128 _r v_i{hr} 6 hr hn2 _ => //.
  have [e3 o3] := leas_poly _w1 v_i{hr} 6 hv hn2 _ => //.
  have hR: reps (coefs_at Glob.mem{hr} (to_uint _w1 + 1024 * to_uint v_i{hr})) _w.[to_uint v_i{hr}] 0 15.
  + by have := blk_rd _ _ _ _ _ _ _ _ 6 _ hb hd hn2; rewrite /vec_at => ->; apply (hp _ hn2).
  have [hV hE] := w1P_65 _ _ _ hR.
  rewrite e1 e2 e3; split; first by smt().
  move=> _ _ _ _ _ _ _ m' s' hw hf _; rewrite uaddc 1,2:/#; split; first by smt().
  by apply (blkS _ _ _ _ _ _ _ _ hb) => //; [smt() | rewrite hw hE].
auto => /> &hr hv hr hd hp hs; split; first by apply blk0.
move=> m s i hi _ hi0 hi1 h; have hn: 6 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
by have [e1 e2] := blk_end _ _ _ _ _ _ _ 6 h hn _ _ _.
qed.

lemma polyveck_pack_w1_65_ll : islossless UMldsa65.f_mldsa65_polyveck_pack_w1.
proof.
proc; while true (6 - to_sint v_i); last by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
by move=> z; wp; call polyw1_pack_65_ll; auto => /> &hr h; have [-> h2] := lt_step _ _ _ h; smt().
qed.

phoare polyveck_pack_w1_65 (_r _w1 : W64.t) (_m : global_mem_t) (_w : MLDSA65.PolyKVec.polykvec) :
  [ UMldsa65.f_mldsa65_polyveck_pack_w1 :
      v_r = _r /\ v_w1 = _w1 /\ Glob.mem = _m /\ okv _w1 6 /\
      to_uint _r + 768 <= 18446744073709551616 /\ disjN (to_uint _r) 768 (to_uint _w1) 6144 /\
      (forall j, 0 <= j < 6 => reps (vec_at _m (to_uint _w1) j) _w.[j] 0 15) /\ UGhost.safe
      ==>
      bytes Glob.mem (to_uint _r) 768 = MLDSA65.BytesW1.to_list (MLDSA65.w1Encode _w) /\
      frameN _m Glob.mem (to_uint _r) 768 /\ UGhost.safe ] = 1%r.
proof.
conseq polyveck_pack_w1_65_ll (polyveck_pack_w1_65_h _r _w1 _m _w) => // &hr _ mem safe.
split => // -[_ [h1 [h2 h3]]]; do! split => //.
rewrite /MLDSA65.w1Encode map_mkseq MLDSA65.BytesW1.of_listK; last by rewrite h1.
by have <-: size (bytes mem (to_uint _r) 768) = 768; [rewrite /bytes size_mkseq | rewrite h1].
qed.
