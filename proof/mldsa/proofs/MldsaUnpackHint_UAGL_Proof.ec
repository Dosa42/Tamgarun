(*
UAGL ─ MldsaUnpackHint_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* _vfy_unpack_h of ML-DSA-87 (k = 8, omega = 75) and ML-DSA-65 (k = 6,
   omega = 55) against HintBitUnpack of FIPS 204.

   rws           loop invariant: rows 0..i-1 of h represent a vector over R_q,
                 the other rows are zero, the memory outside h is unchanged
   unpack_h_*    the return value is 0 and h holds the vector of hintBitUnpack,
                 or the return value is -1 and hintBitUnpack fails; memory
                 frame, array bounds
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
require import MldsaPackHint_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Rows of the output of _vfy_unpack_h                                        *)

lemma vec_store m h i j t w k : 0 <= i < k => 0 <= j < k => 0 <= t < 256 =>
  vec_at (storeW32 m (h + 1024 * i + 4 * t) w) h j
  = if j = i then (vec_at m h j).[t <- w] else vec_at m h j.
proof.
move=> hi hj ht; have ->: h + 1024 * i + 4 * t = h + 4 * (256 * i + t) by ring.
case: (j = i) => [->> | ne]; apply Array256.tP => x hx; rewrite cf_vec // (cf_store m h h k) 1..3:/#.
+ by rewrite get_setE // cf_vec //=; case: (x = t) => [-> // | nx]; rewrite ifF /#.
by rewrite ifF 1:/# cf_vec.
qed.

lemma reps_set A p t : reps A p 0 1 => 0 <= t < 256 =>
  reps A.[t <- W32.of_int 1] p.[t <- Zq.one] 0 1.
proof.
move=> [<- hb] ht; have e1: W32.to_sint (W32.of_int 1) = 1 by rewrite sint32_of /smod32.
split; last by move=> i hi; rewrite get_setE //; case: (i = t) => _; [rewrite e1 | apply hb].
apply Array256.ext_eq => i hi; rewrite lifts_wpolyE // !get_setE //.
by case: (i = t) => _; [rewrite e1 incoeff1 | rewrite lifts_wpolyE].
qed.

lemma reps0 : reps (Array256.create W32.zero) (Array256.init (fun _ => Zq.zero)) 0 1.
proof.
have e0: W32.to_sint (W32.of_int 0) = 0 by rewrite sint32_of /smod32.
split; last by move=> i hi; rewrite createiE // e0.
by apply Array256.ext_eq => i hi; rewrite lifts_wpolyE // createiE // e0 initiE //= incoeff0.
qed.

(* rows 0..i-1 represent H, rows i..k-1 are zero                              *)
op [opaque] rws (k h : int) (H : int -> poly) (m0 m : global_mem_t) (i : int) =
     frameN m0 m h (1024 * k)
  /\ (forall j, 0 <= j < i => reps (vec_at m h j) (H j) 0 1)
  /\ (forall j, i <= j < k => vec_at m h j = Array256.create W32.zero).

lemma rws_rd k h H m0 m i s N x : rws k h H m0 m i => disjN h (1024 * k) s N => 0 <= x < N =>
  bat m s x = bat m0 s x.
proof. by rewrite /rws => -[hf _] hd hx; rewrite /bat /loadW8 hf // /#. qed.

(* row i starts as zero                                                       *)
lemma rws_new k h H H' m0 m i : rws k h H m0 m i => 0 <= i < k =>
  (forall j, 0 <= j < i => H' j = H j) => H' i = Array256.init (fun _ => Zq.zero) =>
  rws k h H' m0 m (i + 1).
proof.
rewrite /rws => -[hf [hr hz]] hi e e0; do! split => //; last by move=> j hj; apply hz; smt().
move=> j hj; case: (j = i) => [->> | ne]; first by rewrite hz 1:/# e0; apply reps0.
by rewrite e 1:/#; apply hr; smt().
qed.

(* one coefficient of row i set                                               *)
lemma rws_set k h H H' m0 m i t : rws k h H m0 m (i + 1) => 0 <= i < k => 0 <= t < 256 =>
  (forall j, 0 <= j < i => H' j = H j) => H' i = (H i).[t <- Zq.one] =>
  rws k h H' m0 (storeW32 m (h + 1024 * i + 4 * t) (W32.of_int 1)) (i + 1).
proof.
rewrite /rws => -[hf [hr hz]] hi ht e e1; do! split.
+ by move=> x hx; rewrite get_storeW32E hf // /#.
+ move=> j hj; rewrite (vec_store m h i j t _ k) 1,2,3:/#; case: (j = i) => [->> | ne].
  + by rewrite e1; apply reps_set => //; apply hr; smt().
  by rewrite e 1:/#; apply hr; smt().
by move=> j hj; rewrite (vec_store m h i j t _ k) 1,2,3:/# ifF 1:/#; apply hz.
qed.

lemma rws_end k h H m0 m i : rws k h H m0 m i => k <= i =>
  frameN m0 m h (1024 * k) /\ forall j, 0 <= j < k => reps (vec_at m h j) (H j) 0 1.
proof. by rewrite /rws => -[hf [hr _]] hi; split => // j hj; apply hr; smt(). qed.

lemma rws_fr k h H m0 m i : rws k h H m0 m i => frameN m0 m h (1024 * k).
proof. by rewrite /rws. qed.

(* the zeroing loop                                                           *)
lemma rws_z k h m0 m m' i : 0 <= i < k => frameN m0 m h (1024 * k) =>
  (forall j, 0 <= j < i => vec_at m h j = Array256.create W32.zero) =>
  frame32 m m' (h + 1024 * i) => coefs_at m' (h + 1024 * i) = Array256.create W32.zero =>
  frameN m0 m' h (1024 * k) /\ (forall j, 0 <= j < i + 1 => vec_at m' h j = Array256.create W32.zero).
proof.
move=> hi hf hz hf' h0; split; first by move=> x hx; rewrite hf' 1:/# hf.
move=> j hj; case: (j = i) => [->> // | ne]; rewrite -(hz j) 1:/# /vec_at.
by apply (coefs_frameN _ _ (h + 1024 * i) 1024) => // /#.
qed.

(* a source byte as a word                                                    *)
lemma zb_u (w : W8.t) : to_uint (u_zext8 w) = to_uint w /\ 0 <= to_uint w < 256.
proof. by have [-> h] := zext8_of w; rewrite to_uint_small //= /#. qed.

lemma zb_nez (w : W8.t) : u_nez (u_zext8 w) = (to_uint w <> 0).
proof.
have [e h] := zb_u w; rewrite /u_nez; case: (to_uint w = 0) => h0.
+ by have [-> _] := zext8_of w; rewrite h0.
have ne: u_zext8 w <> W64.zero by apply (contraNneq false) => // h1; move: e; rewrite h1 /= /#.
by rewrite ne.
qed.

lemma src_rd k h H m0 m i (s x : W64.t) N : rws k h H m0 m i => disjN h (1024 * k) (to_uint s) N =>
  to_uint s + N <= 18446744073709551616 => to_uint x < N =>
     to_uint (u_zext8 (loadW8 m (u_addr8 s x))) = to_uint (nth witness (bytes m0 (to_uint s) N) (to_uint x))
  /\ 0 <= to_uint (nth witness (bytes m0 (to_uint s) N) (to_uint x)) < 256.
proof.
move=> hw hd hs hx; have h0 := W64.to_uint_cmp x.
rewrite nth_bytes 1:/# (adr8 s x N (to_uint x)) 1..3:/#.
by rewrite -(rws_rd _ _ _ _ _ _ _ _ _ hw hd) 1:/#; apply zb_u.
qed.

phoare poly_zero_ph (_p : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_poly_zero : v_p = _p /\ okp _p /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _p) = Array256.create W32.zero /\
        frame32 _m Glob.mem (to_uint _p) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_zero_ll (poly_zero_h _p _m). qed.

phoare poly_zero_65_ph (_p : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_zero : v_p = _p /\ okp _p /\ Glob.mem = _m /\ UGhost.safe
    ==> coefs_at Glob.mem (to_uint _p) = Array256.create W32.zero /\
        frame32 _m Glob.mem (to_uint _p) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_zero_65 (poly_zero_ph _p _m) => /#. qed.

(* ------------------------------------------------------------------------- *)
(* _vfy_unpack_h, ML-DSA-87                                                  *)

equiv unpack_h_87 (_h _s : W64.t) (_m : global_mem_t) :
  UMldsa87.f__vfy_unpack_h ~ MLDSA87.HintPackUnpack.hintBitUnpack :
    v_h{1} = _h /\ v_src{1} = _s /\ Glob.mem{1} = _m /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\
    okv _h 8 /\ to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83
    ==>
    (res{2} = None => res{1} = W64.of_int (-1)) /\
    (res{2} <> None => res{1} = W64.zero /\
       forall j, 0 <= j < 8 => reps (vec_at Glob.mem{1} (to_uint _h) j) (oget res{2}).[j] 0 1) /\
    frameN _m Glob.mem{1} (to_uint _h) 8192 /\ UGhost.safe{1}.
proof.
proc.
seq 12 4 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
            error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ to_uint v_i{1} = i{2} /\ i{2} = 0 /\
            to_uint v_prev{1} = index{2} /\ index{2} = 0 /\
            rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} 0).
+ wp; while{1} (v_h{1} = _h /\ okv _h 8 /\ UGhost.safe{1} /\ 0 <= to_uint v_i{1} <= 8 /\
              frameN _m Glob.mem{1} (to_uint _h) 8192 /\
              (forall j, 0 <= j < to_uint v_i{1} => vec_at Glob.mem{1} (to_uint _h) j = Array256.create W32.zero))
             (8 - to_uint v_i{1}).
  - move=> &2 z; wp; ecall (poly_zero_ph (u_leas v_h v_i 10) Glob.mem).
    auto => /> &1 hv hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    have hi: 0 <= to_uint v_i{1} < 8 by smt().
    have [e1 o1] := leas_poly _h v_i{1} 8 hv hi _ => //.
    rewrite o1 e1 hn /= => m' s' h0 hf' _; rewrite uaddc 1,2:/#.
    by have [h1 h2] := rws_z 8 (to_uint _h) _ _ _ _ hi hf hz hf' h0; smt().
  auto => /> &1 hs hv hr hd; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 8 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by rewrite /rws; do! split => // /#.
seq 1 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
           error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 75 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
           frameN _m Glob.mem{1} (to_uint _h) 8192 /\
           (!error{2} => rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} 8)).
+ while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 75 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
         frameN _m Glob.mem{1} (to_uint _h) 8192 /\ 0 <= to_uint v_i{1} <= 8 /\ to_uint v_i{1} = i{2} /\
         (!error{2} => rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} i{2})); last first.
  + auto => /> &1 &2 hs hv hr hd _ _ e0 ep hw; have hf := rws_fr _ _ _ _ _ _ hw.
    rewrite e0 ep ltc 1,2:/# e0 /=; split; first by done.
    move=> m s d i pr rt hR ix _ hn _ _ _ _ _ _ hi0 hi1 hw' hd'.
    have hk: 8 <= to_uint i by move: hn; rewrite hd' /= -lezNgt.
    have ei: to_uint i = 8 by smt().
    by have := hw' hd'; rewrite ei.
  seq 2 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ 0 <= index{2} <= 75 /\ to_uint v_prev{1} = index{2} /\
         0 <= to_uint v_i{1} < 8 /\ to_uint v_i{1} = i{2} /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} (i{2} + 1) /\
         to_uint v_cur{1} = to_uint (nth witness y{2} (75 + i{2})) /\ to_uint v_cur{1} < 256).
  + auto => /> &1 &2 hs hv hr hd hr1 hx0 hx1 hp' hf hi0 hi1 hw' hd1 _ hi; have {hi} hi: to_uint v_i{1} < 8 by exact hi.
    have hw := hw' hd1; have ep := hp' hd1; have e5: to_uint (u_add (W64.of_int 75) v_i{1}) = 75 + to_uint v_i{1} by apply cadd; smt().
    rewrite e5 (adr8 _ _ 83 (75 + to_uint v_i{1}) hr) 1,2:/# nth_bytes 1:/#.
    have [-> hb] := zb_u (loadW8 Glob.mem{1} (to_uint _s + (75 + to_uint v_i{1}))).
    move: hb; rewrite -/(bat Glob.mem{1} (to_uint _s) (75 + to_uint v_i{1})) (rws_rd _ _ _ _ _ _ _ _ _ hw hd) 1:/# /= => -[_ ->].
    split; first by smt().
    split; first by exact ep.
    split => //; by apply (rws_new _ _ _ _ _ _ _ hw) => //; [move=> j hj; rewrite /rw87 MLDSA87.KArray.get_setE /# | rewrite /rw87 MLDSA87.KArray.get_setE].
  case (to_uint v_cur{1} < index{2}).
  + rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; rewrite ltv 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; left; move: hlt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb hlt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  case (75 < to_uint v_cur{1}).
  + rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
    rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; right; move: hgt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb _ hgt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
  rcondf{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt hgt; move: hlt hgt; rewrite ec /= => -> ->.
  wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (75 + i{2})) /\ to_uint v_cur{1} <= 75 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} <= to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 8 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} (i{2} + 1)); last first.
  + auto => /> &1 &2 hs hv hr hd hr1 hnd hp0 hp1 hi0 hi1 hw ec hb hlt hgt.
    have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 83) (MLDSA87.w_hint + to_uint v_i{1})) by exact ec.
    have kk: MLDSA87.kvec = 8 by done.
    rewrite -ec2 kk ltv 1,2:/#; split; first by smt().
    move=> m s d k rt hR _ hn _ _ _ hk0 hk1 hw'; have hf := rws_fr _ _ _ _ _ _ hw'.
    have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
    rewrite eI ltc 1,2:/# eI; split => hd'; last by smt().
    have ek: to_uint v_cur{1} = to_uint k by smt().
    by smt().
  case (_first{2} < index{2} /\ to_uint (nth witness y{2} index{2}) <= to_uint (nth witness y{2} (index{2} - 1))).
  + rcondt{2} 1; first by auto.
    rcondt{1} 3; first by auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 _; rewrite gtv 1,2:/#.
    rcondt{1} 5.
    + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; have e1 := subc1 v_k{1} _; 1: smt().
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
      by rewrite gev ?r1 ?r2 1,2:/# e1.
    rcondf{1} 7; first by auto.
    by auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; rewrite subc1 /#.
  rcondf{2} 1; first by auto.
  seq 3 0 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (75 + i{2})) /\ to_uint v_cur{1} <= 75 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} < to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 8 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} (i{2} + 1) /\ !b_done{1} /\
         to_uint v_idx{1} = to_uint (nth witness y{2} index{2}) /\ to_uint v_idx{1} < 256).
  + case (u_gt v_k{1} v_prev{1}).
    + rcondt{1} 3; first by auto.
      rcondf{1} 5.
      + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ hlt _ hc; rewrite gtv 1,2:/# => h1; have e1 := subc1 v_k{1} _; 1: smt().
        have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
        have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
        by rewrite gev ?r1 ?r2 1,2:/# e1; smt().
      auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc; rewrite gtv 1,2:/# => h1.
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      by rewrite r1 subc1 /#.
    rcondf{1} 3; first by auto.
    auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc _.
    have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
    by rewrite r1 /#.
  rcondt{1} 1; first by auto.
  auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd eix hix.
  have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 83) (MLDSA87.w_hint + to_uint v_i{1})) by exact ec.
  have hi: 0 <= to_uint v_i{1} < 8 by smt().
  have h0 := W64.to_uint_cmp v_idx{1}.
  have [e1 o1] := leas_poly _h v_i{1} 8 hv hi _ => //.
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite -ec2 addr32 1,2:/# e1 trunc_of eK ltv 1,2:/# eK -eix.
  have hw2: rws 8 (to_uint _h) (rw87 h{2}.[to_uint v_i{1} <- h{2}.[to_uint v_i{1}].[to_uint v_idx{1} <- Zq.one]]) _m
    (storeW32 Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1} + 4 * to_uint v_idx{1}) (W32.of_int 1)) (to_uint v_i{1} + 1).
  + apply (rws_set _ _ _ _ _ _ _ _ hw hi) => //; 1: smt().
    + by move=> j hj; rewrite /rw87 MLDSA87.KArray.get_setE /#.
    by rewrite /rw87 MLDSA87.KArray.get_setE.
  by smt().
case (error{2}).
+ rcondf{1} 1; first by auto => />.
  rcondf{2} 1; first by auto => />.
  by auto => /> /#.
rcondt{1} 1; first by auto => />.
wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 83 /\ UGhost.safe{1} /\ okv _h 8 /\
       to_uint _s + 83 <= 18446744073709551616 /\ disjN (to_uint _h) 8192 (to_uint _s) 83 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 75 /\ to_uint v_k{1} = index{2} /\
         frameN _m Glob.mem{1} (to_uint _h) 8192 /\
         rws 8 (to_uint _h) (rw87 h{2}) _m Glob.mem{1} 8).
+ auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hf hw hnd _ hlt; have {hlt} hlt: to_uint v_k{1} < 75 by exact hlt.
  have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite zb_nez eK ltc 1,2:/# eK; move: r1; have [-> _] := zb_u (loadW8 Glob.mem{1} (u_addr8 _s v_k{1})) => ->.
  by smt().
auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hp hf hw' hnd; have hw := hw' hnd; have ep := hp hnd.
have [_ hR] := rws_end _ _ _ _ _ _ hw _ => //.
rewrite ep ltc 1,2:/# ep hw /=; move=> sf dn k rt _ _ _ hrt _ _.
split => hdn; last by rewrite hdn /=; apply hrt.
move=> j hj0 hj1; have [e hb] := hR j _; 1: smt().
by split; [exact e | move=> i hi0 hi1; have := hb i _; smt()].
qed.

(* ------------------------------------------------------------------------- *)
(* _vfy_unpack_h, ML-DSA-65                                                  *)

equiv unpack_h_65 (_h _s : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65__vfy_unpack_h ~ MLDSA65.HintPackUnpack.hintBitUnpack :
    v_h{1} = _h /\ v_src{1} = _s /\ Glob.mem{1} = _m /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\
    okv _h 6 /\ to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61
    ==>
    (res{2} = None => res{1} = W64.of_int (-1)) /\
    (res{2} <> None => res{1} = W64.zero /\
       forall j, 0 <= j < 6 => reps (vec_at Glob.mem{1} (to_uint _h) j) (oget res{2}).[j] 0 1) /\
    frameN _m Glob.mem{1} (to_uint _h) 6144 /\ UGhost.safe{1}.
proof.
proc.
seq 12 4 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
            error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ to_uint v_i{1} = i{2} /\ i{2} = 0 /\
            to_uint v_prev{1} = index{2} /\ index{2} = 0 /\
            rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} 0).
+ wp; while{1} (v_h{1} = _h /\ okv _h 6 /\ UGhost.safe{1} /\ 0 <= to_uint v_i{1} <= 6 /\
              frameN _m Glob.mem{1} (to_uint _h) 6144 /\
              (forall j, 0 <= j < to_uint v_i{1} => vec_at Glob.mem{1} (to_uint _h) j = Array256.create W32.zero))
             (6 - to_uint v_i{1}).
  - move=> &2 z; wp; ecall (poly_zero_65_ph (u_leas v_h v_i 10) Glob.mem).
    auto => /> &1 hv hs hi0 hi1 hf hz; rewrite ltc 1,2:/# => hn.
    have hi: 0 <= to_uint v_i{1} < 6 by smt().
    have [e1 o1] := leas_poly _h v_i{1} 6 hv hi _ => //.
    rewrite o1 e1 hn /= => m' s' h0 hf' _; rewrite uaddc 1,2:/#.
    by have [h1 h2] := rws_z 6 (to_uint _h) _ _ _ _ hi hf hz hf' h0; smt().
  auto => /> &1 hs hv hr hd; split; first by smt().
  move=> m s i; split => [hs' hi0 hi1 hf hz hn | ]; first by rewrite ltc /#.
  move=> hi hs' hi0 hi1 hf hz; have hn: 6 <= to_uint i by move: hi; rewrite ltc 1,2:/# /#.
  by rewrite /rws; do! split => // /#.
seq 1 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
           error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 55 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
           frameN _m Glob.mem{1} (to_uint _h) 6144 /\
           (!error{2} => rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} 6)).
+ while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 55 /\ (!error{2} => to_uint v_prev{1} = index{2}) /\
         frameN _m Glob.mem{1} (to_uint _h) 6144 /\ 0 <= to_uint v_i{1} <= 6 /\ to_uint v_i{1} = i{2} /\
         (!error{2} => rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} i{2})); last first.
  + auto => /> &1 &2 hs hv hr hd _ _ e0 ep hw; have hf := rws_fr _ _ _ _ _ _ hw.
    rewrite e0 ep ltc 1,2:/# e0 /=; split; first by done.
    move=> m s d i pr rt hR ix _ hn _ _ _ _ _ _ hi0 hi1 hw' hd'.
    have hk: 6 <= to_uint i by move: hn; rewrite hd' /= -lezNgt.
    have ei: to_uint i = 6 by smt().
    by have := hw' hd'; rewrite ei.
  seq 2 1 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ !error{2} /\ 0 <= index{2} <= 55 /\ to_uint v_prev{1} = index{2} /\
         0 <= to_uint v_i{1} < 6 /\ to_uint v_i{1} = i{2} /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} (i{2} + 1) /\
         to_uint v_cur{1} = to_uint (nth witness y{2} (55 + i{2})) /\ to_uint v_cur{1} < 256).
  + auto => /> &1 &2 hs hv hr hd hr1 hx0 hx1 hp' hf hi0 hi1 hw' hd1 _ hi; have {hi} hi: to_uint v_i{1} < 6 by exact hi.
    have hw := hw' hd1; have ep := hp' hd1; have e5: to_uint (u_add (W64.of_int 55) v_i{1}) = 55 + to_uint v_i{1} by apply cadd; smt().
    rewrite e5 (adr8 _ _ 61 (55 + to_uint v_i{1}) hr) 1,2:/# nth_bytes 1:/#.
    have [-> hb] := zb_u (loadW8 Glob.mem{1} (to_uint _s + (55 + to_uint v_i{1}))).
    move: hb; rewrite -/(bat Glob.mem{1} (to_uint _s) (55 + to_uint v_i{1})) (rws_rd _ _ _ _ _ _ _ _ _ hw hd) 1:/# /= => -[_ ->].
    split; first by smt().
    split; first by exact ep.
    split => //; by apply (rws_new _ _ _ _ _ _ _ hw) => //; [move=> j hj; rewrite /rw65 MLDSA65.KArray.get_setE /# | rewrite /rw65 MLDSA65.KArray.get_setE].
  case (to_uint v_cur{1} < index{2}).
  + rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; rewrite ltv 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt; left; move: hlt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb hlt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  case (55 < to_uint v_cur{1}).
  + rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
    rcondt{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
    rcondt{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; right; move: hgt; rewrite ec.
    by auto => /> &1 &2 hs hv hr hd _ _ h0 h1 h2 h3 hw ec hb _ hgt; split; [apply (rws_fr _ _ _ _ _ _ hw) | smt()].
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt _; rewrite ltv 1,2:/#.
  rcondf{1} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb _ hgt; rewrite gtc 1,2:/#.
  rcondf{2} 1; first by auto => /> &1 hs hv hr hd _ _ h0 h1 _ _ _ ec hb hlt hgt; move: hlt hgt; rewrite ec /= => -> ->.
  wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (55 + i{2})) /\ to_uint v_cur{1} <= 55 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} <= to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 6 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} (i{2} + 1)); last first.
  + auto => /> &1 &2 hs hv hr hd hr1 hnd hp0 hp1 hi0 hi1 hw ec hb hlt hgt.
    have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 61) (MLDSA65.w_hint + to_uint v_i{1})) by exact ec.
    have kk: MLDSA65.kvec = 6 by done.
    rewrite -ec2 kk ltv 1,2:/#; split; first by smt().
    move=> m s d k rt hR _ hn _ _ _ hk0 hk1 hw'; have hf := rws_fr _ _ _ _ _ _ hw'.
    have eI: to_uint (u_add v_i{1} W64.one) = to_uint v_i{1} + 1 by rewrite uaddc /#.
    rewrite eI ltc 1,2:/# eI; split => hd'; last by smt().
    have ek: to_uint v_cur{1} = to_uint k by smt().
    by smt().
  case (_first{2} < index{2} /\ to_uint (nth witness y{2} index{2}) <= to_uint (nth witness y{2} (index{2} - 1))).
  + rcondt{2} 1; first by auto.
    rcondt{1} 3; first by auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 _; rewrite gtv 1,2:/#.
    rcondt{1} 5.
    + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; have e1 := subc1 v_k{1} _; 1: smt().
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
      by rewrite gev ?r1 ?r2 1,2:/# e1.
    rcondf{1} 7; first by auto.
    by auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ _ _ h1 h2; rewrite subc1 /#.
  rcondf{2} 1; first by auto.
  seq 3 0 : (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ to_uint v_cur{1} = to_uint (nth witness y{2} (55 + i{2})) /\ to_uint v_cur{1} <= 55 /\
         to_uint v_prev{1} = _first{2} /\ 0 <= _first{2} <= index{2} /\ index{2} < to_uint v_cur{1} /\
         0 <= to_uint v_i{1} < 6 /\ to_uint v_i{1} = i{2} /\ v_poly_ptr{1} = u_leas _h v_i{1} 10 /\
         to_uint v_k{1} = index{2} /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} (i{2} + 1) /\ !b_done{1} /\
         to_uint v_idx{1} = to_uint (nth witness y{2} index{2}) /\ to_uint v_idx{1} < 256).
  + case (u_gt v_k{1} v_prev{1}).
    + rcondt{1} 3; first by auto.
      rcondf{1} 5.
      + auto => /> &1 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw _ hlt _ hc; rewrite gtv 1,2:/# => h1; have e1 := subc1 v_k{1} _; 1: smt().
        have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
        have [r2 b2] := src_rd _ _ _ _ _ _ _ (u_sub v_k{1} W64.one) _ hw hd hr _; 1: smt().
        by rewrite gev ?r1 ?r2 1,2:/# e1; smt().
      auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc; rewrite gtv 1,2:/# => h1.
      have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
      by rewrite r1 subc1 /#.
    rcondf{1} 3; first by auto.
    auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd; rewrite ltv 1,2:/# => hlt _ hc _.
    have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
    by rewrite r1 /#.
  rcondt{1} 1; first by auto.
  auto => /> &1 &2 hs hv hr hd hr1 ec hcw hp0 hk0 hk1 hi0 hi1 hw hnd eix hix.
  have ec2: to_uint v_cur{1} = to_uint (nth witness (bytes _m (to_uint _s) 61) (MLDSA65.w_hint + to_uint v_i{1})) by exact ec.
  have hi: 0 <= to_uint v_i{1} < 6 by smt().
  have h0 := W64.to_uint_cmp v_idx{1}.
  have [e1 o1] := leas_poly _h v_i{1} 6 hv hi _ => //.
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite -ec2 addr32 1,2:/# e1 trunc_of eK ltv 1,2:/# eK -eix.
  have hw2: rws 6 (to_uint _h) (rw65 h{2}.[to_uint v_i{1} <- h{2}.[to_uint v_i{1}].[to_uint v_idx{1} <- Zq.one]]) _m
    (storeW32 Glob.mem{1} (to_uint _h + 1024 * to_uint v_i{1} + 4 * to_uint v_idx{1}) (W32.of_int 1)) (to_uint v_i{1} + 1).
  + apply (rws_set _ _ _ _ _ _ _ _ hw hi) => //; 1: smt().
    + by move=> j hj; rewrite /rw65 MLDSA65.KArray.get_setE /#.
    by rewrite /rw65 MLDSA65.KArray.get_setE.
  by smt().
case (error{2}).
+ rcondf{1} 1; first by auto => />.
  rcondf{2} 1; first by auto => />.
  by auto => /> /#.
rcondt{1} 1; first by auto => />.
wp; while (v_h{1} = _h /\ v_src{1} = _s /\ y{2} = bytes _m (to_uint _s) 61 /\ UGhost.safe{1} /\ okv _h 6 /\
       to_uint _s + 61 <= 18446744073709551616 /\ disjN (to_uint _h) 6144 (to_uint _s) 61 /\
         error{2} = b_done{1} /\ (b_done{1} => v_ret{1} = W64.of_int (-1)) /\ 0 <= index{2} <= 55 /\ to_uint v_k{1} = index{2} /\
         frameN _m Glob.mem{1} (to_uint _h) 6144 /\
         rws 6 (to_uint _h) (rw65 h{2}) _m Glob.mem{1} 6).
+ auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hf hw hnd _ hlt; have {hlt} hlt: to_uint v_k{1} < 55 by exact hlt.
  have [r1 b1] := src_rd _ _ _ _ _ _ _ v_k{1} _ hw hd hr _; 1: smt().
  have eK: to_uint (u_add v_k{1} W64.one) = to_uint v_k{1} + 1 by rewrite uaddc /#.
  rewrite zb_nez eK ltc 1,2:/# eK; move: r1; have [-> _] := zb_u (loadW8 Glob.mem{1} (u_addr8 _s v_k{1})) => ->.
  by smt().
auto => /> &1 &2 hs hv hr hd hr1 h0 h1 hp hf hw' hnd; have hw := hw' hnd; have ep := hp hnd.
have [_ hR] := rws_end _ _ _ _ _ _ hw _ => //.
rewrite ep ltc 1,2:/# ep hw /=; move=> sf dn k rt _ _ _ hrt _ _.
split => hdn; last by rewrite hdn /=; apply hrt.
move=> j hj0 hj1; have [e hb] := hR j _; 1: smt().
by split; [exact e | move=> i hi0 hi1; have := hb i _; smt()].
qed.

(* ------------------------------------------------------------------------- *)
(* Termination                                                                *)

lemma poly_zero_65_ll : islossless UMldsa65.f_mldsa65_poly_zero.
proof. by conseq poly_zero_65 poly_zero_ll => // /#. qed.

lemma unpack_h_87_ll : islossless UMldsa87.f__vfy_unpack_h.
proof.
proc; seq 12 : true => //.
+ wp; while true (8 - to_sint v_i).
  + by move=> z; wp; call poly_zero_ll; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  by auto => /> i; rewrite /u_lt (sint_small 8) // /#.
seq 1 : true => //.
+ while true (8 - to_sint v_i + b2i (!b_done)); last by auto => /> d i; rewrite /u_lt (sint_small 8) // /#.
  move=> z; seq 2 : (!b_done /\ u_lt v_i (W64.of_int 8) /\ 8 - to_sint v_i + b2i (!b_done) = z) => //; 1: by auto.
  + if; first by auto => /> /#.
    if; first by auto => /> /#.
    wp; while (u_lt v_i (W64.of_int 8) /\ 8 - to_sint v_i + 1 = z) (to_sint v_cur - to_sint v_k + b2i (!b_done)).
    + move=> z2; auto => /> &hr hi hd hk; have hs := sadd1 _ _ hk.
      by move: hk; rewrite /u_lt; smt().
    auto => /> &hr hd hi _ _ d k; split; first by rewrite /u_lt /#.
    by move=> _ _; have [-> ?] := lt_step _ _ _ hi; rewrite /b2i /= /#.
  by hoare; auto.
if => //; wp; while true (75 - to_sint v_k + b2i (!b_done)).
+ move=> z; auto => /> &hr hd hk; have [-> ?] := lt_step _ _ _ hk => //; smt().
by auto => /> &hr hd d k; rewrite /u_lt (sint_small 75) // /#.
qed.

lemma hintBitUnpack_87_ll : islossless MLDSA87.HintPackUnpack.hintBitUnpack.
proof.
proc; while true (MLDSA87.w_hint - index + b2i (!error)); first by move=> z; auto => /> /#.
while true (MLDSA87.kvec - i + b2i (!error)); last by auto => /> /#.
move=> z; seq 1 : (i < MLDSA87.kvec /\ !error /\ MLDSA87.kvec - i + b2i (!error) = z) => //; 1: by auto.
+ if; first by auto => /> /#.
  wp; while (i < MLDSA87.kvec /\ MLDSA87.kvec - i + 1 = z)
            (to_uint (nth witness y (MLDSA87.w_hint + i)) - index + b2i (!error)); last by auto => /> /#.
  by move=> z2; auto => /> /#.
by hoare; auto.
qed.

lemma unpack_h_65_ll : islossless UMldsa65.f_mldsa65__vfy_unpack_h.
proof.
proc; seq 12 : true => //.
+ wp; while true (6 - to_sint v_i).
  + by move=> z; wp; call poly_zero_65_ll; auto => /> &hr h; have [-> ?] := lt_step _ _ _ h; smt().
  by auto => /> i; rewrite /u_lt (sint_small 6) // /#.
seq 1 : true => //.
+ while true (6 - to_sint v_i + b2i (!b_done)); last by auto => /> d i; rewrite /u_lt (sint_small 6) // /#.
  move=> z; seq 2 : (!b_done /\ u_lt v_i (W64.of_int 6) /\ 6 - to_sint v_i + b2i (!b_done) = z) => //; 1: by auto.
  + if; first by auto => /> /#.
    if; first by auto => /> /#.
    wp; while (u_lt v_i (W64.of_int 6) /\ 6 - to_sint v_i + 1 = z) (to_sint v_cur - to_sint v_k + b2i (!b_done)).
    + move=> z2; auto => /> &hr hi hd hk; have hs := sadd1 _ _ hk.
      by move: hk; rewrite /u_lt; smt().
    auto => /> &hr hd hi _ _ d k; split; first by rewrite /u_lt /#.
    by move=> _ _; have [-> ?] := lt_step _ _ _ hi; rewrite /b2i /= /#.
  by hoare; auto.
if => //; wp; while true (55 - to_sint v_k + b2i (!b_done)).
+ move=> z; auto => /> &hr hd hk; have [-> ?] := lt_step _ _ _ hk => //; smt().
by auto => /> &hr hd d k; rewrite /u_lt (sint_small 55) // /#.
qed.

lemma hintBitUnpack_65_ll : islossless MLDSA65.HintPackUnpack.hintBitUnpack.
proof.
proc; while true (MLDSA65.w_hint - index + b2i (!error)); first by move=> z; auto => /> /#.
while true (MLDSA65.kvec - i + b2i (!error)); last by auto => /> /#.
move=> z; seq 1 : (i < MLDSA65.kvec /\ !error /\ MLDSA65.kvec - i + b2i (!error) = z) => //; 1: by auto.
+ if; first by auto => /> /#.
  wp; while (i < MLDSA65.kvec /\ MLDSA65.kvec - i + 1 = z)
            (to_uint (nth witness y (MLDSA65.w_hint + i)) - index + b2i (!error)); last by auto => /> /#.
  by move=> z2; auto => /> /#.
by hoare; auto.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaUnpackHint_UAGL_Proof.ec ◇
║  kapsam ─ 35255 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  daa411e1ab1a0c940b787e2ab76afbdd2ff780854866690caba97d17f97afe069f7de296040f925d9d7d25c42d4cc0934f8fe2efd20492f8c0179c94c341fb0f
║
║  e9fd221ff1af0cf01b910a00170900b57446d17377bdaebb3e29dd20f68c2572342cec5aa903eef59e9ebe977941b9e463e0c5d294d41f389b040822c3b2a812
║  7c2740bea74f674766b5fdfc7e51f2b5577ef751d16f0177c74b19a71c531a048c366ae48d70351dd4b9f8660a65fba73a3e6d6179a2d2e0f6971c2c695e2a4f
║  3364541637f4001284a18317245b118be5ee013d92d5377ea74473089bc70bebd4d7c6643a133b762852727b5e49301fa4249cf0b1beaf87a7f05143ad8ab3b1
║  33cec6fb58b583d7fc2c3d168a1e41e408bd6b357553948005c385150b31f2a38c092cdc744cab9bf4db20155572721f19ba413627a10c4c13b53271cb0a898f
║  6d79710d86aacefa1e97e0427b156032ade76e77aaa5f83990bc0ce62b361e311b70d9730aa9a1bb068450ac08aa995e82240f624968aba8a5c477924af14969
║  ad2b7d54a271b32d366ba7aa3de4e3a2750ea9c4252f56950b7ea3a85d1f4e98fa012bf0fc56021c52a4229a67436554e3baed4119b8204e6925006a3bf83836
║  4cd0e00c5db4c531f85d9abcfb03ff5e1f8cfdb3b3f73b8f47f014c495d1b9f6869f4a3115735be70dc041ae607a30ea08f61e75db29285596e7726dfae30e45
║  aa0e9ef75e14dc09c2ce0a2138cdd54f0e06a0444bf07c40daacbc0761ecee209a39713a6e1db5efcec7a252ea06ad0d343f5be2e9fdd8965947d0b4d8243029
║  7750c3ebfa3d723ef6ee212270c1e1e11c85521494cb91808cb34f9e5ab36b94d5dec4a58c48a31571bd303d3c0d681204bc61b21023f00cbe26e6f82c03880f
║  4e26a404641670c3a733ccd23224a14fe9de9a5d24cc3a14ef7e57a94c9bf825e918a63d31ecd4fdd9bff85d8a85120255261c7b3cbcaac858f3341ac0978d1d
║  6c1cbb4f7e171c924fdc4d272b2cd80f9ffd7d13763bf3080ec9c529b31314113ce76f055062d5c444e33f66ac2cdf3d8e9ea65fb0bd4dfaeeb612344d689092
║  228727fa67ca1e2197b71c2765c93590518ecc4e140cccfa9532cbf44d1e61a683560fab5f18785564bd377c1e8517904863e5501abe715eb94ee6ff03b75790
║  28305592a864debec2b74b9e4f857ae716a1d234fd7a4f878427e3db3b5c533cf7dd610132520650e9f58fd62ab17218328a803b1ced16bf3a953e1a89d40d62
║  66803370529c3303542d3ec9c203786e717d460f586ac3d9a6b6b5261bf1c16a620b6cbc6dabcee40b40e1826abd4e1b03707186b5d8e068d1bbd7ffe7cca5db
║  d2e9d33c32de642e2143e8cc6621c70da7f10a4587fd639ceffada69c7d799f05e6cea8ae4b328f8936991e958b6d0c7d6785ad9a4052d59ba3a27650df4b0cd
║  180f945ea2a40617826504f497ec08f46bb7d12db938b0e1c68c0e035433459c447a856f1931b7ef7159dba903e43a0ea3b3adb8f7f4866f0fd17d45423c92da
║  a925bbb40b69fb623f732e1381c3ee1c03e45fc0c54c1100cc67e4d1b50744bf9f7b5b82f646d92121983409f3d7932b1d1427bbf43d8b8c6cebf3507694abcf
║  8b1a3cf1968585f19fb1966088560bd40c3a3066db4c471234d77e84619bdfc2a27c24ee40ce452a63ddd1428ece8035b1d7a39efb65e8f7a0b45268f9c04153
║  eb09eeb8f2cc5339f7d16042f0fc7825d43020a22486f58a1fda1eb2c97ff4c43c8a956f5e136948608197f81a2ec228eead8bc4dc54f95d1d590b8a26aa5e4d
║  23ff8a5c74dda65466bd0460ccc83d78bc2f103b0aced08663d4ad2b131d40812278a73396ec17fb493c60e687154e64ba6ec7992edffa04c3087086a1ffb4c5
║  e4487d95cf94402878a6df394568a19fa228c55d54530360afeb159e876cb8e2123873a7b6d55687eacb5f9c75da0b7574010b80690d07baef189690d28c1dc4
║  c907462971f0801cc829b0801787962139783cfc7677ee3f96f813a8c55004b5f1538e145877dc130bcd8cd41ce9b7fe76eb90608f6b30f786e1122d633e0392
║  4f1c0277461da5aa53f73b03495c17bc0b84b6f76280d424aa5d94e2bfbda7a20c4333c36dd2f135da8de076fadad1eb466eda48f4aa4f05e085c7e2800c6fb9
║  5a2eeb3b360ae6b883379856731b7933211605a41512dd469f25d15b2e4b6239915b3d0e91f24c2bd30c122ce08f24b4cf7d8cab4b48dc4fee5a1eaba0c7ee0a
║  191bfb4c44c60dabbb671ee43371353c693d2c88fd6389361a2e6abb6889819a3df0aef5dc9981e266b36157b1a59f4c19aea945db26830fa154e6b10ccb1bc6
║  f519da6b4af8a63209d3c5f7a1f1561a2db048d4410e5332507437f7cb1b78bdaaedf28ff88200ab6d5c2568370e7221689750b68de68c3bfcb14ad880dd43c6
║  8cc8e8b11a0a6a26398663b3cc27b4d1993ebf522f23f8a0498904db6b8537d8b413c6ce4dbe0163ec268500ea7d049cbeab2d16d0993028e818554e15862bea
║  2231eeb4ca87fe3e026eb27352694d54f094cdd93777b622dfa54fe754f08dfdc558f5e22d366e00add99129b46510183a92728ac2be59359a6317d6a760831a
║  3e37d17b127a96be02a9d7bd9e416379f9aa7843a12daecd5892a4a53d58634272b1358c1331752742514be822dbcb6f7b94b5fd0502206511dbe1df6afdec0b
║  f15cc8f1795cf3a719a69462552cd46180f820ca865e6b48d55e0d2f3e0a8c868d02bdcffe865de205c8f521aadb350a25fcce549dda4841d72c19969ced44d6
║  3534ef1dcb762d28b5093e1e843c7ef6641c76a95dfc36bdda02d24fc246bb64e7e1817ec424b8adaeae6727e214e0692bc7bc4ce9640ce979107634fa93a620
║  332f57878365397e9cda38ff065cfd8a2154f859c88431f689026cfc8c59ae330230535cf552aae2269ad65cc1ef33571a013dc9ab65f66f33465d210e28aa4a
║  4a1ef712e62cb78bc8a5489c45eaa16d47f08a4227f1ac5c9fe1ea193c02a9a9d51f2173030836c490e2ef698fd90fca2affd99dfd25bd327671d058de4bef2f
║  41738ecfc357af3a3aba8eb6880958893b8c3bfa8cd9666806599936bfa22ee0653fe7bdadf00200ddefb5dfb7fdc67c261940420f5b127f08581edea45c7e7d
║  f3b03638037b4e47d7367798baba86af381b0417d469de5beee1b64ea77c053ac6a2328075af4f55c40aaa0b921997bfec3efc7f0f41f5ca53fa9a09a19fb219
║  0774a999b0c979cdedf791d4f9d3045c18faa9a9b184536d49cf154ae799267405dbc6cc607d2fe7d8a96ec414b7f4e4a20c8c2c9d929bce372eb40ed3e6b51b
║  4e915b8daf96e0ec58f6b325c4e7fc32c74ba5ba4453f7628ad981b96c9649b9d8ce88189d282f998a8ad2b4ea7b16fd93018a259d939d63f820a4377d0cbbd2
║  4ce4263d2102810ab9146ebaf4a315823fabbe47b3cfbfe46a5b04959a03fd54c16bb27636f46c4846c6689712d63ed6852d44b125380889e9173a46bfccb938
║  f0131d8645b347dcb18282de6f791c93f95f41bf00296b5a55c036677ae70f04e8d87bdd04f014f7244a290389892a48c01451871130e5ea45291b195c12eda1
║  5c5416a01ac1c4ddb65a4e78a44c943376097a4ae41abffcc6f632c795f2d4f0e2c0c48c1204e33e851ea994d057382b3349cea9b7e13fc130d6ab235e30322a
║  f92f433a9a44c7873c27deddb996bd79c098cade29b6e1393770e4ca2111bde8b1542616f35197790ed09d65fb51421c6a28f83f1cc8f7169d8897c62cf7a2c6
║  51e9f2c94903a6fdfb04c584e9ac3125dea6100f9eaac8ff755f2d4808c5b13d92e83f8b1c8bfad7b8f9ef628550eece0355daf6696f075a4791128842f287e6
║  55e91c079ade9a7732e75243a37357048a6563d5be779afcad5714f2f75f82e8279fe7c02bffe0a852b631e8f8dac0c44292a858d64ca9435cd214f5c6675e9f
║  380f2cf31f94d8fa69be3c483978d257a98ac1fb2483886df482ed8f748d35107927f17d5e68a2de78565054a9abf2c1ef31e7b3876696af665424a4d2cb3cbd
║  9f9d5865a23cb427cbd1807af67e149821d2c112d3a0e31572b98d16cd56cd20214f3e9703de89b2bba9ee7dbedcdd2da6281733235305b2e7ee1ff68c354e0f
║  e5c5eaeadb0571d5c0a84ee3d73a8cb46c68570c77a6032398dce6ecbadef07c58164297e234087c1f3e889f70046afb49974d7706acfbc684c188301ab832bd
║  8bfd06a68b84f61a04ef6565935db4d4566b2c0859fa93e0c4f8a6381ddd85a583e5cde61de48998e8829274236f2c243b53aa7fbb0f825a93e82add735ca1ca
║  2a2a293d3f17a36a69750fc71637d615e51d5126bbf29bcc26fc062be582f938c8505089a56a65000cee1ddf0bde801eee179024a11028aab97bf50370ef3fdf
║  0ca939d8375b87fd78fda53e9d3ac1a072fe1ce1667efd330dee1369d568ed5c5a9111bb10402e6ef551f2dfe4917cbdbad91bec12c3579685a250f483fd1b99
║  11b3b294eb810cacbc8d56d0a982e27e09e66151850abc42794d13fca17add3ad6c9a78f572fb2855e31405a72acfc6b47910da173b9d688c7572df3202c6c86
║  6ab0cfa9b7467e71d5659ee4677c1a4d85c816254fd70881bd8dc0743a252f365353739f438c3dca7566cb89a4288c8702c8dec6f9395775b01a22d7ec66f6d9
║  cf55f09b9787f16e56fdea9b199285e263d1cabd9d0df281c69901a9fbceec231d15608ed95a7ba8ae2b331bf0fafd4592a5cdcf01c81c64ad136f0b98ec884e
║  df6c4e46baad74dc00737ab9b36cf471c37fe76baa3458242627984ebfc1958bebebbe13e56fc02bb6b9886abbdc30bfac21912bbdfe2cc4f85910a6c9fb7702
║  50c66ab0ae483fe8f4476259949f8915c3b94f827dd9b2ec72788a838915196e6040aa1185c7e41cecaaeb320eea853d59a64ddc2e27efe538ce0648c2dfffb3
║  21e21ec29c16c36413d431f604f3948a8bbf7bd6a187b41158af0005406d53ddb1bbbe2ed223e162c8ccba3dac727c8ed7cccb376d0b3626a8a837529e2d0800
║  cea133ab56ab53c17b745ca6620bd7a4cb180955981e97f5698f68ed0425686ac9a2f4d4cd1457c829c8b666b9c1df71cabdbc8ca0bf687ada483227209e2c5d
║  ef3f69b47b61d2e6b1e708a6b71f207203ab3127eed5bda493f7b382ce918aa99b50cc9069ed2c8d0bb80c5bc34864bdf4cfc939eb7db5d788e80d9b404a0c0d
║  5a421bc878b4518590d9356830a2fa1ce4d358715b607473db91f5b9be1df2a0e48a8edd2d6ec62648262b5796530c8445c47ede9b3e2ca303967febd722c492
║  9194db443e6cdc6ff37c774a41f70d442576fcd7b3c254adf57aa144aa194abba35c9a3a8e4a324f8a86bb9ffdd2f52f68903e36f76e2a7addc843d170cc0276
║  dfb90f737c75bf8007326bd0181ce24843c2eb1e6d58abae14172756c8145746d8bf1af0b68e2a40f48a2de00e56e3e343c0e841a2cbb67bb747caad438c01e9
║  76c849a7a7b1ef1d013bce9111aa508d5d3d165e822ed97b754a83160806739f6f7f125e50d806a0e9f6acc68e9fbad1dc994ecdadbc1dd6ef2f070255d23431
║  0a706a09646f4d0b6e980bcc3999c73df198c62a1bf47d49b2d44142d1148d104056b6b2b1660db616cf47b169e16d1d02ab1b544bf46cb5c71c68673f928e1e
║  33c867e7e0cd0a28ab55f8588ace7f3d3604d1063103a917a1c248ef7a591c18f6396ff9ce9d283f7f10ac64e3939ece2a021df498f704ce074dd674466e051a
║  8cbdc6aa20324bbb0376225718fa86a0ee8c5b68728d474ea7d583cd1775c1974630cac25cd21caf6defa4e1d87120b45063e3cdbbcc73d8fb61577a16dc1cf4
║  17709c148d385554b4e25fad94cfd67da251b74a555122a967a3d5fdd39b9c3bb0b5f15df587c14155621f178769ef76d0e83edea1652b0ba804d4cb363d9366
║  f0dbb706ed41abb7fe112d63be253bd2232cfa3cc28a98ab4384b9e5ab5f3294ff61c23ace3930fc6282ed34571659a9c0fd40eeac71a4569301e89283cf196b
║  7adc11ef6b6c58739593c6bdca6009f0ebd96d83131ef69b829ca9b0a52bb8f5577d27f2b364082e7330884d091d59330bf2d91acec4ef0fd40c661408907ff3
║  933080fdeeb878712f22be268ba381ec5d3b6032df27e6b230d67d47955029d44723c0805d0957105136cd336bed05d88389e47a47199338e212a06a8ae1fc17
║  0ee5cbe5e08a80f83c084f163f7c9af91cab9195e879613d697abfd3a2139ce58d56a1ce3fe8dd5ef54094bf60ab8c1556c983bb50eb487da037d2ba717349f5
║  58096c6c994b46a004d36ac3c96d25c1883e0038ce9dcccae5f3c3047c162d897ecd389cfd80a7a53989f9d051d1bcbf367abb14489ffd08995f2591c3ff8d8f
║  036b531cfa437d50b47fa16d2ad4b0191ae219cb081dd4b2bd664e729ebf98c5a98c119c56c3d7d6cbc399c2c972354ca9d2e81776099ed1f421541fcd319407
║  02444bb9c7052c3257b9f3060f1f55648299d5e1ef7fa3bfd9dde8f70037f6f992a5c8cdda010b5668869fc1c9d2636bc8d3d4f9000000000000000000000000
║  0000000000000000000000050b151c20252e34
╚═══ 1 ═══╝
*)
