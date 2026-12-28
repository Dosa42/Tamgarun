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
