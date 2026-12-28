(* The functions called by the signing functions, stated on polynomials: V j is
   polynomial j of a vector, D j is 2^32 times it.                            *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep Spec87 Spec65.
(*---*) import Round ZModQ Zq.
require import UAGL_Sem UAGL_Lib Mldsa87_UAGL Mldsa65_UAGL Mldsa87Enc_UAGL Mldsa65Enc_UAGL.
require import MldsaPoly_UAGL_Proof MldsaPolyvec_UAGL_Proof MldsaRoundPoly_UAGL_Proof MldsaRoundVec_UAGL_Proof.
require import MldsaRound_UAGL_Proof MldsaPack_UAGL_Proof MldsaPackSpec_UAGL_Proof MldsaPackVec_UAGL_Proof.
require import MldsaUnpack_UAGL_Proof MldsaKeyEnc_UAGL_Proof MldsaPackHint_UAGL_Proof.
require import MldsaReduce_UAGL_Proof MldsaNtt_UAGL_Proof MldsaInvNtt_UAGL_Proof MldsaKeyDec_UAGL_Proof.
require import MldsaKey_UAGL_Proof MldsaMem_UAGL_Proof MldsaKeygenW_UAGL_Proof MldsaKeygenDbg_UAGL_Proof.
require import MldsaUniform_UAGL_Proof MldsaExpand_UAGL_Proof MldsaChallenge_UAGL_Proof Sponge_UAGL_Proof.
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof.

lemma basemulC (a b : poly) : basemul a b = basemul b a.
proof. by apply/Array256.ext_eq => i hi; rewrite !basemulE // ZModpRing.mulrC. qed.

lemma reps_w A p lo hi lo' hi' : reps A p lo hi => lo' <= lo => hi <= hi' => reps A p lo' hi'.
proof. by rewrite /reps => [#] h1 h2 h3 h4; split => // i hi0; have := h2 i hi0; smt(). qed.

lemma vr_w m p k V lo hi lo' hi' : vr m p k V lo hi => lo' <= lo => hi <= hi' => vr m p k V lo' hi'.
proof. by move=> h h1 h2; apply vrI => j hj; apply (reps_w _ _ lo hi) => //; apply (vrP _ _ _ _ _ _ _ h hj). qed.

(* a representative below q - b in absolute value has a small coefficient only
   if it is small itself                                                      *)
lemma rep_nrm (A : wpoly) p B b : reps A p (-B) B => B <= 7332865 => b <= 1047552 => infnorm_lt p b =>
  reps A p (-(b - 1)) (b - 1).
proof.
move=> [hl hb] hB hb'; rewrite /infnorm_lt allP => hi; split => // i hr.
have h1 := hb i hr; have := hi i _; first by rewrite mem_iota /#.
rewrite /= -hl lifts_wpolyE //; move: (W32.to_sint A.[i]) h1 => x hx.
case: (`|x| <= 4190208) => hx2; first by rewrite abs_incoeff 1:/# /#.
case: (0 < x) => hx3.
+ by rewrite (_ : x = (x - q) + q) 1:/# incoeffDq abs_incoeff /#.
by rewrite -incoeffDq abs_incoeff /#.
qed.

lemma vr_nrm m a k V B b : vr m a k V (-B) B => B <= 7332865 => b <= 1047552 =>
  (forall j, 0 <= j < k => infnorm_lt (V j) b) => vr m a k V (-(b - 1)) (b - 1).
proof. by move=> h h1 h2 h3; apply vrI => j hj; apply (rep_nrm _ _ B) =>
    //; [apply (vrP _ _ _ _ _ _ _ h hj) | apply h3]. qed.

lemma sx_b (b : bool) : u_ldrsw (W64.of_int (b2i b)) = W64.of_int (b2i b).
proof. by case: b => _; rewrite /b2i ldrsw_of // /#. qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

phoare ueta_w_87 (r a : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyeta_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 96 <= 18446744073709551616 /\ disjN r 1024 a 96 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA87.BitUnpack (bytes _m a 96) Params87.Eta Params87.Eta) (-5) 2 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyeta_unpack_87 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare ut0_w_87 (r a : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyt0_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 416 <= 18446744073709551616 /\ disjN r 1024 a 416 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA87.BitUnpack (bytes _m a 416) 4095 4096) (-4095) 4096 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyt0_unpack_87 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare nttl_w_87 (a : int) (V : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 7168 <= 18446744073709551616 /\
      0 <= B /\ B + qB < 2147483648 /\ vr _m a 7 V (-B) B
      ==> vr Glob.mem a 7 (fun j => ntt (V j)) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 7168 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_ntt_87 a0 _m B).
skip => &hr [#] -> <- -> -> h1 hB0 hB1 h /=; split.
+ rewrite /okv h1 hB0 hB1 /bndk /= => j hj; have /reps_cbnd [] := vrP _ _ _ _ _ _ _ h hj; done.
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have /reps_cbnd [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare invl_w_87 (a : int) (D : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_invntt_tomont :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 7168 <= 18446744073709551616 /\ B <= 8388607 /\ vm _m a 7 D B
      ==> vr Glob.mem a 7 (fun j => invntt (D j)) (-4211197) 4211197 /\ frameN _m Glob.mem a 7168 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_invntt_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 hB h /=; split.
+ rewrite /okv h1 /bndk /= => j hj i hi; have [_ h2] := vmP _ _ _ _ _ _ h hj; have := h2 i hi; smt().
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have [-> _] := vmP _ _ _ _ _ _ h hj.
qed.

phoare rdcl_w_87 (a lo hi : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_reduce :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 7168 <= 18446744073709551616 /\ vr _m a 7 V lo hi
      ==> vr Glob.mem a 7 V (-6283009) 6283009 /\ frameN _m Glob.mem a 7168 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_reduce_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
apply vrI => j hj; rewrite reps_cbnd h3 //; have [-> h4] := red_lift (vec_at _m (to_uint v_a{hr}) j).
by have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare chkl_w_87 (a b B : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_chknorm :
      to_uint v_v = a /\ v_B = W64.of_int b /\ Glob.mem = _m /\ UGhost.safe /\ a + 7168 <= 18446744073709551616 /\
      0 <= b <= 1047552 /\ B <= 7332865 /\ vr _m a 7 V (-B) B
      ==> res = W64.of_int (b2i (!forall j, 0 <= j < 7 => infnorm_lt (V j) b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_v; elim* => a0; call (polyvecl_chknorm_87 a0 b _m).
skip => &hr [#] -> <- -> -> -> h1 h2 h3 h4 h /=; split.
+ rewrite /okv h1 /=; split; first by smt().
  by move=> j hj i hi; have [_ h5] := vrP _ _ _ _ _ _ _ h hj; have := h5 i hi; smt().
move=> _ r safe [#] -> -> /=; congr; congr; rewrite eq_iff; split; apply contra => h5 j hj.
+ by have [-> _] := vrP _ _ _ _ _ _ _ h hj; apply h5.
by have := h5 j hj; have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare nttk_w_87 (a : int) (V : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\
      0 <= B /\ B + qB < 2147483648 /\ vr _m a 8 V (-B) B
      ==> vr Glob.mem a 8 (fun j => ntt (V j)) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_ntt_87 a0 _m B).
skip => &hr [#] -> <- -> -> h1 hB0 hB1 h /=; split.
+ rewrite /okv h1 hB0 hB1 /bndk /= => j hj; have /reps_cbnd [] := vrP _ _ _ _ _ _ _ h hj; done.
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have /reps_cbnd [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare invk_w_87 (a : int) (D : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_invntt_tomont :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\ B <= 8388607 /\ vm _m a 8 D B
      ==> vr Glob.mem a 8 (fun j => invntt (D j)) (-4211197) 4211197 /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_invntt_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 hB h /=; split.
+ rewrite /okv h1 /bndk /= => j hj i hi; have [_ h2] := vmP _ _ _ _ _ _ h hj; have := h2 i hi; smt().
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have [-> _] := vmP _ _ _ _ _ _ h hj.
qed.

phoare rdck_w_87 (a lo hi : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_reduce :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\ vr _m a 8 V lo hi
      ==> vr Glob.mem a 8 V (-6283009) 6283009 /\ frameN _m Glob.mem a 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_reduce_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
apply vrI => j hj; rewrite reps_cbnd h3 //; have [-> h4] := red_lift (vec_at _m (to_uint v_a{hr}) j).
by have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare chkk_w_87 (a b B : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_chknorm :
      to_uint v_v = a /\ v_B = W64.of_int b /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\
      0 <= b <= 1047552 /\ B <= 7332865 /\ vr _m a 8 V (-B) B
      ==> res = W64.of_int (b2i (!forall j, 0 <= j < 8 => infnorm_lt (V j) b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_v; elim* => a0; call (polyveck_chknorm_87 a0 b _m).
skip => &hr [#] -> <- -> -> -> h1 h2 h3 h4 h /=; split.
+ rewrite /okv h1 /=; split; first by smt().
  by move=> j hj i hi; have [_ h5] := vrP _ _ _ _ _ _ _ h hj; have := h5 i hi; smt().
move=> _ r safe [#] -> -> /=; congr; congr; rewrite eq_iff; split; apply contra => h5 j hj.
+ by have [-> _] := vrP _ _ _ _ _ _ _ h hj; apply h5.
by have := h5 j hj; have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare addl_w_87 (a b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_add :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 7168 <= 18446744073709551616 /\ b + 7168 <= 18446744073709551616 /\ disjN a 7168 b 7168 /\ B + C < 2147483648 /\
      vr _m a 7 V (-B) B /\ vr _m b 7 W (-C) C
      ==> vr Glob.mem a 7 (fun j => W j &+ V j) (-(B + C)) (B + C) /\ frameN _m Glob.mem a 7168 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyvecl_add_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h5 // /wadd.
have /reps_cbnd [e1 b1] := vrP _ _ _ _ _ _ _ hV hj; have /reps_cbnd [e2 b2] := vrP _ _ _ _ _ _ _ hW hj.
have [-> h6] := add_lift _ _ B C b1 b2 h4; rewrite e1 e2; split => //.
by apply/Array256.ext_eq => i hi; rewrite !poly_addE // ZModpRing.addrC.
qed.

phoare subk_w_87 (c a b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_sub :
      to_uint v_c = c /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      c + 8192 <= 18446744073709551616 /\ a + 8192 <= 18446744073709551616 /\ b + 8192 <= 18446744073709551616 /\
      disjN c 8192 a 8192 /\ disjN c 8192 b 8192 /\ B + C < 2147483648 /\
      vr _m a 8 V (-B) B /\ vr _m b 8 W (-C) C
      ==> vr Glob.mem c 8 (fun j => V j &+ (&-) (W j)) (-(B + C)) (B + C) /\ frameN _m Glob.mem c 8192 /\
          UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 h5 h6 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 h4 h5 /=.
move=> mem safe [#] h7 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h7 // /wsub.
have /reps_cbnd [e1 b1] := vrP _ _ _ _ _ _ _ hV hj; have /reps_cbnd [e2 b2] := vrP _ _ _ _ _ _ _ hW hj.
by have [-> h8] := sub_lift _ _ B C b1 b2 h6; rewrite e1 e2.
qed.
phoare unis_w_87 (a d r c : int) (k : MLDSA87.BytesSK.t) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (256 * r + c) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 32 <= 18446744073709551616 /\
      1360 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1360) 1360 /\ disjN d 32 (to_uint _sp - 1360) 1360 /\
      0 <= r < 8 /\ 0 <= c < 7 /\ bytes _m d 32 = MLDSA87.Bytes32.to_list (skD_87 k).`1
      ==>
      reps (coefs_at Glob.mem a) (MLDSA87.KLMatrix."_.[_]" (gA_87 k) (r * 7 + c)) 0 8380416 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_87 a0 d0 _sp (256 * r + c) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hr0 hr1 hc0 hc1 hb /=.
have e : MLDSA87.rejNTTPoly (rho34_87 _m (to_uint v_seed{hr}) (256 * r + c)) =
    MLDSA87.KLMatrix."_.[_]" (gA_87 k) (r * 7 + c).
+ rewrite -expandA_87 // /gA_87; congr; congr.
  by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 32 =
      MLDSA87.Bytes32.to_list (skD_87 k).`1) 1:-hb // MLDSA87.Bytes32.to_listK.
rewrite h1 h2 h3 h4 h5 -e //=; smt().
qed.

phoare gam_w_87 (a d n i : int) k u r (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform_gamma1 :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (n * 7 + i) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 64 <= 18446744073709551616 /\
      1152 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1152) 1152 /\ disjN d 64 (to_uint _sp - 1152) 1152 /\
      0 <= n /\ n * 7 + 7 <= 65536 /\ 0 <= i < 7 /\ bytes _m d 64 = MLDSA87.Bytes64.to_list (gR_87 k u r)
      ==>
      reps (coefs_at Glob.mem a) (lv_87 (gy_87 k u r n) i) (-524287) 524288 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1152) 1152 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_gamma1_87 a0 d0 _sp (n * 7 + i) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hn0 hn1 hi0 hi1 hb /=.
have e := expandMask_87 _m (to_uint v_seed{hr}) (n * 7) i _ _ _; 1..3: smt().
have e2 : MLDSA87.Bytes64.of_list (mbytes _m (to_uint v_seed{hr}) 64) = gR_87 k u r.
+ by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 64 =
    MLDSA87.Bytes64.to_list (gR_87 k u r)) 1:-hb // MLDSA87.Bytes64.to_listK.
rewrite h1 h2 h3 h4 h5 -e e2 /gy_87 //=; smt().
qed.

(* row r of A y in the NTT domain                                             *)
op gD_87 k u r (n i : int) : poly =
    MLDSA87.ntt_dotp (MLDSA87.PolyMat.row (gA_87 k) i) (MLDSA87.PolyLVec.nttv (gy_87 k u r n)).

lemma gD_w_87 k u r n i : 0 <= i < 8 => invntt (gD_87 k u r n i) = kv_87 (gw_87 k u r n) i.
proof.
by move=> hi; rewrite /gw_87 /MLDSA87.PolyKVec.invnttv MLDSA87.KArray.mapiE // /MLDSA87.ntt_mulmxv MLDSA87.KArray.initiE.
qed.

phoare accs_w_87 (c u v i : int) k mu r (n B : int) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (i * 7) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (i * 7) + 7168 <= 18446744073709551616 /\ v + 7168 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (i * 7)) 7168 /\ disjN c 1024 v 7168 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (i * 7)) 7168 /\ disjN (to_uint _sp - 1072) 1072 v 7168 /\
      0 <= i < 8 /\ 0 <= B <= 1073741824 /\
      vr _m u 56 (fun j => MLDSA87.KLMatrix."_.[_]" (gA_87 k) j) 0 8380416 /\
          vr _m v 7 (fun j => ntt (lv_87 (gy_87 k mu r n) j)) (-B) B
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = gD_87 k mu r n i /\ cbnd (coefs_at Glob.mem c) (7 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_u, v_v; elim* => c0 u0 v0; call (polyvecl_acc_87 c0 u0 v0 _sp _m 8380416 B).
skip => &hr [#] -> -> -> <- hu <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hr0 hr1 hB0 hB1 hA hH /=.
have hv: forall t, vec_at _m (u + 1024 * (i * 7)) t = vec_at _m u (i * 7 + t).
+ by move=> t; rewrite /vec_at; congr; ring.
rewrite /okp /okv h1 h3 h4 hu /= d1 d2 d3 d4 d5 h2 /=; split.
+ rewrite /bndk; do 2! (split; first by smt()).
  split => t ht; last by have /reps_cbnd [] := vrP _ _ _ _ _ _ t hH ht.
  move=> z hz; rewrite hv; have [_ h] := vrP _ _ _ _ _ _ (i * 7 + t) hA _; first by smt().
  by have := h z hz; smt().
move=> _ mem safe s [#] h5 h6 hf -> ->; rewrite h5 h6 /=; split; last by apply hf.
rewrite /gD_87 /dotk /MLDSA87.ntt_dotp; apply eq_in_foldr => // t /mem_iota ht; apply fun_ext => a /=; congr.
have ht' : 0 <= t < 7 by move: ht => /=.
rewrite /pwk hv; have [-> _] := vrP _ _ _ _ _ _ (i * 7 + t) hA _; first by smt().
have [-> _] := vrP _ _ _ _ _ _ t hH ht'.
by rewrite /MLDSA87.PolyMat.row MLDSA87.LArray.initiE 1:ht' /= /MLDSA87.PolyLVec.nttv MLDSA87.LArray.mapiE 1:ht'.
qed.

hoare accs_h_87 (c u v i : int) k mu r (n B : int) (_sp : W64.t) (_m : global_mem_t) :
  UMldsa87.f_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (i * 7) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (i * 7) + 7168 <= 18446744073709551616 /\ v + 7168 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (i * 7)) 7168 /\ disjN c 1024 v 7168 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (i * 7)) 7168 /\ disjN (to_uint _sp - 1072) 1072 v 7168 /\
      0 <= i < 8 /\ 0 <= B <= 1073741824 /\
      vr _m u 56 (fun j => MLDSA87.KLMatrix."_.[_]" (gA_87 k) j) 0 8380416 /\
          vr _m v 7 (fun j => ntt (lv_87 (gy_87 k mu r n) j)) (-B) B
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = gD_87 k mu r n i /\ cbnd (coefs_at Glob.mem c) (7 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof. by conseq (accs_w_87 c u v i k mu r n B _sp _m). qed.

phoare dec_w_87 (a1 a0 a : int) (W : MLDSA87.PolyKVec.polykvec) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_decompose :
      to_uint v_v1 = a1 /\ to_uint v_v0 = a0 /\ to_uint v_v = a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      a1 + 8192 <= 18446744073709551616 /\ a0 + 8192 <= 18446744073709551616 /\ a + 8192 <= 18446744073709551616 /\
      112 <= to_uint _sp /\ disjN a1 8192 a0 8192 /\ disjN a1 8192 a 8192 /\ disjN a0 8192 a 8192 /\
      disjN (to_uint _sp - 112) 112 a1 8192 /\ disjN (to_uint _sp - 112) 112 a0 8192 /\
          disjN (to_uint _sp - 112) 112 a 8192 /\
      vr _m a 8 (kv_87 W) 0 8380416
      ==> vr Glob.mem a1 8 (kv_87 (MLDSA87.PolyKVec.polykvec_HighBits W)) 0 15 /\
          vr Glob.mem a0 8 (kv_87 (MLDSA87.PolyKVec.polykvec_LowBits W)) (-261888) 261888 /\
          frL _m Glob.mem [(a1, 8192); (a0, 8192); (to_uint _sp - 112, 112)] /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_v1, v_v0, v_v; elim* => c1 c0 c; call (polyveck_decompose_87 c1 c0 c _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 hv /=; split.
+ rewrite /vpre2 /okv h1 h2 h3 h4 /= d1 d2 d3 d4 d5 d6 /= => j hj i hi.
  by have [_ h] := vrP _ _ _ _ _ _ _ hv hj; have := h i hi; smt().
move=> _ mem safe s [#] h5 hf -> ->; split.
+ apply vrI => j hj; have [h6 _] := h5 j hj; have [e _] := vrP _ _ _ _ _ _ _ hv hj; move: h6; rewrite e.
  by rewrite /MLDSA87.PolyKVec.polykvec_HighBits MLDSA87.KArray.mapiE.
split.
+ apply vrI => j hj; have [_ h6] := h5 j hj; have [e _] := vrP _ _ _ _ _ _ _ hv hj; move: h6; rewrite e.
  by rewrite /MLDSA87.PolyKVec.polykvec_LowBits MLDSA87.KArray.mapiE.
by move=> y; rewrite /outs /= => hy; apply hf; rewrite /vrg2 /outN /#.
qed.

phoare pw1_w_87 (r a : int) (W : MLDSA87.PolyKVec.polykvec) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_pack_w1 :
      to_uint v_r = r /\ to_uint v_w1 = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\
      r + 1024 <= 18446744073709551616 /\ disjN r 1024 a 8192 /\ vr _m a 8 (kv_87 W) 0 15
      ==> bytes Glob.mem r 1024 = MLDSA87.BytesW1.to_list (MLDSA87.w1Encode W) /\ frameN _m Glob.mem r 1024 /\
          UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_w1; elim* => r0 a0; call (polyveck_pack_w1_87 r0 a0 _m W).
skip => &hr [#] -> -> <- <- -> -> h1 h2 h3 h4 /=; rewrite /okv h1 h2 h3 /= => j hj.
by apply (vrP _ _ _ _ _ _ _ h4 hj).
qed.

phoare chl_w_87 (c d : int) (ct : MLDSA87.BytesCT.t) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_challenge :
      to_uint v_c = c /\ to_uint v_seed = d /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      c + 1024 <= 18446744073709551616 /\ d + 64 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN c 1024 (to_uint _sp - 560) 560 /\ disjN d 64 (to_uint _sp - 560) 560 /\
      bytes _m d 64 = MLDSA87.BytesCT.to_list ct
      ==> reps (coefs_at Glob.mem c) (MLDSA87.sampleInBall ct).`1 (-1) 1 /\
          fr2 _m Glob.mem c 1024 (to_uint _sp - 560) 560 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_seed; elim* => c0 d0; call (poly_challenge_87 c0 d0 _sp _m).
skip => &hr [#] -> -> <- <- -> -> -> h1 h2 h3 h4 h5 h6 /=; rewrite h1 h2 h3 h4 h5 /=.
rewrite (_ : MLDSA87.BytesCT.of_list (mbytes _m (to_uint v_seed{hr}) 64) = ct) //.
by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 64 = MLDSA87.BytesCT.to_list ct) 1:-h6 // MLDSA87.BytesCT.to_listK.
qed.

phoare ntt1_87 (P : wpoly) (_a : W64.t) (_m : global_mem_t) (B : int) :
  [ UMldsa87.f_poly_ntt :
    v_a = _a /\ okp _a /\ Glob.mem = _m /\ coefs_at _m (to_uint _a) = P /\
    0 <= B /\ B + qB < 2147483648 /\ cbnd P B /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = ntt (lifts_wpoly P) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) (B + qB) /\ frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_ntt_ll (poly_ntt_h P _a _m B). qed.

phoare ntt1_w_87 (a : int) (P : poly) (B : int) (_m : global_mem_t) :
  [ UMldsa87.f_poly_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\
      0 <= B /\ B + qB < 2147483648 /\ reps (coefs_at _m a) P (-B) B
      ==> reps (coefs_at Glob.mem a) (ntt P) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (ntt1_87 (coefs_at _m a) a0 _m B).
skip => &hr [#] -> <- -> -> h1 h2 h3 /reps_cbnd [h4 h5] /=; rewrite /okp h1 h2 h3 h5 /=.
by move=> mem safe [#] h6 h7 hf ->; rewrite reps_cbnd h6 h4 h7 /=; apply hf.
qed.

phoare pw_w_87 (c a b : int) (P Q : poly) (A B : int) (_m : global_mem_t) :
  [ UMldsa87.f_poly_pointwise_montgomery :
      to_uint v_c = c /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      c + 1024 <= 18446744073709551616 /\ a + 1024 <= 18446744073709551616 /\ b + 1024 <= 18446744073709551616 /\
      disjN c 1024 a 1024 /\ disjN c 1024 b 1024 /\ 0 <= A /\ 0 <= B /\ A * B < 2147483648 * q /\
      reps (coefs_at _m a) P (-A) A /\ reps (coefs_at _m b) Q (-B) B
      ==> liftm_wpoly (coefs_at Glob.mem c) = basemul Q P /\ cbnd (coefs_at Glob.mem c) (q - 1) /\
          frameN _m Glob.mem c 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (pw_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> <- <- <- -> -> h1 h2 h3 h4 h5 h6 h7 h8 /reps_cbnd [e1 b1] /reps_cbnd [e2 b2] /=.
rewrite /okp /sepN h1 h2 h3 h4 h5 /= => mem safe [#] -> hf ->.
have [-> h9] := pw_lift _ _ A B b1 b2 h6 h7 h8.
by rewrite e1 e2 basemulC h9 /=; apply hf.
qed.

phoare zpk_w_87 (r a : int) (P : poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyz_pack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\
      r + 640 <= 18446744073709551616 /\ disjN r 640 a 1024 /\ reps (coefs_at _m a) P (-524287) 524288
      ==> bytes Glob.mem r 640 = MLDSA87.BitPack P (Params87.gamma1 - 1) Params87.gamma1 /\
          frameN _m Glob.mem r 640 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyz_pack_87 r0 a0 _m P).
by skip => &hr [#] -> -> <- <- -> -> h1 h2 h3 h4 /=; rewrite /okp h1 h2 h3 h4.
qed.

phoare phk_w_87 (r a : int) (H : MLDSA87.PolyKVec.polykvec) (_m : global_mem_t) :
  [ UMldsa87.f_pack_h :
      to_uint v_r = r /\ to_uint v_h = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\
      r + 83 <= 18446744073709551616 /\ disjN r 83 a 8192 /\ vr _m a 8 (kv_87 H) 0 1 /\ vweight 8 (kv_87 H) <= 75
      ==> bytes Glob.mem r 83 = hbp 8 75 (fun i j => (kv_87 H i).[j] = Zq.one) /\ frameN _m Glob.mem r 83 /\
          UGhost.safe ] = 1%r.
proof.
bypr => &m0 h; move: h => /= [#] h1 h2 h3 h4 h5 h6 h7 h8 h9.
have <- : Pr[MLDSA87.HintPackUnpack.hintBitPack(H) @ &m0 : res = hbp 8 75 (fun i j => (kv_87 H i).[j] = Zq.one)] = 1%r
  by byphoare (hintBitPack_87 H).
byequiv (: to_uint v_r{1} = r /\ to_uint v_h{1} = a /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ h{2} = H ==>
  bytes Glob.mem{1} r 83 = res{2} /\ frameN _m Glob.mem{1} r 83 /\ UGhost.safe{1}) => //.
proc *; exists* v_r{1}, v_h{1}; elim* => r0 a0; call (pack_h_87 r0 a0 _m H).
skip => &1 &2 [#] -> -> er ea -> hs -> /=; rewrite /okv er ea h5 h6 h7 hs /=.
by split; [move=> j hj; apply (vrP _ _ _ _ _ _ _ h8 hj) | apply h9].
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

phoare ueta_w_65 (r a : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyeta_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 128 <= 18446744073709551616 /\ disjN r 1024 a 128 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA65.BitUnpack (bytes _m a 128) Params65.Eta Params65.Eta) (-11) 4 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyeta_unpack_65 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare ut0_w_65 (r a : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyt0_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 416 <= 18446744073709551616 /\ disjN r 1024 a 416 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA65.BitUnpack (bytes _m a 416) 4095 4096) (-4095) 4096 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyt0_unpack_65 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare nttl_w_65 (a : int) (V : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 5120 <= 18446744073709551616 /\
      0 <= B /\ B + qB < 2147483648 /\ vr _m a 5 V (-B) B
      ==> vr Glob.mem a 5 (fun j => ntt (V j)) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 5120 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_ntt_65 a0 _m B).
skip => &hr [#] -> <- -> -> h1 hB0 hB1 h /=; split.
+ rewrite /okv h1 hB0 hB1 /bndk /= => j hj; have /reps_cbnd [] := vrP _ _ _ _ _ _ _ h hj; done.
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have /reps_cbnd [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare invl_w_65 (a : int) (D : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_invntt_tomont :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 5120 <= 18446744073709551616 /\ B <= 8388607 /\ vm _m a 5 D B
      ==> vr Glob.mem a 5 (fun j => invntt (D j)) (-4211197) 4211197 /\ frameN _m Glob.mem a 5120 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_invntt_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 hB h /=; split.
+ rewrite /okv h1 /bndk /= => j hj i hi; have [_ h2] := vmP _ _ _ _ _ _ h hj; have := h2 i hi; smt().
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have [-> _] := vmP _ _ _ _ _ _ h hj.
qed.

phoare rdcl_w_65 (a lo hi : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_reduce :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 5120 <= 18446744073709551616 /\ vr _m a 5 V lo hi
      ==> vr Glob.mem a 5 V (-6283009) 6283009 /\ frameN _m Glob.mem a 5120 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyvecl_reduce_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
apply vrI => j hj; rewrite reps_cbnd h3 //; have [-> h4] := red_lift (vec_at _m (to_uint v_a{hr}) j).
by have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare chkl_w_65 (a b B : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_chknorm :
      to_uint v_v = a /\ v_B = W64.of_int b /\ Glob.mem = _m /\ UGhost.safe /\ a + 5120 <= 18446744073709551616 /\
      0 <= b <= 1047552 /\ B <= 7332865 /\ vr _m a 5 V (-B) B
      ==> res = W64.of_int (b2i (!forall j, 0 <= j < 5 => infnorm_lt (V j) b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_v; elim* => a0; call (polyvecl_chknorm_65 a0 b _m).
skip => &hr [#] -> <- -> -> -> h1 h2 h3 h4 h /=; split.
+ rewrite /okv h1 /=; split; first by smt().
  by move=> j hj i hi; have [_ h5] := vrP _ _ _ _ _ _ _ h hj; have := h5 i hi; smt().
move=> _ r safe [#] -> -> /=; congr; congr; rewrite eq_iff; split; apply contra => h5 j hj.
+ by have [-> _] := vrP _ _ _ _ _ _ _ h hj; apply h5.
by have := h5 j hj; have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare nttk_w_65 (a : int) (V : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\
      0 <= B /\ B + qB < 2147483648 /\ vr _m a 6 V (-B) B
      ==> vr Glob.mem a 6 (fun j => ntt (V j)) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_ntt_65 a0 _m B).
skip => &hr [#] -> <- -> -> h1 hB0 hB1 h /=; split.
+ rewrite /okv h1 hB0 hB1 /bndk /= => j hj; have /reps_cbnd [] := vrP _ _ _ _ _ _ _ h hj; done.
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have /reps_cbnd [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare invk_w_65 (a : int) (D : int -> poly) (B : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_invntt_tomont :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\ B <= 8388607 /\ vm _m a 6 D B
      ==> vr Glob.mem a 6 (fun j => invntt (D j)) (-4211197) 4211197 /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_invntt_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 hB h /=; split.
+ rewrite /okv h1 /bndk /= => j hj i hi; have [_ h2] := vmP _ _ _ _ _ _ h hj; have := h2 i hi; smt().
move=> _ mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd; have [-> h4] := h2 j hj; split; last by apply h4.
by have [-> _] := vmP _ _ _ _ _ _ h hj.
qed.

phoare rdck_w_65 (a lo hi : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_reduce :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\ vr _m a 6 V lo hi
      ==> vr Glob.mem a 6 V (-6283009) 6283009 /\ frameN _m Glob.mem a 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_reduce_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h3 hf ->; split; last by apply hf.
apply vrI => j hj; rewrite reps_cbnd h3 //; have [-> h4] := red_lift (vec_at _m (to_uint v_a{hr}) j).
by have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare chkk_w_65 (a b B : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_chknorm :
      to_uint v_v = a /\ v_B = W64.of_int b /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\
      0 <= b <= 1047552 /\ B <= 7332865 /\ vr _m a 6 V (-B) B
      ==> res = W64.of_int (b2i (!forall j, 0 <= j < 6 => infnorm_lt (V j) b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_v; elim* => a0; call (polyveck_chknorm_65 a0 b _m).
skip => &hr [#] -> <- -> -> -> h1 h2 h3 h4 h /=; split.
+ rewrite /okv h1 /=; split; first by smt().
  by move=> j hj i hi; have [_ h5] := vrP _ _ _ _ _ _ _ h hj; have := h5 i hi; smt().
move=> _ r safe [#] -> -> /=; congr; congr; rewrite eq_iff; split; apply contra => h5 j hj.
+ by have [-> _] := vrP _ _ _ _ _ _ _ h hj; apply h5.
by have := h5 j hj; have [-> _] := vrP _ _ _ _ _ _ _ h hj.
qed.

phoare addl_w_65 (a b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_add :
      to_uint v_c = a /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      a + 5120 <= 18446744073709551616 /\ b + 5120 <= 18446744073709551616 /\ disjN a 5120 b 5120 /\ B + C < 2147483648 /\
      vr _m a 5 V (-B) B /\ vr _m b 5 W (-C) C
      ==> vr Glob.mem a 5 (fun j => W j &+ V j) (-(B + C)) (B + C) /\ frameN _m Glob.mem a 5120 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyvecl_add_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h5 // /wadd.
have /reps_cbnd [e1 b1] := vrP _ _ _ _ _ _ _ hV hj; have /reps_cbnd [e2 b2] := vrP _ _ _ _ _ _ _ hW hj.
have [-> h6] := add_lift _ _ B C b1 b2 h4; rewrite e1 e2; split => //.
by apply/Array256.ext_eq => i hi; rewrite !poly_addE // ZModpRing.addrC.
qed.

phoare subk_w_65 (c a b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_sub :
      to_uint v_c = c /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      c + 6144 <= 18446744073709551616 /\ a + 6144 <= 18446744073709551616 /\ b + 6144 <= 18446744073709551616 /\
      disjN c 6144 a 6144 /\ disjN c 6144 b 6144 /\ B + C < 2147483648 /\
      vr _m a 6 V (-B) B /\ vr _m b 6 W (-C) C
      ==> vr Glob.mem c 6 (fun j => V j &+ (&-) (W j)) (-(B + C)) (B + C) /\ frameN _m Glob.mem c 6144 /\
          UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 h5 h6 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 h4 h5 /=.
move=> mem safe [#] h7 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h7 // /wsub.
have /reps_cbnd [e1 b1] := vrP _ _ _ _ _ _ _ hV hj; have /reps_cbnd [e2 b2] := vrP _ _ _ _ _ _ _ hW hj.
by have [-> h8] := sub_lift _ _ B C b1 b2 h6; rewrite e1 e2.
qed.
phoare unis_w_65 (a d r c : int) (k : MLDSA65.BytesSK.t) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (256 * r + c) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 32 <= 18446744073709551616 /\
      1360 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1360) 1360 /\ disjN d 32 (to_uint _sp - 1360) 1360 /\
      0 <= r < 6 /\ 0 <= c < 5 /\ bytes _m d 32 = MLDSA65.Bytes32.to_list (skD_65 k).`1
      ==>
      reps (coefs_at Glob.mem a) (MLDSA65.KLMatrix."_.[_]" (gA_65 k) (r * 5 + c)) 0 8380416 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_65 a0 d0 _sp (256 * r + c) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hr0 hr1 hc0 hc1 hb /=.
have e : MLDSA65.rejNTTPoly (rho34_65 _m (to_uint v_seed{hr}) (256 * r + c)) =
    MLDSA65.KLMatrix."_.[_]" (gA_65 k) (r * 5 + c).
+ rewrite -expandA_65 // /gA_65; congr; congr.
  by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 32 =
      MLDSA65.Bytes32.to_list (skD_65 k).`1) 1:-hb // MLDSA65.Bytes32.to_listK.
rewrite h1 h2 h3 h4 h5 -e //=; smt().
qed.

phoare gam_w_65 (a d n i : int) k u r (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform_gamma1 :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (n * 5 + i) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 64 <= 18446744073709551616 /\
      1152 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1152) 1152 /\ disjN d 64 (to_uint _sp - 1152) 1152 /\
      0 <= n /\ n * 5 + 5 <= 65536 /\ 0 <= i < 5 /\ bytes _m d 64 = MLDSA65.Bytes64.to_list (gR_65 k u r)
      ==>
      reps (coefs_at Glob.mem a) (lv_65 (gy_65 k u r n) i) (-524287) 524288 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1152) 1152 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_gamma1_65 a0 d0 _sp (n * 5 + i) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hn0 hn1 hi0 hi1 hb /=.
have e := expandMask_65 _m (to_uint v_seed{hr}) (n * 5) i _ _ _; 1..3: smt().
have e2 : MLDSA65.Bytes64.of_list (mbytes _m (to_uint v_seed{hr}) 64) = gR_65 k u r.
+ by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 64 =
    MLDSA65.Bytes64.to_list (gR_65 k u r)) 1:-hb // MLDSA65.Bytes64.to_listK.
rewrite h1 h2 h3 h4 h5 -e e2 /gy_65 //=; smt().
qed.

(* row r of A y in the NTT domain                                             *)
op gD_65 k u r (n i : int) : poly =
    MLDSA65.ntt_dotp (MLDSA65.PolyMat.row (gA_65 k) i) (MLDSA65.PolyLVec.nttv (gy_65 k u r n)).

lemma gD_w_65 k u r n i : 0 <= i < 6 => invntt (gD_65 k u r n i) = kv_65 (gw_65 k u r n) i.
proof.
by move=> hi; rewrite /gw_65 /MLDSA65.PolyKVec.invnttv MLDSA65.KArray.mapiE // /MLDSA65.ntt_mulmxv MLDSA65.KArray.initiE.
qed.

phoare accs_w_65 (c u v i : int) k mu r (n B : int) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (i * 5) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (i * 5) + 5120 <= 18446744073709551616 /\ v + 5120 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (i * 5)) 5120 /\ disjN c 1024 v 5120 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (i * 5)) 5120 /\ disjN (to_uint _sp - 1072) 1072 v 5120 /\
      0 <= i < 6 /\ 0 <= B <= 1073741824 /\
      vr _m u 30 (fun j => MLDSA65.KLMatrix."_.[_]" (gA_65 k) j) 0 8380416 /\
          vr _m v 5 (fun j => ntt (lv_65 (gy_65 k mu r n) j)) (-B) B
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = gD_65 k mu r n i /\ cbnd (coefs_at Glob.mem c) (5 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_u, v_v; elim* => c0 u0 v0; call (polyvecl_acc_65 c0 u0 v0 _sp _m 8380416 B).
skip => &hr [#] -> -> -> <- hu <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hr0 hr1 hB0 hB1 hA hH /=.
have hv: forall t, vec_at _m (u + 1024 * (i * 5)) t = vec_at _m u (i * 5 + t).
+ by move=> t; rewrite /vec_at; congr; ring.
rewrite /okp /okv h1 h3 h4 hu /= d1 d2 d3 d4 d5 h2 /=; split.
+ rewrite /bndk; do 2! (split; first by smt()).
  split => t ht; last by have /reps_cbnd [] := vrP _ _ _ _ _ _ t hH ht.
  move=> z hz; rewrite hv; have [_ h] := vrP _ _ _ _ _ _ (i * 5 + t) hA _; first by smt().
  by have := h z hz; smt().
move=> _ mem safe s [#] h5 h6 hf -> ->; rewrite h5 h6 /=; split; last by apply hf.
rewrite /gD_65 /dotk /MLDSA65.ntt_dotp; apply eq_in_foldr => // t /mem_iota ht; apply fun_ext => a /=; congr.
have ht' : 0 <= t < 5 by move: ht => /=.
rewrite /pwk hv; have [-> _] := vrP _ _ _ _ _ _ (i * 5 + t) hA _; first by smt().
have [-> _] := vrP _ _ _ _ _ _ t hH ht'.
by rewrite /MLDSA65.PolyMat.row MLDSA65.LArray.initiE 1:ht' /= /MLDSA65.PolyLVec.nttv MLDSA65.LArray.mapiE 1:ht'.
qed.

hoare accs_h_65 (c u v i : int) k mu r (n B : int) (_sp : W64.t) (_m : global_mem_t) :
  UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (i * 5) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (i * 5) + 5120 <= 18446744073709551616 /\ v + 5120 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (i * 5)) 5120 /\ disjN c 1024 v 5120 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (i * 5)) 5120 /\ disjN (to_uint _sp - 1072) 1072 v 5120 /\
      0 <= i < 6 /\ 0 <= B <= 1073741824 /\
      vr _m u 30 (fun j => MLDSA65.KLMatrix."_.[_]" (gA_65 k) j) 0 8380416 /\
          vr _m v 5 (fun j => ntt (lv_65 (gy_65 k mu r n) j)) (-B) B
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = gD_65 k mu r n i /\ cbnd (coefs_at Glob.mem c) (5 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof. by conseq (accs_w_65 c u v i k mu r n B _sp _m). qed.

phoare dec_w_65 (a1 a0 a : int) (W : MLDSA65.PolyKVec.polykvec) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_decompose :
      to_uint v_v1 = a1 /\ to_uint v_v0 = a0 /\ to_uint v_v = a /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      a1 + 6144 <= 18446744073709551616 /\ a0 + 6144 <= 18446744073709551616 /\ a + 6144 <= 18446744073709551616 /\
      112 <= to_uint _sp /\ disjN a1 6144 a0 6144 /\ disjN a1 6144 a 6144 /\ disjN a0 6144 a 6144 /\
      disjN (to_uint _sp - 112) 112 a1 6144 /\ disjN (to_uint _sp - 112) 112 a0 6144 /\
          disjN (to_uint _sp - 112) 112 a 6144 /\
      vr _m a 6 (kv_65 W) 0 8380416
      ==> vr Glob.mem a1 6 (kv_65 (MLDSA65.PolyKVec.polykvec_HighBits W)) 0 15 /\
          vr Glob.mem a0 6 (kv_65 (MLDSA65.PolyKVec.polykvec_LowBits W)) (-261888) 261888 /\
          frL _m Glob.mem [(a1, 6144); (a0, 6144); (to_uint _sp - 112, 112)] /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_v1, v_v0, v_v; elim* => c1 c0 c; call (polyveck_decompose_65 c1 c0 c _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 hv /=; split.
+ rewrite /vpre2 /okv h1 h2 h3 h4 /= d1 d2 d3 d4 d5 d6 /= => j hj i hi.
  by have [_ h] := vrP _ _ _ _ _ _ _ hv hj; have := h i hi; smt().
move=> _ mem safe s [#] h5 hf -> ->; split.
+ apply vrI => j hj; have [h6 _] := h5 j hj; have [e _] := vrP _ _ _ _ _ _ _ hv hj; move: h6; rewrite e.
  by rewrite /MLDSA65.PolyKVec.polykvec_HighBits MLDSA65.KArray.mapiE.
split.
+ apply vrI => j hj; have [_ h6] := h5 j hj; have [e _] := vrP _ _ _ _ _ _ _ hv hj; move: h6; rewrite e.
  by rewrite /MLDSA65.PolyKVec.polykvec_LowBits MLDSA65.KArray.mapiE.
by move=> y; rewrite /outs /= => hy; apply hf; rewrite /vrg2 /outN /#.
qed.

phoare pw1_w_65 (r a : int) (W : MLDSA65.PolyKVec.polykvec) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_pack_w1 :
      to_uint v_r = r /\ to_uint v_w1 = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\
      r + 768 <= 18446744073709551616 /\ disjN r 768 a 6144 /\ vr _m a 6 (kv_65 W) 0 15
      ==> bytes Glob.mem r 768 = MLDSA65.BytesW1.to_list (MLDSA65.w1Encode W) /\ frameN _m Glob.mem r 768 /\
          UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_w1; elim* => r0 a0; call (polyveck_pack_w1_65 r0 a0 _m W).
skip => &hr [#] -> -> <- <- -> -> h1 h2 h3 h4 /=; rewrite /okv h1 h2 h3 /= => j hj.
by apply (vrP _ _ _ _ _ _ _ h4 hj).
qed.

phoare chl_w_65 (c d : int) (ct : MLDSA65.BytesCT.t) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_challenge :
      to_uint v_c = c /\ to_uint v_seed = d /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      c + 1024 <= 18446744073709551616 /\ d + 48 <= 18446744073709551616 /\ 560 <= to_uint _sp /\
      disjN c 1024 (to_uint _sp - 560) 560 /\ disjN d 48 (to_uint _sp - 560) 560 /\
      bytes _m d 48 = MLDSA65.BytesCT.to_list ct
      ==> reps (coefs_at Glob.mem c) (MLDSA65.sampleInBall ct).`1 (-1) 1 /\
          fr2 _m Glob.mem c 1024 (to_uint _sp - 560) 560 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_seed; elim* => c0 d0; call (poly_challenge_65 c0 d0 _sp _m).
skip => &hr [#] -> -> <- <- -> -> -> h1 h2 h3 h4 h5 h6 /=; rewrite h1 h2 h3 h4 h5 /=.
rewrite (_ : MLDSA65.BytesCT.of_list (mbytes _m (to_uint v_seed{hr}) 48) = ct) //.
by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 48 = MLDSA65.BytesCT.to_list ct) 1:-h6 // MLDSA65.BytesCT.to_listK.
qed.

phoare ntt1_65 (P : wpoly) (_a : W64.t) (_m : global_mem_t) (B : int) :
  [ UMldsa65.f_mldsa65_poly_ntt :
    v_a = _a /\ okp _a /\ Glob.mem = _m /\ coefs_at _m (to_uint _a) = P /\
    0 <= B /\ B + qB < 2147483648 /\ cbnd P B /\ UGhost.safe
    ==>
    lifts_wpoly (coefs_at Glob.mem (to_uint _a)) = ntt (lifts_wpoly P) /\
    cbnd (coefs_at Glob.mem (to_uint _a)) (B + qB) /\ frame32 _m Glob.mem (to_uint _a) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_ntt_65 (ntt1_87 P _a _m B) => /#. qed.

phoare ntt1_w_65 (a : int) (P : poly) (B : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_ntt :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\
      0 <= B /\ B + qB < 2147483648 /\ reps (coefs_at _m a) P (-B) B
      ==> reps (coefs_at Glob.mem a) (ntt P) (-(B + qB)) (B + qB) /\ frameN _m Glob.mem a 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (ntt1_65 (coefs_at _m a) a0 _m B).
skip => &hr [#] -> <- -> -> h1 h2 h3 /reps_cbnd [h4 h5] /=; rewrite /okp h1 h2 h3 h5 /=.
by move=> mem safe [#] h6 h7 hf ->; rewrite reps_cbnd h6 h4 h7 /=; apply hf.
qed.

phoare pw_w_65 (c a b : int) (P Q : poly) (A B : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_poly_pointwise_montgomery :
      to_uint v_c = c /\ to_uint v_a = a /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      c + 1024 <= 18446744073709551616 /\ a + 1024 <= 18446744073709551616 /\ b + 1024 <= 18446744073709551616 /\
      disjN c 1024 a 1024 /\ disjN c 1024 b 1024 /\ 0 <= A /\ 0 <= B /\ A * B < 2147483648 * q /\
      reps (coefs_at _m a) P (-A) A /\ reps (coefs_at _m b) Q (-B) B
      ==> liftm_wpoly (coefs_at Glob.mem c) = basemul Q P /\ cbnd (coefs_at Glob.mem c) (q - 1) /\
          frameN _m Glob.mem c 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (pw_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> <- <- <- -> -> h1 h2 h3 h4 h5 h6 h7 h8 /reps_cbnd [e1 b1] /reps_cbnd [e2 b2] /=.
rewrite /okp /sepN h1 h2 h3 h4 h5 /= => mem safe [#] -> hf ->.
have [-> h9] := pw_lift _ _ A B b1 b2 h6 h7 h8.
by rewrite e1 e2 basemulC h9 /=; apply hf.
qed.

phoare zpk_w_65 (r a : int) (P : poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyz_pack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\
      r + 640 <= 18446744073709551616 /\ disjN r 640 a 1024 /\ reps (coefs_at _m a) P (-524287) 524288
      ==> bytes Glob.mem r 640 = MLDSA65.BitPack P (Params65.gamma1 - 1) Params65.gamma1 /\
          frameN _m Glob.mem r 640 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyz_pack_65 r0 a0 _m P).
by skip => &hr [#] -> -> <- <- -> -> h1 h2 h3 h4 /=; rewrite /okp h1 h2 h3 h4.
qed.

phoare phk_w_65 (r a : int) (H : MLDSA65.PolyKVec.polykvec) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_pack_h :
      to_uint v_r = r /\ to_uint v_h = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\
      r + 61 <= 18446744073709551616 /\ disjN r 61 a 6144 /\ vr _m a 6 (kv_65 H) 0 1 /\ vweight 6 (kv_65 H) <= 55
      ==> bytes Glob.mem r 61 = hbp 6 55 (fun i j => (kv_65 H i).[j] = Zq.one) /\ frameN _m Glob.mem r 61 /\
          UGhost.safe ] = 1%r.
proof.
bypr => &m0 h; move: h => /= [#] h1 h2 h3 h4 h5 h6 h7 h8 h9.
have <- : Pr[MLDSA65.HintPackUnpack.hintBitPack(H) @ &m0 : res = hbp 6 55 (fun i j => (kv_65 H i).[j] = Zq.one)] = 1%r
  by byphoare (hintBitPack_65 H).
byequiv (: to_uint v_r{1} = r /\ to_uint v_h{1} = a /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ h{2} = H ==>
  bytes Glob.mem{1} r 61 = res{2} /\ frameN _m Glob.mem{1} r 61 /\ UGhost.safe{1}) => //.
proc *; exists* v_r{1}, v_h{1}; elim* => r0 a0; call (pack_h_65 r0 a0 _m H).
skip => &1 &2 [#] -> -> er ea -> hs -> /=; rewrite /okv er ea h5 h6 h7 hs /=.
by split; [move=> j hj; apply (vrP _ _ _ _ _ _ _ h8 hj) | apply h9].
qed.
