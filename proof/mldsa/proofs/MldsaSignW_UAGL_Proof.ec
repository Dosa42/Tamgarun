(*
UAGL ─ MldsaSignW_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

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

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaSignW_UAGL_Proof.ec ◇
║  kapsam ─ 49846 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a755c3ae8bee35cfec64244f1bbc2e97062c7ce9ff1ba4ab7e46388a5320d28c55a079980c82dfa8349c2de47087fb9e2fcb6ad75dc9ef5324d8beb8a870de06
║
║  84f4c89a8326493a4b80e3da8293f77eb80d26727a4c858e845a5c55b9a292f07edbf3e44160db11048438713482f1c65262fb3bf77f1268812fcf1940b03a73
║  f97e90f6d3cb81e58eddcb62f98ad9c10827318f0943e3dfea779e568287142216c7ae3b76814dc2767422efc428bc11044156293cfaed0cb72c3cd4460df9ba
║  66b56dd4d6d6188cbe1fd5e56504397d1abf7cb9515ccf1c2af194fd56498feb6310da2575ac84048e93c859d14712d492d4860ebca3c593a5c72df90931cd80
║  aef33aca6b32f91869c054cb9c35b3ecc40cd34d9f0b2c99a4f25cf0cb1651aae13f4f9141e433c4c6c3d63c5af64668df20c3311134a7fa73745e8e0767b704
║  03d6371fa3d4dcfcaa0bd12d0810484ef7df148bd88e40f8ac26d14db6c694843db8612c207e22e5299e657d2341829c17973756f9be89df310b15c834cf7a76
║  65722a400fe220d1e42bde7d171a37764ff08e0fc2efcf2fa5e0c25f8b70b4f8bf9ee4b4b16e16403a0a6a13089907cc3d771ec4ad43e7befb0a580fc657aba5
║  ace27c5e55c99cd5198e118b542ecfdbee6491da2854a7d84890f76f784402ba09920f4bddb4325cc36c8e1bffcbbe6b06164085afbf5000770a9aa431f7b381
║  421818f77fd8188bdd149eabea96830764ece80de909c9a6b118f3bf6c82907654a41464331df8cc0ca3c8999b3063f02c3a8bc0f4e54fc78e32cbf62d4125dd
║  f0da99823e15fd253d98ff7b90db7a8304cee88ffb339041b6f87147c66eeec1a643334b120f3fcd1ccff4a2299109e003163a13893c98ea0d143f63bc39f468
║  75ddeb6e1b506cf323e69943f616304897947ed3a3b31c00d6db3acb99e266551f59be90681ab3dc6b2cdbcb6295fbce0b04ebd9187003791a41a0029bbbec0a
║  53e6bb51ef360d0fbcc7d576a520f08439a8048f310751412eca6dcc1b6c65f8729917213003f348d91a2cef391f84938ad5fc31d9874eb6182d35d1dfc3a38a
║  d6a21ea38218b89476578b55085f7167a389e276634ff317ce2d1ed8de1afacb41793322f12691044ab0ae5f648788ee8f5bad2650373e6909e7d611c8ef8f2a
║  cd972984cb1dbc02a84f35c20f4138cb9588e54de0180b95b63333de208679524b0841774c4cfc5a1a24d8c7374ff2171b3f570553ca50a0908d13be4bc1a488
║  f84cdbb1b374e3db526bdb2cfeee424545d64a8d4c763cde7ac06015167fb466d942e93704f0379994787adbc42cd6ec958a3d14dee20660dff5935362d9d45c
║  0df8d978acef23a68a067f213912275ecaea54868c68d5f20103cc33fd5cf147d4a49d635fc6c8886451ff530869efd8bc465a39c924999bb25e0f1026362e6d
║  8434e8c0c0957fb5b257a0c284401bf8e3a174ccabaf5ca34baa650e0e1a8d93c4ea72ea24adadfb57a0c8fd2887ae4175effee419e1fb62173bf40a8c9865cb
║  e48f75ff6ad96d09523015f0a545183f6040a307a6aa576a5a195c2f4bd6630cb31760c9145328c2b05f2c7e7525a390c22d939281d31daa41aa45dc70573939
║  8a84ea53f15edc9faec34d10e30b34f330366265f7d524066b39c8cd3fe7acb246c12aaa75d255803faf7137d56373ec02b822b42c22026d74fd8764f18ce6a5
║  02fdc985c73e9b7bd4af129c7d6e3b0abc4b741365192ee1a1d923e604c3c69990d540b70091c64c3155b01c0923b6ab0f0082d2a6ef75d92ca3c9a36058bc08
║  49bd165cae947146a307729af03692cf8276ff6c5d5992044fe4168f2b1c1ca1f714d6bc77df893ce2da4e1968ed057095ff01509b442c19eb51656cd79e68f8
║  5b886ab25f6097a15068dcb157ca296c09ebdab5f3f3e6861b48fba1f7073d7ceffcbeed52379758364fc4907563ac84af15365e4e21ad50e6cc3a24de532efc
║  fe5d16318f8eac91e7ae264e89f92fcec0b4d49adef7bbaece920e7d45c7d77500d05d2929ec5c1d69c81b3019921d0130557624795d7ef925339eb746f096ea
║  b099168b4e395d30bc65e92e5efc7c37f2a2486c23b14dfdc5fa513f342a401c540f5d92de4dbcbd18f24d8840913f96661ebe77284a498cae3cd4983d833cd6
║  704619033017ce1cb6c620414d571f0dd12e43525babc796b0f70532551f7b7ef1147ced4308b37965beb05e6ca50d34ded92e0d74da0f0a987387747d97e67e
║  d56a49d3e80c7c6a1956b2368e51af6e006234deef4947dc410926f1791d12dbbaa7e16ee8ac81d7defba063b755932e4dffc36d3e78633610b69b09ee13811c
║  5f080c364383314c7a252e6fb0cb8e003fa6fb038755e174e941d3962c314ce7067f2d61d85fe29eb526903cdac5f3d999e61eac32284ebd33cbf2c65d2852a5
║  20a2e48e25e10fe33f2e92a41a5d5ff8ca1cd9c5e26abfb742bd672e06dd603e8d693174a31b3b67a7864aaaf36cf526fdaf29038d8262ba3e987814504ff166
║  eedd238cc543346c4bc09c897438dc64eed99bdd836ddab309bc69d2480ec3ca3511371dce1c70cc2745107841416a79b904966aca2b609510916ac13e6531de
║  215a0ef42b18329a32f8df38eea2f740e680a22a7d59eb765c2740f3c3a54b9463cce0d619887eccf8a74589610ad1c57c89d35c71749042fcd6130807fc007e
║  6d464cd2895ded948b5d5e33776a8ff481290592fba475403bb1d2892aff99d43f40c665f47b7eef82bc3250053dd6e173269b07ff12e6c303f922dd0d809e5a
║  50072b890be95edcd4f7c99c9bd8f38eea873665310a1f414dee3abda902996ab3c79c217706cae02d6965aa145105b70a744a734ddb2913ecbb3b013e754c41
║  89b43f509abcc397ffc093405c9fdfe2b9f5df4174bb293dc7989530097d00154fbb23e37195360eae0549daf518e0ac0af91275ff31e31f81048f8e4e8fa426
║  f7bd140ae1bdc63e5a8f75019a271e4ed26f3cec1fad37bb6f081c9ba9d65b386e8be889e6481916528e18132078ff8137de247e920db80fdf59664a2c0d9ea2
║  6b9e672ff8cfe3f8780aa9b9322d3b98597de71edf09c1a9ee9fc7c89ef48c24498e3903b1d5c2a3121ddac7095b5d8fab3057c01015dae78d9a8251bdb199f1
║  1a4c18c2189c84a525f30e9f00eeca434f8d106a5afd5b33de3bb88e5e0e7f7cf51c64beaad629a8b715f74eee53d9fdf4607795787be4e3c27979e7c0a26e2b
║  51346a80c4cd579d08fa50a2e9b22c731dfcb36c4b08495b5667992aa5070c062667b6f89bc0ec3451076f8819b88f9c2096bd4c263b37c1d135d1dca045dbd5
║  5382569f1200b844e0f3b5e8ca692df1f4aaa8d9a524e40aa10c4d5592db0e96ffd6e49781b1c13966bb7bba689a4aad51525feb6be9b1a7ff4203e4c7072d98
║  b6588f500217771c6128dfdb102966da2cf7a2da6e8fa8b4cc808cfdc394573667aaec5bcc5b88bcedb334495d0dc3ca746d7d8c61a5b815c022a37570b546af
║  e15c6fb5f03e64939402677596c467814e52b7ecfb49c0fd5da6ef4bdb9309587b472c7f596e44df642e9bbfd1ef410732c106fe13faa3200a9b1e66840e9f2c
║  f13cc0c743484a5f09d4bc4d84fbbb5c78f67f73c30a933ea96370de9a0f39fe24f80f96baf5a557908defd1c3b8c7681a15e00c3d07292814b165ef595ee607
║  4fcab25f8b6db8848e3c1cd1829c21de5c2ce0534f9cf61fc40f8e9ce613fd6a95132ee85b61a8fcbe5cf67bf7ba45d7fe656132453adec1c74b6a2f8b164977
║  81a26d0163eb8109c0a13aea36cf71a2a9a32ca6d8f803f631547c66970508c5b66764450dbce12a36c77d1ba4d6056b85b2f027b0290c5d387b2caadf0502e4
║  b43fceab91e31392626fd9abd11fb2162b897880bf81e318605037941adef4ec154cbafbcb634e79d648a38b4c23876e594c3d1942dff49f77d8b56c7f0641a3
║  70249c517183f1968a92671c150db6477b170948b540f609e82623f9fb679cec9b2d0246df178b54669d7dd5924897ecf69ec83d670545819316feb9d946164d
║  a7788325ea295c2d509b37fcb8dcb48c525ed1302e398d8266abacdd500952e9fa70c3e14145793b7fff833c970215e7ec21a7af09ee090fe2aa678710226bf8
║  dbd52ada39fbe459b2fdfe50cca884109475aa438b02bf06a9d05ffcda74dafc0a49252ba93512f8c8de6463fe21f8512e0e0484ffd4f3acebbb7806f76f46b7
║  98d9aba3ac2c3073bdf9bb03f1b72c5466c8ce5f2785f9c7d71ae21a2845c5149fea6f7f26ea5899309e41c68a40b97a043a94db9ccaf216fa17b772c0e41d73
║  c38b56e48fbf18a04a891162f4331320c41a06f882075f94ff3b0c60021941c4d82ae48ba65c1a2c4c6ba21200d7b0523789dadc21255f2c3613c25e2cdd89c9
║  b604f2f16522ed80b8b4d4a9660a3fb71f1339142310eb4adcd4cd65ad7de9bee4248e914a321c0016bc786c7d5b6c0a43662f5eae448c9a82937a7ab44f4d49
║  aa1dc837f11d1eb76bfd2b52d10e0c412431e2f9ae23cb630eae3303c50038ea75e81364a502293f72143463d9612586b0071483253d5d218abff247e32d0edc
║  8c2a875d0b3e68503bd39a2f217aa0c0bc821c3cd876ca542955c4bc6b04d6de394fcd137511054ddb872191c4c77b92710be6e89b5160272b052aea3fc8acb4
║  5121b0365830b6f99ebf3fc29fd2db515522c2e8a5bd07aaf7cbe0ceeb6bd64865d446a4fe73d412591f4d3993bf2b8ae48051221a4f1f4d8928666af26bdfd0
║  c7be37aff9831fbfcf5eaa3ce6281d290e7293c7509e43dcf6d51d7fb856905107178b9c4c5368b415b8abf7bcbddf7f3eb6a5d192556763105cad2daae6b2ad
║  bc246b1bf5c21e6d6bfca4cd1ca40b59ef4c3819175cf27536fc6124f0b1d23de86730c3b6405e277e793e7a2ce7d90283a96f8fb71eaca9eae0e161ef08d49e
║  1e43073cee0e614386aa06844f887f1788a2ddfb2ad34ee56cc5687b45675f2090f0c2073409937ad99cd8a0992f962bc48a0101ce1c0b09f86c98b4ce7c8cf7
║  7fefaed4903f2788b97d51a3bca07a75507a0f7dc60ff2146e52f897dd129bee5281efef4bccf43a2181976a16c920182de0fcf022f8013e9ab464a5a68eb9d5
║  65a901ae207ce5fadfbac7d866526df91bf204bd45bbb33378a96f5c77fe4ccf192d157b9bb154bfc64c696632842153abfc14e01e7fd4528bc0d4782ab7d0bd
║  fb602c53a5ba56d2931fc298f9c90fa9aeb9c2b9fc865f6e2244ad3f14565d55736873d5788dde646d5818ecce9fa4849e3855dea395c4ff0e2d8eea639fd6fd
║  c89e3c48ec5db233b8799cf812585ae0ba1976a4e23d3c18b662615cf640d6c5689e93a9bb49678860f89e90d3841617aeb6a3e76ce50bddcc6dd3955d382824
║  c54d8bbe602420fccc840e00283f7cb9ca9910f077e301e0a21849aba84086eabf0f6193b9f7636804c698156e6fbf80d2af1f2e41725c720035a3fa4742e74f
║  c66a6411f0f91b5788b0f59eab8a32fe3c46309c7e4556cb6ec379b4962fddc206b08fd0dcb5aee755eb51c486a542bc698ddb1ad6e75012cfcec49acd3c443b
║  a2ba57701b9f0f9e1b98978e7685be0ef54c0723e011db75d477574a671d901c148c537cc60df1c747a2145142a7f73508e1c24e172d0b6eccea03573c3348c2
║  1049686c8c8c336df2b29277ae61b6544a0d65c811b03680568cd7771795198096846fd4f91e8d0c7ba538d4fa6e52c78282e6ba6c30b06c8184014f66207486
║  a48a8dbc391d3d8a2ce63c7a5f89c4c0e7b88c8494704e7cc756a2af74b2244b7e5513e20c2ec2b38502d819c191d65caad14ff8d9fa43fcec10aa2fffc38414
║  8eae046a469698a93129ddac9730b6955ec5272c019c92d495cb708155933bf191062aade910d57d0180e0ecdf4e06a80c81112fbfba296a41a7847d67000ac8
║  67f2ac7224a6040848eb6c787d38af079b40034c8a5638adda1e587d775172893f8ec25bc8e54dbb01c91a6c1a2b189f2a1c24d2efac67b6b04238f5b8ce686e
║  210ef1c192789ad4040120e73614090bbd63281e258e12aca37e95935992d3b2a2badcbe5dfb818cae97c746ba6bd2d010d3ab1b3e899e99e526348e4ed33f76
║  af8cbfd850e156726b1343e11f6ecdff02fb68066a079080e2018c2eb2cc72f4976c2f1b6358189b33a19e73fa0e42085bb996197c8e833c2995c52b168a0b0b
║  47b608f73a059dbff921a2a848b7cb0cfdb45023c6918e72c446f910bd80260caaadebe4ee177591e59f8bcccf1b92d5a839e4bb76546a0ac5c83ad408763517
║  092b389b57532acc24d56ae9cf3c5481646e28dcaf22aa7730aea6c271c78d71c4dd5f01ce4be0371e5ab1d19720e313345b586f20ab680fdabbe27552ab019d
║  30627724b6b6ca921fd050246d293b2edb55e23a0c5d6c23b3ed43d5da4e027107087ed0b5cb30261013057d0b048ca51bde9ecb50fb6a1d7f2cfe0b3ef06758
║  093d7075a3a98ca2b3c4d9e2162264797f98bbd7d8f3f8fd1c4f5c8fa2aac6f4fb4e56595c646575a5c8696b96bbcae6ea0c3155727a365284b7bbd2d5e60000
║  0000000000000000000000060c18212a31363e
╚═══ 1 ═══╝
*)
