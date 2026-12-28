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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3089c2265a75fc2252f7b1f8d5e7da0d13e7d9134a9b53b90b121ab3ff90626e1d28affa2a266a8f9c5b8255ea72119268458873d5ab8283f7bd9364ad17b005
║
║  611bbf6db400f29125fe15db0edfdc43467f59b70aebad75139828555698b6ff9ced0c6ae0e71c9b0c8e61782323bac86af652c51260ff6a37de078093e815e1
║  f65a821d9a8bd78e6f99fb9335d7d97f8c3f9de417c31b26c614113c372af8d466470cf19b7cc9688110e8d91f48c30913c3fc54382231591febd99eb14da638
║  926f8a9b52befc41de9b526606590f152e990c320e25ad010dbc86e0db22f75c932b5784d90a4cca15393d569050900d97c00c799ba591534511ac5318e8426e
║  7dab25a90ed597c370b22177f1d39ec0a42f6c86e9295ca1b80f280e13434b2a973566e82646aed2dfe16de938b3e842f633ffe1a8429d518596dc1e6d2a746f
║  fe8799184ddc7bae5269432434534730bcf991a9056f42e676bfd6564577ce5adf096d562895105c34b93d4af952d70eab26aefc4fa232639aa04439b6707697
║  6e3ca53619b5016a53739e4fd47e90dd23a7245b91b17f1b6686c3d790308bdb1678f1625180e4fe59b170e185fe528661174f72351d115d1e5bbd1d08555264
║  1947ac49f7a09bf27f5c536ca8f6954559e5b431fa50b5ac988591fd7767de57e68be7b64f8761a5fe0ff8859cffb8f0629ef1bbc52c3797846d2fee6dad0b7a
║  0a6b633b89d949a8549e5a96d3b3df85043bd6542117d6be06ee5d7a2015ab33f944a8eebe2f7e8b739c543ee8f71328fdd8d47706da749898757bbef763727d
║  d25dc53a6850ab8e14e7db1261202fb1c17da42ed414feae49f1d9468e8a2ab35a83b2eddf0b44c8cc876e9d142f2960f56930dbf680099bf710d2d6be8e0cdc
║  34f00f4083a8be9f4a50a8de01b4a0ea0d394788f3462e046efb84a3cd5fe4971f3e3ab9ada19b9c2e918e27ec37187e391c3e61ba94045aef78af610e4b4e07
║  07d03dd0e1a90ff962fb117bda740fcfbb96a8001bc1af68a2e8361c6d01909b264434dd83cf71bceb428838001ce398ca3564cd24f798a007a63ec0d578230d
║  a7e92368bede752e9f36ca94bb0cf2c803cb1934f7e69a230ba21249820e8c9238fb9fa9571325e435425daa08284b16d18424277ed490cac89839612df9abb8
║  96fa468ea0bf88251c7bfd386ff566eeeaa6bd19652d0530d536935b2a631e84cd07ab45708777e4eae8f30228250103e93cdd30fa7568c53acd59761cf66286
║  1e10df5c00585b1ce939cdf37ceff31af04758f34e3c09a05673d425dd29f939927919d707f4a5e1e15245634e7579a4d9709380306e5eb697b89aedc718f5dd
║  b291a9aec1e4fdcc1ce5f95c0b4982c4da39fb47cab1837039cfb1172f4fd2a7b6a68098c1a5a722a0c5526f24650c08e58d46b2383e19a415ff680aa87a603f
║  e0f3ce7d186a52327550045c014e5df987fecc72371de006d85c353dcfd8f9d14c6fc8057a54395220ade116a5fcc7af5a82d203444a488115916ec2ae98fd85
║  50b1539575eea372f2a56c93ebefcb40ca0527566fe8ee21faaa11aac56a7fda72ae1afdc62ecc9024341a601c423d441d08bd1ffb718f8caf8b633fc34893ae
║  725e1992d632267b287425a4848bea2116e6bb163a46b8fd41948512d53ff39970125c45e26065ad3a17b62b2da1a0d159f5661f0a26078d89c04ef940b66b5f
║  7cea0813da66ee3f492eea32ae6b75987203421372912d96e3ef37507837008b6f5630731fd19cc696b61503155067426c9289fe00aedf75d040d262407361f0
║  b5003534e2237b01f3e241270955e0d86f3d49039db8c25d7f221c8f6fd354a4d8402bd86db7710c469c99181425af39c5c8ef1547f10ad6929ccf8f0a229341
║  4ee9c92b72c40e6ad710d66c1a3997b803c4f617fb15e7429e179df0477e0db1b8d88194f6ed44bc7be75eeab878a66942f03d7687e4ee520117d2d4e1e22e55
║  a233b2511e38f7314abe5a1c41c86bb3c685720a40cafa5ebbf47ec8ec64943543267c90045ba679464855c84572ff9dd59fe5b6d19a3e8072aef34928edb0c3
║  40c3485f037a07c456ef43777480983d7df4b2db59f1ff5100f7c756e2375c530943bf2a2a920b882c31d627b2e17091ae56835b37ef4204667fec7eda8df9a9
║  2b0b42bf7bb77a5a904bde6053250602ecd0fb8762846358fc983381aa5bd5c534a29fdc0261208c8f32c158cb215bc9c9a54491b68a50163713903bf6306a6b
║  6c4e97e026029c3365b422214528621377f2ed9aea178097d088456af12c3dc713a200cc40e4affe82b81853c6e0fc25500fdc1a48e7ddaa716b4cbc4775914a
║  60012d0a438d311ddc6b9e62f45c92e6217e3ac700730abdaa17725f1900bf4d2404f22164a9abd3657d3a65f99b137cc407251982f04b30acafc68ab8b5c187
║  d3555afe81b6d5d6d04e2205f04e5e4c448d9d7ddd63e95a2236cb6a8735700e38237fc115a3aff1151683fb5b1b609c29f412af864033b46be81be3197f8ab1
║  cc0a3924c83f2dbe98bfb57f1e27dd62b9853da78768111a73ee240a75e2985f73fba2c7ed0226bb37ab16d4287dd7ab1aa67d445dbbd8e633bef03cb2203479
║  5155d948c76c8d434f038666b6b21db87823ed63ffd9a24e01d2d62818c0c8070e3c012f3536c5f75fb2ead65d37a699222a2fecb70dff392f72e814b5924204
║  4f6071012df75eba5993581bc299a081d63b785364a08e9ca209f9ce7ce21c80ec868d2fa79dd5ded561b474a0598fb774d49c8cb1106f068c68f9f595d22125
║  15962f4dba0195de8397ec3c1df91409b37cfba5f43ccd36ee01df61c307fcd9e2d44755575aa7dba69bb0d0a0502ab2fe61b16623d7ddc36ad5ffb1499f0353
║  6abb29c5699240f90431af8691c9a204d2387a235f9deb58cfdf0d889325a031047d2eec14aab3d76c5052199c04dccd0a32e25b04dc1a1c505f29a87e9e9769
║  c0ed4ae2c8bf73a853c29fb953d29665f9eb9ce74696c65c07ac5add982d2b3e52a8a84d6726536c9d5c0adf517e5e5ac89c0df20182f2e416d5352c8aa4c334
║  dd54b0e164056778bfc118b65a3726658cf791b0bacb5ff29b6cf3df23730a93126c645e105922f81ebdd73865462e222dd040b8b0eb227c50f9e1090ec25c24
║  4676e8b281b2202ca0f4fd2480cc828e8c6202e438c5055551ec512fa58a993ff154acfb1ca6e93e530ab03a3516b04764c84c6c3d256c6fc5421e7054ff218b
║  c81a369b299c5b8957c07aa9e816b9bb8526493aa5df987c285d03c2e317a96ef732480a9e7581234f12ec1272efbf899b2f09cb1b720048214e61c3ebb6c306
║  0ba01675388577f94a6e9bea6a974cf26367916cdab92453e56a46b1333bbc373cfedc5dcb5b2c8881eb5df2f104bb9b8f0c3ee4c9d272f87847c212b5865d41
║  7496edf388ca09b177e75cfd5c8c077295ac1bce738ba51d64b4eec83f016950efde6df054e94af755d16d6cdc8b82b0fca1874fed77002efff3a5daa5ba5737
║  2d90f14cafd97a447f0e2d4687070c41a15f7160eaeac9931e733708c9b5368e76db508da7f6581eed78cea2092f59dfbfb1fb53309bd84690def73cf0f2172e
║  585258baaf2d83c8e996b65c9f13f2e57b3da60c647e325879cf1d3ffa728d4ed610f6894095c8949b71722ced2146cd36fcc5ec867163db4651f40854faaa40
║  ff61ec108b7cdae12892f3cd2a3488d35aa624ccafa116a62655d7540937eaaf78bf675ee631cc2c56317fda9c7f728a455a75ff8f870cfdf4da10b862343e30
║  f99c94467f834fd093686983995dc3197dfb459a77cd3cdd74fadc0d9386ee9ceae04229fee95901ca91abcbd9588962842500feebf2ee329ae588b090212584
║  db5ee771a2d4471aa23362ca317eb531d46f23496d34946b2dd35abd329ce3665c84140f02c1b836a03b48c233db5fee281e391d97d8e662c978e09cb9f88ef8
║  ea23731191e0ca8ac3c23b55325057e5978f9500aa4ff460d86ebfcac9fdd31b088243372dbdc5c5162fa222c483cfd261703961279a826ce1d48bc4d0080679
║  d5ca227a24adf162d0691925633e4637368173e1ddf62dcf46a64f2e4f1f1ea3749e7e702f30326c75b3d43f098e8224cbf92a2e4acb34c1815b901c0617cb8a
║  a808ac439869497e4d7cee00c57a7ada3e51894888fa5f1f226aadc2332ed8385d7504c924435acce6522e1921d2cd0a28dac5511af4043f8c0b305883c3f6ed
║  cf47cbb9bedbecd8818f71eaa6b516acc7b87d5ed162fbc1928b9b12ee1b9b8450a98915402c635b370484d7e9407be66b024c38ec9127f3f45e7a88b9b5ed66
║  b066ab7f89b17214b7f136593fec914c5382e307fcb2c092f73666ca6795341c1850ce78d439b3fb102d35e1c651f582cb448af1b5b04d215c167e31c476089e
║  cb3dd53ca353de466adf2da9299fdcd471eddfe010bd653dc50affb7b2c5d7725fa5f744934e47263819bccd070d1df4c5a98a4ba05ac85ead5f2d77da92b9f8
║  0ee26bce6536579d5a5f181196e5e49aca37983b53455c2f11c02d72e31d7966e5da85e6a986f8e746b34a8021c45741532e8c01e775dbd1322abcb6bdd9ecee
║  538cdf8827f547f72194b453c58374e0aa59ae897c6e64837b95797d87a467d574a14682b361ac444d22d664a2789b0ef79b4f7769e35ca396b60f30d9751916
║  7559d0dfe8d4178429c0a864c85df12e9301ee5dd57b43974e8cd965658a6f25160c93f81fcd9b45ed48e39a149c5792103fe86422204ab1fcd644046bdc2433
║  212073def552e70913f6e594edac39eaf3e54d859456a18d315e7e8add031b1287280f103598ebada83ef87ddc6fa1574e14da407b3a1c369c66180f4f9d0e82
║  92dc184c3e4d1f768e20ce5d76903a70257a449f8177b681d661064981ca84e52075e462f3c9775c44dc4d12e204b590dc7e5878d02daee2bd6eead29c22fe30
║  63ddfd4670d0518ce44bca34d72dc730746ecb8ccaf8b775533a3a59533d3157b9339369637bbdc2c0ce9a12bc0812e4a195b110a09e4e302b2a4f812907f6c2
║  245ed44c0d38e3eaafa4201fb407692577fe23eee51d5ea27689e43992932601e4cef199d81a297794b52dfa71695e372344504602fa5246d5f758ce701a29f4
║  d5c2524aa55fc474574ee0365a84916660087e28f52ae6e36df7595b92c8b627b9ac14fde8d4fbb304d3d6ea994d68a26e390f36bb866bb5a43a3c1353474b92
║  7d20de86a341e8e315ea23a31fb2f4abff175f081d31b0f3a4e239b765935cb00c912973f12a522bb1025d81622ec874e01fa77af66bf0dc80ee56da4a0716ac
║  6388f1a10b15a66de05043e2d0e8cf6216ef4dc33d537590e1bb987547190129e12ffdf25bdda44bc295cc72c6f7d27fbf82de74e4d5aa57ad08d6798cad4890
║  36f3d25e30314f07caeb33a2ea581129fd6e1048b1bd1caaea902114212109094de2753b3dd1561b5c764123f1ba9648f891386d9443ce53dc3c3c7c7b7182ec
║  0268f08481cbaa0daf1427d43bbbb67d341df4c70fb2fbe47031228c37a86fc3a5877ab4cfa473d0b627f926e031e7295f9bbea2bb172fcaf62766f088da80f3
║  2be5478aa76b58382f84dad63f2ed9bc3801dac2aeb6dd528d1fa8a32c285fd0a6600f0696dde63100c52c9c31bc30899671151f56bf3f9069dafc8a6cdefb4d
║  ca980ef9ad5a193a58fe3546ab63a4426fb52b1a303e9441af8406591cd0586e6434ca075afaaaaea2580b9acf30bd5bfb72db886232fc0b8f1b138dd7f85ed4
║  c633c8892e9476ab7465ca1afdd93e411d2577752a6ecf0ccf229528934d37ddceb8217366dcbfd1bcd2ed347c0f21a585ebf2062bb0260ff94c599db922c3cb
║  a3441fa12c9537f7bc0236038de1d62af81b6da91a5f106ecbe1887e67a3eb38d205650acdd00047c971010e7538484ca614f418362dd0efcde8f091add59cbc
║  8b6c15756a8357e019852caca7f7e3dce43ed8040a1faba4e4cede37f9ddc1135e7a16755f4334a771099f3a2c8cb035487b7bc3031adc6c0192ff8b2db919ad
║  d3bb21cc2df2acc77ecc01774623141529de8b9364f27e93baaab464f4fe60df327c7afb424b068bd0cc1d2ece0c75484e40219dda16ca02d2f25ac9d7545fed
║  3644ebf078cc78cc6bc21bcae99ab53383105d0b4c575dc3de9ad33895ad6be7a3a4647ea369673f0a8a8ae462e20cc174c7e7fc5bcf4864b728ab85e7701eb7
║  bff2a6c3df3898e49e6fbd86be62ace3bb5be9bfb1d82767aec285e51cc18d45d42147b785bc27e6a949e958604aa9855720d9867830ac44a1214a7b50954834
║  828b1004b2e37d2789680b1099cf1ed3dfec240b306e852ed0ec7158070527e8018df963dbb6fee1051a19ece316e499b7c7cd53f47e84fd85eedfda9b239552
║  0db6e70fa2973cc0a3fbf02424bb8014333a25a182166481753c339ed8bfd2fb95029230ac4b2b33e6fcad385e1726979ef1b6d8235354ae9577e1673657e70c
║  0110122c5b759ea1040f2e32373d505b6880a7e52e7ec9ca13267a8c8d9098d0486db3cb174a82d7dee3eaf965757c96c7d9e1fc0429458b97a4c60000000000
║  000000000000000000000008141820242c343b
╚═══ 1 ═══╝
*)
