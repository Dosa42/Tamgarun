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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  d30c78ab41d87c6bfcec1e9f3033fe9cbbaa2c8e67b758dc47397a233130ebeff9a0d8da96ba3a311c99f3e32e89bda94803198f73c682fa498c1bf321e6f30e
║
║  2a562738b14c2b4be21cb63bf67fa3a68f18b1fb1b3da586a6121078fb78b4fbd433fda77ef0acbf645d2c8e46952b8de7d2ed64ebfcef7b379707bb605dd911
║  6aaa8cde161e4ea134e4265dae9a608c33f52da8ae68a52e05730a87ead940081ffb1d85f556a60f8abe561222e02ad5f6e6aefd22c3a947c5cbcc1eb4dc35e1
║  34020c597371dd95ca45f69238e6b3df0727a8e35835c25c34f94896148e46657869b6804eff0243c2ec68a9121da0424b0d2f602e53b86da459d2cfb907723b
║  08510982df5eafe0b3c2c7b8617fb805cfc6420b731dea233ecda933cc5fd89bf08047424f2a15b0cab51e108fca502ec9a6ee213d1567bc4a0f43924b710e80
║  3d82ad37a844a90329894e55669fa024443015bf2e95e2bcc2077a58f5799a8af5fec72de46b9c841c57cc58a31dea664030c557bb2e7d9e012f72d356cf8395
║  d75ead9fb0795980a4e9f0ac2972b3a2d171e4527956dd858ebff64cc591a90921eb9f9413113bcbd5515e6114b8fa12bc1c4e7acabc07c2c08e554c3409835a
║  6b97e3e456674e25afb6757ea9499b9de0880182c1d7ca023f259b0741903c241d9abcfa2ad7f9d4908afd73fa103f5582137d310eafa3667fce864cd07ea201
║  f61843861c75cb9e1b58fc46f737812f117e88231facd2103500c625f7b30adfa63893569f4f0c5e613b02942c86dc4eed8b13336f7aec4b45dd9ebb829a30d2
║  20e68ca57aec3a44beeb0853e9589d055c74610d2d76f2b1c4a675c3148f6f7f4cc3adea5478e2f87307b754b3cf4aaa679ac12d74a8dc5726961a4c60d7274b
║  fb5d547f3427fe9e379156ca129c15a0db9950b8086c325b25bbc3519e969a8bc7e0e6a3cb515d3e06bc40ad80f504190fd5bacf226c460f73b27e588215dfb9
║  5d32aba313ebe2c3985146e1c9ee0ffb6db98415cc91a387c85ba50f152df66bc82c8471229721d3369a2d537941872d04d7843e2d3a86493d84fd77dc4f49a7
║  b3e7a127e41f978b135c225437938d74b1090d31eef7711448d2ca9178ebd40db5555aa1d86a0828063a2aca19cecb8761d9808e3f75adf00514528277990242
║  b1e6287dcf998f6fd57a61a5498b1fdb6b64861499e332e4ddce1b52aa830d995b702d0f08599c7c2c29286e5eed7832ca0a49ec0b1cf65facf0bd7792ba5586
║  6a236049be307c3b65d5a2c52b6c717859bb223fa1d5e47da195f18232d1558c77d8d73cc6f5562d67a44f72e80db945ecf3b1d6e68e5b7088cae887c520ef4a
║  84965077a3655f6a8925fc58d6e733e8f5023aa98b4aef536c06e486c9ee6d4816e8fb4ba9639d2c4706beeaa4957af4331c7d85d9050faa0661aca4fde9d160
║  529586b31503133112743e20219b69fc074c4c398c0565764d5dca0cf9df24c6772d6fa02f4c04215c90366dedbc7331eaf2bea5b90530d0b49ac258fb841972
║  413690e36f64350533474ed20f194b7dff03f7e8148fbe610a32d53e911368db67a21ec527cdece74b1d435479ab6d061fbefa6bca3a5cd95fbf655e0d597d54
║  7156192e6ec383ef9805a9a2ae075d93e7ff653b4d8e29cb0fc83e9bc1c90521ba5d06e804c04f8b4cc66a6ecc1dc4ba4476bd799a46de34d128e27bbd950331
║  4a2e63833fc3a4d273018229562a39d7cc07b703af56aa7397f3a0a437f55e0e187b60945af70b64ab17b5ade6f5647bbc79b6a393e61a610ddf16fae2e7b4fe
║  6653ee054b32cfd773b3f0d7b1e248bdee84b11e99a4f1ac5ebea0338e6269ac755d520d6c012b960b39b5f19b0ea97adb8bc8e824b3676febd1b205a49fe89d
║  eb66819166c8465ac8ae6f44db775a0acfd003ee8d382d440c465500eedd38df6b9881d2928fdd98a78b8291d41c903f8cf2d810952c99fa3d92a85b9e36bdd8
║  86faf280855704b3c541d178f91206e5c29e711bc99b6ab80bb67870ce3afb4f1c953dc8d35efd77ebcac3b20337aaa8eaa5d679fd1329d8c52874e47ef511ca
║  6dd4de7dfebb87d20f608faabffe28524cd66b8373fcb1430e0ae58320fd62e8e8662a8033623c6c2088c44f67835dc2623bc33538c4016b3c5ef284e3c30f26
║  a5efabc98b8dfd354507a5149b9e5996a55c249a7f7dbe28947aca52b9e467fedb1a38e10edcd84b88c90163178f444df6451d6c6f7de8e6b85fcca4d0d60ce5
║  961234975a30d419efce092eee682470954a5cbd04bc467583d74a44cd95ce28e61ac6318e365dbbded0b8061581311574ae381d5a7f66d4f5f73d8d83955774
║  8b20db147d6f03575651e8c424d04ffbbf1024d5475a33c34103072a70f17c5f284c6598a1ed93e996b91cbb1c8733c688916508d5d3b865c82a3dbcc98879b7
║  fb9d579c5b6df3bbc23240d2e21f90cdc2b8ecdde981d26a135f170ccfae26e80c37878b725921ed6d6d56e9482246a00b48f94e39eacbf2600f28d196d6b0ae
║  7e676ba0a3bcd615c2603127ee7fbcd87ae9da81993421976f216c338158ec3948b23d593d0c3136a38e712f90ce746dfdf86d16c97d710becb75368e2de3f70
║  f23d93bd615a5d98c2a1e3298153c78d76595d2935972744f7b676bca4fb46687ccb0580f149ac56c0012b9d34c1f7c7da1925ccff27deff33d2d9a817d745b6
║  3797106735660525fedba968d1ef953844e851bbb41e3ac8e4bf35086c9860ad9de29ff51574880bec3ea6975fbcc1094b0f3efc9a82e934bfb19fea28fa4932
║  83806bcd46b389ca1c158c290af6b4c67fb0811100f113cdeb5c2b6a79b723319347b3f4804903dec6f4a98f8cddf6b54dd176e0d92bb8a7e610574b71413add
║  46d6010dcac1e17a25726299cc6dba631933f541a5525cd8f0011486c2e8f31e1df6bae3081d7e2987f117078cfee69a1e30a198ebb9e73bb78a1d17c8ebeba0
║  fde789684bae7e7777627a189b02ba51b761591d32cd88bc71ae7cd1f1c4a2bca9f771106df02b487b843ec4a1b4fbce791f2e48dc07fdf5052429b641934550
║  f13153ec270b8937e088befe2d2dc3d5be6c17c2161d9bcf81bdb057c7bb5be020e458e09df9031cb836045afcdeac2b5941491d63b768b2d10d2f07d91f1407
║  fb79f41faaa56be0475c3144395d58a1a2cf639554ad527492f6266d72bd51ee285e50708c0402f5417b3ed6c00a09c4d0a1e61de5c5e527d9353a5e01f6ec7b
║  ce1ac2f70b21b93e584566dc94f8358c45193633c265aeeb555d540e9582c8bb1ea30633c4ece564a80d640980b1a729034b4f190e0de3e42ce44b0f8a147792
║  8964d568e6f2912ade1c167df964a1791478ad48ffc63651b27b9c20ab208a064b32651b403fb637729106958205a13135835172df013b0c6a05e7e0be914de0
║  6fceb929ca387b52f53c45ca363fd17f2bc2bceeba23796fb679ffac996518dacb5ae560634c5f7ff6563e71cfb10e2bab31ff7eb94daee79561bfd07d352b11
║  8b36b193bca000e78d755d8517af39e657d9f8894c9aa7812175071c0100344fcf3181b15a57304ad5bb9e136eeb63aa6afc405f1616346615fce5aaf7855965
║  5ca61972e8330876de37fa128417e2cf62237b5460a2969014f3fbcf5b8a180e84e55ddb5b6f4f0d023630259b4d6a6c57229cb27c6514502158017d38ac3489
║  ce641d6ee77264f5509ee7e37bf80ef94e774a213779c4930c18b87715348ef1f4fcee5b59c3bf75a9722cd253b9f7f9fb144d0bf2e465d866f207a426963ddd
║  dc843b416526cbb7fa15fff9d9dc0470260d84f2f957d8054b187e5ebc8025128afa53f7686b0d1721aee97814f8175ef74de577aa6ba0679fae460677aa2e69
║  a762ab9531fa529d74d89d2cecad079c9286f4313fc290d34d32731ede134c32a924231f4ed04e94ba99f2d9626bc27a883f1652f142a918af322d676a905e09
║  17a7c684b1599fda7870408c371f29e4ae813694053b88792b782b9cc473f6b2ff30ecab5c07d26220f0205d3071a7bcee84978a3575f731bdf2f83f403e3785
║  57ceded323bf0e13e2185911e596c9ca1b1ace028cf3cfcdd4cdd12514f971209a90342bd1c614e514297711fdeffacfa2fb97ef65e545b0f499d6a589c2c013
║  9ea0b5f8cbbe95cbe8202fbeebaa6d6ca18966c7094aff654d51d84955b9254a1111f837264db91a66e0cb37733e9eb89aba6a8f215baec1ecd464ad4dd86339
║  8f673226917b32f7135956957ffe5ecb0479d8deacbfeb322678c26371d1fdc015035d7c0ba40c02c3b92799c1141375061b9946f1b1bc362d741844c4065fb4
║  247a47c428cce382ef6721ab438b9cd83090b4f5509a7383899c0920e4ba0b7c39e4996f80266b3391521f02981a8b551f74c2fb744bd2e58706c8501f88748c
║  f3aa378b964e383ff0d75c21d5f427f71d561145f3da9136d10611cc4cf41adbcc52965ae55726b8e9f1c7ac38d9b48cdc0fe080f42f5aa40e5ec9c21a7254b5
║  94e27e67fe0a5d9f9054bed17f37d841eef2f71b358aaf22e5310b26d948cd7a67279d19163fce860f1709e80ada55dddf0e94a8a65f5d07fccb151e5bd725a1
║  88558591c564b16337fc4b691d46dbf959522901bba9bfd1d151800d4230311389002556d27ac1766261778a4eeb3a36bacdb8149a2473a069d7ad86a3eefd1e
║  96f8e8731ca20852e8f7d5fecf28d84231012675e64c86147b5d6205bceafb74b3109e6c73b008c68d482b6dbc81dac6a760b8078e9767c9fbd895c06599dd0d
║  7397adeeeed3ad733d66195a1a86c34b709bfae55f6227347310aa2025085a91c303556ec92d5ceab02dcc15a32391905546c559501cb9332f2b4bc5c447f8a0
║  427d8eaa174ff3d35404080275c3c65a9bee4c3de9870dee31fc989ddaa8563ff64a0c4c77c74b843406bc92750c04b6958faafd726d196e1e759254d15ebd89
║  20824905377df8a671c0f7a4a9199e6c9af5277d12765b22183366f6409e605149714b8f37833380f20067876353d70c87751c5cc7b00525a26dad9ad577233a
║  224aac068b1cdd4750a693b352af12824c3d68da27dbee5b7668e7579d86fb6da7bf7de453f96809b991541c310bf7fa22db5ea769c4fc55c39e5c6d97326d3d
║  484468676c9598014f5def8af97c68c7faa7c6027f40a69eca4cfda6993b2a2d09103ef969cf40c021011b63e94e2637d561807823afd6f3e5033fd36264cc08
║  493215d961905634a8fd044e687b106e2908c494f677075459a66963eaca32b0900f25f1121fa1040d2e7a849f9cd1f20fa7d625a4104b371218189cb7dd5a0d
║  9622aed5c99a83cc45f03f090fea9dce93264b076c8d65e8f7db4d613f1d65bbea1867e66c0dfb5edd756fb04bc7c8df141acf81a0f786a5d456caf1d0c447ca
║  1ce48a4ed4b8b260eff0aa6e7875ade7b0866cf23dfd6a441be410806f0ec9f99ef06eb1b98c9b07d4044f141666bf2579bead7a37851e1f54e2712e0d71cc60
║  dd77fb6540533cc03d18dc943cebcf83e59d820b978e910d5f6d1f18403567561ea4916d5ed27dcd00f911157ce1ac97ffefb5d9cd54ded36c5d3c11eaabec53
║  4789115bac9808cbf215286178617c5d46a3eb6e293bacf12e95daf9018d310ce6ba4fc899b68047354c1d2ba821184df7854d02d470df64a2798ee972ae14cd
║  80525443f4ae8469797112d2cc8b3e491ac8f279937b0cd7fdcf6b77a83a24f97a158c82c2912a953136afe1bd275127763dcd581ce8674d55cbf30f081bca30
║  b28efdc1868c43e688f13a0766890ac4480fb9bb7e3910cd1a6ce0c3058712fa3748838fe69876c50d4165e6d3812b89bc67d88def7447d627daf7d6a067f406
║  ec304e8e1c913aa26a49100c287d6d4a0fc4f8691f665bd8dcb9d7912b9f73fcb97f18329d1c2fa4176f3b8f5193d67b8edb43a1617a6cde24ca715c0b57af88
║  975313b844bc7ce9273db2d78d41da1bce1e3572c2ee7227224d2324517e013df1f43b8b874304b22fd5fd9740299b2dc6535db6f9412f0bc81ddbd2c88cda23
║  9299b2470d203312ea7c4626c232581ad218fefd51c54587550c970495efdf6fb489c4a178c0b81227abe41988ac264fb752062349115ac8d08ce3bf3be5990a
║  39b238c5e70bb825355c131c4486a8bc59fb1de4bf1859601c63fd6d76c300d66f04b27451cd491807e3a9fc5fdd830fb86b38279efeb0c98c40fe93879bcec2
║  06f899ede951a239c8c17d97875c824b31563e134ff22930fdf0692cec031d91e2b9f9adea0a03ea2e8a08eb3ec03ade37432f0e6af38634a9c9bdbe143c95c5
║  ea9ff910192ab7e9dedb8b82d1a8b191005538463fc91754bac459932f626e9bedf5585c58d8ead24671bd5febbe10ce268aabf532b966c371242a3600c699ac
║  18df9bd905df625c325d0c14f41b9cb4ea6adc3176b8a04bcdc7cc8d2fed6eecc3d0da95610887e9397d02048ba69667d551ee1faf01a3e4a86625d1a3d7415f
║  11455c6094a3a5dc07101c6bb4e2566ce0edf10c5a8c8d991b637a81b8c3c7cf0f21232c53abb50a93b4c6cfd52c41576ab60000000000000000000000000000
║  0000000000000000000000080e131820272d32
╚═══ 1 ═══╝
*)
