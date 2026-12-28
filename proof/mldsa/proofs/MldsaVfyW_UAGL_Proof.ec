(*
UAGL ─ MldsaVfyW_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* The functions called by the verification functions, stated on polynomials:
   V j is polynomial j of a vector, D j is 2^32 times it.                     *)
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
require import Mldsa87Gen_UAGL Mldsa65Gen_UAGL Sponge_UAGL MldsaSignSpec_UAGL_Proof MldsaUnpackHint_UAGL_Proof.
require import MldsaSignW_UAGL_Proof MldsaVfySpec_UAGL_Proof.

lemma liftm_sub (A B : wpoly) (a b : int) : cbnd A a => cbnd B b => a + b < 2147483648 =>
  liftm_wpoly (wsub A B) = liftm_wpoly A &+ (&-) (liftm_wpoly B) /\ cbnd (wsub A B) (a + b).
proof. by move=> hA hB hab; have [h ->] := sub_lift A B a b hA hB hab; rewrite /liftm_wpoly /wsub h scaleD scaleN. qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-87                                                                  *)

phoare ut1_w_87 (r a : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyt1_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 320 <= 18446744073709551616 /\ disjN r 1024 a 320 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA87.SimpleBitUnpack (bytes _m a 320) 1023) 0 1023 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyt1_unpack_87 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare uz_w_87 (r a : int) (_m : global_mem_t) :
  [ UMldsa87.f_polyz_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 640 <= 18446744073709551616 /\ disjN r 1024 a 640 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA87.BitUnpack (bytes _m a 640) (Params87.gamma1 - 1) Params87.gamma1) (-524287) 524288 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyz_unpack_87 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare uh_w_87 (h a : int) (_m : global_mem_t) :
  [ UMldsa87.f__vfy_unpack_h :
      to_uint v_h = h /\ to_uint v_src = a /\ Glob.mem = _m /\ UGhost.safe /\ h + 8192 <= 18446744073709551616 /\
      a + 83 <= 18446744073709551616 /\ disjN h 8192 a 83
      ==> (hbu_87 (bytes _m a 83) = None => res = W64.of_int (-1)) /\
          (hbu_87 (bytes _m a 83) <> None => res = W64.zero /\
              vr Glob.mem h 8 (kv_87 (oget (hbu_87 (bytes _m a 83)))) 0 1) /\
          frameN _m Glob.mem h 8192 /\ UGhost.safe ] = 1%r.
proof.
bypr => &m0 hp; move: hp => /= [#] h1 h2 h3 h4 h5 h6 h7; pose y := bytes _m a 83.
have <- : Pr[MLDSA87.HintPackUnpack.hintBitUnpack(y) @ &m0 : res = hbu_87 y] = 1%r by byphoare (hintBitUnpack_f_87 y).
byequiv (: to_uint v_h{1} = h /\ to_uint v_src{1} = a /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ arg{2} = y ==>
  (res{2} = None => res{1} = W64.of_int (-1)) /\ (res{2} <> None => res{1} = W64.zero /\
      vr Glob.mem{1} h 8 (kv_87 (oget res{2})) 0 1) /\
  frameN _m Glob.mem{1} h 8192 /\ UGhost.safe{1} /\ res{2} = hbu_87 y) => //.
conseq (: to_uint v_h{1} = h /\ to_uint v_src{1} = a /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ arg{2} = y ==>
  (res{2} = None => res{1} = W64.of_int (-1)) /\ (res{2} <> None => res{1} = W64.zero /\
      vr Glob.mem{1} h 8 (kv_87 (oget res{2})) 0 1) /\
  frameN _m Glob.mem{1} h 8192 /\ UGhost.safe{1}) _ (: arg = y ==> res = hbu_87 y) => //.
+ by conseq (hintBitUnpack_f_87 y).
proc *; exists* v_h{1}, v_src{1}; elim* => h0 a0; call (unpack_h_87 h0 a0 _m).
skip => &1 &2 [#] -> -> eh ea -> hs -> /=; rewrite /okv eh ea h5 h6 h7 hs /=.
move=> r1 r2 mem safe [#] g1 g2 g3 -> /=; split; first by apply g1.
by split; [move=> hn; have [-> g4] := g2 hn; split => //; apply vrI => j hj; apply g4 | apply g3].
qed.

phoare chl0_w_87 (a b : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_chknorm :
      to_uint v_v = a /\ v_B = W64.of_int b /\ Glob.mem = _m /\ UGhost.safe /\ a + 7168 <= 18446744073709551616 /\
      0 <= b <= 1047552 /\ vr _m a 7 V (-524287) 524288
      ==> res = W64.of_int (b2i (!forall j, 0 <= j < 7 => infnorm_lt (V j) b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq (chkl_w_87 a b 524288 V _m) => // &hr [#] -> -> -> -> h1 h2 h3 h4 /=; rewrite h1 h2 h3 /=.
by apply (vr_w _ _ _ _ _ _ _ _ h4).
qed.

phoare shl_w_87 (a : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_shiftl :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 8192 <= 18446744073709551616 /\ vr _m a 8 V 0 1023
      ==> vr Glob.mem a 8 (fun j => scale (incoeff 8192) (V j)) (-8380416) 8380416 /\ frameN _m Glob.mem a 8192 /\
          UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_shiftl_87 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h2 //.
have [e hb] := vrP _ _ _ _ _ _ _ h hj; have hc : cbnd (vec_at _m (to_uint v_a{hr}) j) 1023 by move=> i hi;
    have := hb i hi; smt().
have [-> h3] := shl_lift _ 1023 hc _; first by done.
by rewrite e; split => //; apply h3.
qed.

phoare unir_w_87 (a d r c : int) (rho : MLDSA87.Bytes32.t) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87Gen.f_poly_uniform :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (256 * r + c) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 32 <= 18446744073709551616 /\
      1360 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1360) 1360 /\ disjN d 32 (to_uint _sp - 1360) 1360 /\
      0 <= r < 8 /\ 0 <= c < 7 /\ bytes _m d 32 = MLDSA87.Bytes32.to_list rho
      ==>
      reps (coefs_at Glob.mem a) (MLDSA87.KLMatrix."_.[_]" (MLDSA87.expandA rho) (r * 7 + c)) 0 8380416 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_87 a0 d0 _sp (256 * r + c) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hr0 hr1 hc0 hc1 hb /=.
have e : MLDSA87.rejNTTPoly (rho34_87 _m (to_uint v_seed{hr}) (256 * r + c)) =
    MLDSA87.KLMatrix."_.[_]" (MLDSA87.expandA rho) (r * 7 + c).
+ rewrite -expandA_87 //; congr; congr.
  by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 32 = MLDSA87.Bytes32.to_list rho) 1:-hb // MLDSA87.Bytes32.to_listK.
rewrite h1 h2 h3 h4 h5 -e //=; smt().
qed.

(* row i of A z in the NTT domain                                             *)
op rowz_87 (A : MLDSA87.PolyMat.polymat) (z : MLDSA87.PolyLVec.polylvec) (i : int) : poly =
  MLDSA87.ntt_dotp (MLDSA87.PolyMat.row A i) (MLDSA87.PolyLVec.nttv z).

phoare accz_w_87 (c u v i : int) (A : MLDSA87.PolyMat.polymat) (z : MLDSA87.PolyLVec.polylvec) (B : int) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (i * 7) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (i * 7) + 7168 <= 18446744073709551616 /\ v + 7168 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (i * 7)) 7168 /\ disjN c 1024 v 7168 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (i * 7)) 7168 /\ disjN (to_uint _sp - 1072) 1072 v 7168 /\
      0 <= i < 8 /\ 0 <= B <= 1073741824 /\
      vr _m u 56 (fun j => MLDSA87.KLMatrix."_.[_]" A j) 0 8380416 /\ vr _m v 7 (fun j => ntt (lv_87 z j)) (-B) B
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = rowz_87 A z i /\ cbnd (coefs_at Glob.mem c) (7 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_u, v_v; elim* => c0 u0 v0; call (polyvecl_acc_87 c0 u0 v0 _sp _m 8380416 B).
skip => &hr [#] -> -> -> <- hu <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hr0 hr1 hB0 hB1 hA hH /=.
have hv: forall t, vec_at _m (u + 1024 * (i * 7)) t = vec_at _m u (i * 7 + t).
+ by move=> t; rewrite /vec_at; congr; ring.
rewrite /okp /okv h1 h3 h4 hu /= d1 d2 d3 d4 d5 h2 /=; split.
+ rewrite /bndk; do 2! (split; first by smt()).
  split => t ht; last by have /reps_cbnd [] := vrP _ _ _ _ _ _ t hH ht.
  move=> x hx; rewrite hv; have [_ h] := vrP _ _ _ _ _ _ (i * 7 + t) hA _; first by smt().
  by have := h x hx; smt().
move=> _ mem safe s [#] h5 h6 hf -> ->; rewrite h5 h6 /=; split; last by apply hf.
rewrite /rowz_87 /dotk /MLDSA87.ntt_dotp; apply eq_in_foldr => // t /mem_iota ht; apply fun_ext => a /=; congr.
have ht' : 0 <= t < 7 by move: ht => /=.
rewrite /pwk hv; have [-> _] := vrP _ _ _ _ _ _ (i * 7 + t) hA _; first by smt().
have [-> _] := vrP _ _ _ _ _ _ t hH ht'.
by rewrite /MLDSA87.PolyMat.row MLDSA87.LArray.initiE 1:ht' /= /MLDSA87.PolyLVec.nttv MLDSA87.LArray.mapiE 1:ht'.
qed.

phoare subm_w_87 (c b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_sub :
      to_uint v_c = c /\ to_uint v_a = c /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      c + 8192 <= 18446744073709551616 /\ b + 8192 <= 18446744073709551616 /\ disjN c 8192 b 8192 /\ B + C < 2147483648 /\
      vm _m c 8 V B /\ vm _m b 8 W C
      ==> vm Glob.mem c 8 (fun j => V j &+ (&-) (W j)) (B + C) /\ frameN _m Glob.mem c 8192 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_87 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
rewrite /vm => j hj /=; rewrite h5 //.
have [<- b1] := vmP _ _ _ _ _ _ hV hj; have [<- b2] := vmP _ _ _ _ _ _ hW hj.
by apply (liftm_sub _ _ B C b1 b2 h4).
qed.

phoare ush_w_87 (w v h : int) (V H : int -> poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa87.f_polyveck_use_hint :
      to_uint v_w = w /\ to_uint v_v = v /\ to_uint v_h = h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      w + 8192 <= 18446744073709551616 /\ v + 8192 <= 18446744073709551616 /\ h + 8192 <= 18446744073709551616 /\
          160 <= to_uint _sp /\
      disjN w 8192 v 8192 /\ disjN w 8192 h 8192 /\ disjN (to_uint _sp - 160) 160 w 8192 /\
      disjN (to_uint _sp - 160) 160 v 8192 /\ disjN (to_uint _sp - 160) 160 h 8192 /\
      vr _m v 8 V 0 8380416 /\ vr _m h 8 H 0 1
      ==> vr Glob.mem w 8 (fun j => MLDSA87.poly_UseHint (H j) (V j)) 0 15 /\
          fr2 _m Glob.mem w 8192 (to_uint _sp - 160) 160 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_w, v_v, v_h; elim* => w0 v0 h0; call (polyveck_use_hint_87 w0 v0 h0 _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hV hH /=; split.
+ rewrite /vpre1 /okv /vinp h1 h2 h3 h4 /= d1 d2 d3 d4 d5 /= => j hj.
  have [_ b1] := vrP _ _ _ _ _ _ _ hV hj; have [_ b2] := vrP _ _ _ _ _ _ _ hH hj.
  by split => i hi; [have := b1 i hi | have := b2 i hi]; smt().
move=> _ mem safe s [#] h5 hf -> ->; split.
+ apply vrI => j hj /=; have := h5 j hj.
  by have [-> _] := vrP _ _ _ _ _ _ _ hV hj; have [-> _] := vrP _ _ _ _ _ _ _ hH hj.
by move=> y hy1 hy2; apply hf; rewrite /vrg1 /outN /#.
qed.

(* ------------------------------------------------------------------------- *)
(* ML-DSA-65                                                                  *)

phoare ut1_w_65 (r a : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyt1_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 320 <= 18446744073709551616 /\ disjN r 1024 a 320 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA65.SimpleBitUnpack (bytes _m a 320) 1023) 0 1023 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyt1_unpack_65 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare uz_w_65 (r a : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyz_unpack :
      to_uint v_r = r /\ to_uint v_a = a /\ Glob.mem = _m /\ r + 1024 <= 18446744073709551616 /\
      a + 640 <= 18446744073709551616 /\ disjN r 1024 a 640 /\ UGhost.safe
      ==>
      reps (coefs_at Glob.mem r) (MLDSA65.BitUnpack (bytes _m a 640) (Params65.gamma1 - 1) Params65.gamma1) (-524287) 524288 /\
      frameN _m Glob.mem r 1024 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_r, v_a; elim* => r0 a0; call (polyz_unpack_65 r0 a0 _m).
by skip => &hr [#] -> -> <- <- -> h1 h2 h3 -> /=; rewrite /okp h1 h2 h3.
qed.

phoare uh_w_65 (h a : int) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65__vfy_unpack_h :
      to_uint v_h = h /\ to_uint v_src = a /\ Glob.mem = _m /\ UGhost.safe /\ h + 6144 <= 18446744073709551616 /\
      a + 61 <= 18446744073709551616 /\ disjN h 6144 a 61
      ==> (hbu_65 (bytes _m a 61) = None => res = W64.of_int (-1)) /\
          (hbu_65 (bytes _m a 61) <> None => res = W64.zero /\
              vr Glob.mem h 6 (kv_65 (oget (hbu_65 (bytes _m a 61)))) 0 1) /\
          frameN _m Glob.mem h 6144 /\ UGhost.safe ] = 1%r.
proof.
bypr => &m0 hp; move: hp => /= [#] h1 h2 h3 h4 h5 h6 h7; pose y := bytes _m a 61.
have <- : Pr[MLDSA65.HintPackUnpack.hintBitUnpack(y) @ &m0 : res = hbu_65 y] = 1%r by byphoare (hintBitUnpack_f_65 y).
byequiv (: to_uint v_h{1} = h /\ to_uint v_src{1} = a /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ arg{2} = y ==>
  (res{2} = None => res{1} = W64.of_int (-1)) /\ (res{2} <> None => res{1} = W64.zero /\
      vr Glob.mem{1} h 6 (kv_65 (oget res{2})) 0 1) /\
  frameN _m Glob.mem{1} h 6144 /\ UGhost.safe{1} /\ res{2} = hbu_65 y) => //.
conseq (: to_uint v_h{1} = h /\ to_uint v_src{1} = a /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ arg{2} = y ==>
  (res{2} = None => res{1} = W64.of_int (-1)) /\ (res{2} <> None => res{1} = W64.zero /\
      vr Glob.mem{1} h 6 (kv_65 (oget res{2})) 0 1) /\
  frameN _m Glob.mem{1} h 6144 /\ UGhost.safe{1}) _ (: arg = y ==> res = hbu_65 y) => //.
+ by conseq (hintBitUnpack_f_65 y).
proc *; exists* v_h{1}, v_src{1}; elim* => h0 a0; call (unpack_h_65 h0 a0 _m).
skip => &1 &2 [#] -> -> eh ea -> hs -> /=; rewrite /okv eh ea h5 h6 h7 hs /=.
move=> r1 r2 mem safe [#] g1 g2 g3 -> /=; split; first by apply g1.
by split; [move=> hn; have [-> g4] := g2 hn; split => //; apply vrI => j hj; apply g4 | apply g3].
qed.

phoare chl0_w_65 (a b : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_chknorm :
      to_uint v_v = a /\ v_B = W64.of_int b /\ Glob.mem = _m /\ UGhost.safe /\ a + 5120 <= 18446744073709551616 /\
      0 <= b <= 1047552 /\ vr _m a 5 V (-524287) 524288
      ==> res = W64.of_int (b2i (!forall j, 0 <= j < 5 => infnorm_lt (V j) b)) /\ Glob.mem = _m /\ UGhost.safe ] = 1%r.
proof.
conseq (chkl_w_65 a b 524288 V _m) => // &hr [#] -> -> -> -> h1 h2 h3 h4 /=; rewrite h1 h2 h3 /=.
by apply (vr_w _ _ _ _ _ _ _ _ h4).
qed.

phoare shl_w_65 (a : int) (V : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_shiftl :
      to_uint v_a = a /\ Glob.mem = _m /\ UGhost.safe /\ a + 6144 <= 18446744073709551616 /\ vr _m a 6 V 0 1023
      ==> vr Glob.mem a 6 (fun j => scale (incoeff 8192) (V j)) (-8380416) 8380416 /\ frameN _m Glob.mem a 6144 /\
          UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a; elim* => a0; call (polyveck_shiftl_65 a0 _m).
skip => &hr [#] -> <- -> -> h1 h /=; rewrite /okv h1 /=.
move=> mem safe [#] h2 hf ->; split; last by apply hf.
apply vrI => j hj /=; rewrite reps_cbnd h2 //.
have [e hb] := vrP _ _ _ _ _ _ _ h hj; have hc : cbnd (vec_at _m (to_uint v_a{hr}) j) 1023 by move=> i hi;
    have := hb i hi; smt().
have [-> h3] := shl_lift _ 1023 hc _; first by done.
by rewrite e; split => //; apply h3.
qed.

phoare unir_w_65 (a d r c : int) (rho : MLDSA65.Bytes32.t) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65Gen.f_mldsa65_poly_uniform :
      to_uint v_a = a /\ to_uint v_seed = d /\ v_nonce = W64.of_int (256 * r + c) /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ a + 1024 <= 18446744073709551616 /\ d + 32 <= 18446744073709551616 /\
      1360 <= to_uint _sp /\ disjN a 1024 (to_uint _sp - 1360) 1360 /\ disjN d 32 (to_uint _sp - 1360) 1360 /\
      0 <= r < 6 /\ 0 <= c < 5 /\ bytes _m d 32 = MLDSA65.Bytes32.to_list rho
      ==>
      reps (coefs_at Glob.mem a) (MLDSA65.KLMatrix."_.[_]" (MLDSA65.expandA rho) (r * 5 + c)) 0 8380416 /\
      fr2 _m Glob.mem a 1024 (to_uint _sp - 1360) 1360 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_a, v_seed; elim* => a0 d0; call (poly_uniform_65 a0 d0 _sp (256 * r + c) _m).
skip => &hr [#] -> -> <- <- -> -> -> -> h1 h2 h3 h4 h5 hr0 hr1 hc0 hc1 hb /=.
have e : MLDSA65.rejNTTPoly (rho34_65 _m (to_uint v_seed{hr}) (256 * r + c)) =
    MLDSA65.KLMatrix."_.[_]" (MLDSA65.expandA rho) (r * 5 + c).
+ rewrite -expandA_65 //; congr; congr.
  by rewrite (_ : mbytes _m (to_uint v_seed{hr}) 32 = MLDSA65.Bytes32.to_list rho) 1:-hb // MLDSA65.Bytes32.to_listK.
rewrite h1 h2 h3 h4 h5 -e //=; smt().
qed.

(* row i of A z in the NTT domain                                             *)
op rowz_65 (A : MLDSA65.PolyMat.polymat) (z : MLDSA65.PolyLVec.polylvec) (i : int) : poly =
  MLDSA65.ntt_dotp (MLDSA65.PolyMat.row A i) (MLDSA65.PolyLVec.nttv z).

phoare accz_w_65 (c u v i : int) (A : MLDSA65.PolyMat.polymat) (z : MLDSA65.PolyLVec.polylvec) (B : int) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyvecl_pointwise_acc_montgomery :
      to_uint v_c = c /\ to_uint v_u = u + 1024 * (i * 5) /\ to_uint v_v = v /\ UStack.v_sp = _sp /\
      Glob.mem = _m /\ UGhost.safe /\ c + 1024 <= 18446744073709551616 /\
      u + 1024 * (i * 5) + 5120 <= 18446744073709551616 /\ v + 5120 <= 18446744073709551616 /\ 1072 <= to_uint _sp /\
      disjN c 1024 (u + 1024 * (i * 5)) 5120 /\ disjN c 1024 v 5120 /\ disjN (to_uint _sp - 1072) 1072 c 1024 /\
      disjN (to_uint _sp - 1072) 1072 (u + 1024 * (i * 5)) 5120 /\ disjN (to_uint _sp - 1072) 1072 v 5120 /\
      0 <= i < 6 /\ 0 <= B <= 1073741824 /\
      vr _m u 30 (fun j => MLDSA65.KLMatrix."_.[_]" A j) 0 8380416 /\ vr _m v 5 (fun j => ntt (lv_65 z j)) (-B) B
      ==>
      liftm_wpoly (coefs_at Glob.mem c) = rowz_65 A z i /\ cbnd (coefs_at Glob.mem c) (5 * (q - 1)) /\
      fr2 _m Glob.mem c 1024 (to_uint _sp - 1072) 1072 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_u, v_v; elim* => c0 u0 v0; call (polyvecl_acc_65 c0 u0 v0 _sp _m 8380416 B).
skip => &hr [#] -> -> -> <- hu <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hr0 hr1 hB0 hB1 hA hH /=.
have hv: forall t, vec_at _m (u + 1024 * (i * 5)) t = vec_at _m u (i * 5 + t).
+ by move=> t; rewrite /vec_at; congr; ring.
rewrite /okp /okv h1 h3 h4 hu /= d1 d2 d3 d4 d5 h2 /=; split.
+ rewrite /bndk; do 2! (split; first by smt()).
  split => t ht; last by have /reps_cbnd [] := vrP _ _ _ _ _ _ t hH ht.
  move=> x hx; rewrite hv; have [_ h] := vrP _ _ _ _ _ _ (i * 5 + t) hA _; first by smt().
  by have := h x hx; smt().
move=> _ mem safe s [#] h5 h6 hf -> ->; rewrite h5 h6 /=; split; last by apply hf.
rewrite /rowz_65 /dotk /MLDSA65.ntt_dotp; apply eq_in_foldr => // t /mem_iota ht; apply fun_ext => a /=; congr.
have ht' : 0 <= t < 5 by move: ht => /=.
rewrite /pwk hv; have [-> _] := vrP _ _ _ _ _ _ (i * 5 + t) hA _; first by smt().
have [-> _] := vrP _ _ _ _ _ _ t hH ht'.
by rewrite /MLDSA65.PolyMat.row MLDSA65.LArray.initiE 1:ht' /= /MLDSA65.PolyLVec.nttv MLDSA65.LArray.mapiE 1:ht'.
qed.

phoare subm_w_65 (c b B C : int) (V W : int -> poly) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_sub :
      to_uint v_c = c /\ to_uint v_a = c /\ to_uint v_b = b /\ Glob.mem = _m /\ UGhost.safe /\
      c + 6144 <= 18446744073709551616 /\ b + 6144 <= 18446744073709551616 /\ disjN c 6144 b 6144 /\ B + C < 2147483648 /\
      vm _m c 6 V B /\ vm _m b 6 W C
      ==> vm Glob.mem c 6 (fun j => V j &+ (&-) (W j)) (B + C) /\ frameN _m Glob.mem c 6144 /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_c, v_a, v_b; elim* => c0 a0 b0; call (polyveck_sub_65 c0 a0 b0 _m).
skip => &hr [#] -> -> -> hc ha hb -> -> h1 h2 h3 h4 hV hW /=.
rewrite /okv /sepN hc ha hb h1 h2 h3 /=.
move=> mem safe [#] h5 hf ->; split; last by apply hf.
rewrite /vm => j hj /=; rewrite h5 //.
have [<- b1] := vmP _ _ _ _ _ _ hV hj; have [<- b2] := vmP _ _ _ _ _ _ hW hj.
by apply (liftm_sub _ _ B C b1 b2 h4).
qed.

phoare ush_w_65 (w v h : int) (V H : int -> poly) (_sp : W64.t) (_m : global_mem_t) :
  [ UMldsa65.f_mldsa65_polyveck_use_hint :
      to_uint v_w = w /\ to_uint v_v = v /\ to_uint v_h = h /\ UStack.v_sp = _sp /\ Glob.mem = _m /\ UGhost.safe /\
      w + 6144 <= 18446744073709551616 /\ v + 6144 <= 18446744073709551616 /\ h + 6144 <= 18446744073709551616 /\
          160 <= to_uint _sp /\
      disjN w 6144 v 6144 /\ disjN w 6144 h 6144 /\ disjN (to_uint _sp - 160) 160 w 6144 /\
      disjN (to_uint _sp - 160) 160 v 6144 /\ disjN (to_uint _sp - 160) 160 h 6144 /\
      vr _m v 6 V 0 8380416 /\ vr _m h 6 H 0 1
      ==> vr Glob.mem w 6 (fun j => MLDSA65.poly_UseHint (H j) (V j)) 0 15 /\
          fr2 _m Glob.mem w 6144 (to_uint _sp - 160) 160 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc *; exists* v_w, v_v, v_h; elim* => w0 v0 h0; call (polyveck_use_hint_65 w0 v0 h0 _sp _m).
skip => &hr [#] -> -> -> <- <- <- -> -> -> h1 h2 h3 h4 d1 d2 d3 d4 d5 hV hH /=; split.
+ rewrite /vpre1 /okv /vinp h1 h2 h3 h4 /= d1 d2 d3 d4 d5 /= => j hj.
  have [_ b1] := vrP _ _ _ _ _ _ _ hV hj; have [_ b2] := vrP _ _ _ _ _ _ _ hH hj.
  by split => i hi; [have := b1 i hi | have := b2 i hi]; smt().
move=> _ mem safe s [#] h5 hf -> ->; split.
+ apply vrI => j hj /=; have := h5 j hj.
  by have [-> _] := vrP _ _ _ _ _ _ _ hV hj; have [-> _] := vrP _ _ _ _ _ _ _ hH hj.
by move=> y hy1 hy2; apply hf; rewrite /vrg1 /outN /#.
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MldsaVfyW_UAGL_Proof.ec ◇
║  kapsam ─ 22941 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a7d75d25b461c655afe5e334e91a53823fd60a625b4990af1145c67b14ecac96636b3413a0b3ff08e052919c755a4653e50beca56425c668e65d39dd4533080f
║
║  94671c9e8e3d9a91e54bbb2cec8b576e84a14ac5f006f179482a1071f906ba32a60d69310ad9d3b81c21c53730260faa03c7b99e79e68c4723533356c7abfcd9
║  08efe693ebdc3e9ef9c086169c35f46374bcd5b9f6f4a4d287c705b83f6bff6c478f8a998c7afc2cc52454f17a3694038a543286ae46a84f41c511713a572a97
║  ded4e473a2001c589a425389c37bebf6b7b02de4bc1041e11e222dd56c706727ab369c541385781efc035c73a45004e0563e4a18c355d7ecc041fd1a6295b516
║  5e9f4b09a2653114b1fb5355686ea914894a0d951f2e8cca256e21f2d22ef3ed528e7a2b5a696abe2bf9e8033978da9cf743068ff9bad01494dd76c7b208c69a
║  ef269950a2215f9e7de85090972da700da9ca4414ee5a6e6de1484561cb19891d2bc93d01f75d720f8614ee222d163e67a12deb11ed9310ee164c2c880e1bb06
║  bdb331aa77597e9c9756b83dd2c1155d4049e2a3ba33966ed0b501cbf9072d02fa11874ef090c988208fa2e72b3cec70630342c445019f1695460f0465bcbadf
║  4469e9d8cb82d4bbd94379b9aaa767d8ad219ddd597bfdae604b6e4b7a3c591b3b249747b067c0c5e959c93ecd776fbd465e9c8cb600984eeb4a668cf6618c43
║  685b40d0e02c147dc0cb0453220b584d65fa8e36babb5e693d7b9789104be75b719833a28780c796114418396bc89f6764e384980743305baa8f4e00cd51e8aa
║  a81ab81e09d72937350f4fe3d4f496432ef49408c456204f308999eca5ce72796d0eb430c4f4c506063c03d7a3c95d9b70a6852a13ba9f522d7f412a64c6f51a
║  05ffe2920725cf67d7d9b02905f6cb8bfbb3cd5a152215f2de12fdf366ee5d6a89f69518045cca89e81a902eda093028a759142d3952634f65240b0166531dc4
║  3445b121cc64fdc5e20fe2852f0c3f281d780a0fa66c9d730713fc46b0f68376b5a8c67c54f8ccdc76cb70cbab2738def6f4f334f069129badf50a809efa0d38
║  73e5f8ae443dd76efd8f091f6ccd45a8150a5951319b2b9abd656aafcb1326dbf4d02a97fe72054900dcc51433a7b595d9415a3c8fc4efee9815375974954bd0
║  aa154205bf8573847e38aa057fbcf997db92225e8508c417ec344af06a0c5155ca5373d5c80e6c2ad3f30bd4a030f52ee22d449652c6205505f18937879000dc
║  8ee84811d872237a540d1cdbf05a1aef3a0ac7bf97b04902173144a85f5db8a38e678f1e79ed0f9b40dba93a50d20b8f9747115e7659c0773dfa8b5c5dcba247
║  36a1c0e407f972d8d5776f0de0d86c715eb65d74143a4526b8fa9def08c6a42a9f37c343f411f644c629ae51df8b97c41e52131ac3c9054db131c35790c80c4a
║  a136519050ae824240d662ad3df3d592b8408353b64dac33da651f98192d069c876db3f8cceee6beb6bfeeda27c15ca98ab23af341618659bf1d39c873552e3b
║  2703c4b06720ea7dc75f84dad787dd885b10efb53ae63f66041865badcd04aa821a4e9ef1eddb7911f0cfd4fea6135564c8e0b05f7f301d4f86bc778c9d11677
║  a08c4aac8183ac943aa4bdac8918721c181aef21d267dba70f0b455e95b8e16c4d06ea64a31f72fa2fae40bf21ee09132f7f14326717331b2fc24dbd638c3ea6
║  692daf5d2170ac5285de4a797e5aae89552b21da53cee8bc144f3da99be62fa13c4df2b5b046614dd541aaa07ec8ee7b50f9cc768c1cbb491cbb787e47f679a7
║  a8c837b6e6a2e21839a207f61c208317207d6241c7270a30e59a209e4cc8f88c42e89045e0561a397515b0462f0bd8bb8f5218ce58a9ee40eae05ae472a5143a
║  dd6223513f68344e14e4b2ab1aee0f52e4a133428d557443ae481029bee15c606b2eed4b25c30eb3ba2f683dd8a74bf3e9f9f7e941b2bf3aa8558e27cf56e1a5
║  b1e32cc2c1808fa94309365d44d2a30982d8f6d1d19f2dca66a52b10cc4afb011a3ef39e319c8e7bad540428289a21881f1c12123b80e88be04f89ea2fc3e7e5
║  edd91b2dee714453b800dfc5c184a4759062bc41cfe6b6449092843bcf63969792fcd613def683fd6ed11c4fe590b5e7e8b40c394e11683dc304d8376f510f51
║  2bf2d775b926549ebf4e16a097d65b3cba7a75108203322c7211ff0bab69028f558fa729767a2f3977bc228958e10546ca6b825eb68566903b23013e51ac9a11
║  34f66f295fa0b5970ceafe40d43219dbd6c957551fe59a74d9519ef652c67f59ddf542a60cbd0f149ed3b87291a04721bd5ddc461a6b9a06e3ce8efcc6cd9483
║  bc226982996be033c0bf9d394beadd594420c364f6c08b2216333b641c526a820a7e267990640800fa9106b2559399e4b1459ad46400b821f63e1b9ebd1bf8ec
║  b6fbda77cd09958111468e966d026b746977e90877782d62342baed59e3c7311426589f45b0357c2e9396fff9530ffac6ab7532421ac48efaa8a462884156f93
║  2f9784d009c4e34965de0f360292c1a4c1a5c88d77bd94f89c6cacb23ea3c5eaaf1f3536f9df1e94f2d0b125320a0e0d852cb281ede4861bda5153a08b20f8bc
║  629b403d23d1b9dc0a22218d446b1d8a234507ebfc9edff7f86d304b48a5d1f18fcc943dfff8237ebee0f08c52809d28bbbd4164604f8e706c3a4be196215e99
║  9115294761b260b13eb97bb8bbde37856285b4292864bd6df13d54a39a2b1525e807d840eea9ce8b9492b627b33df2ee63c058176670fb352b0ed362b26a9450
║  9bdd6f32a574649bb24a3fb77840dc1e5d6361578795aec5c6f922f4f8cdab1baae13b7ddec66471c781f9ad52ff5a9db7a5e940809a049da6a818f82fa15561
║  08283dff5bcf9e9c3169ea4bafa103c1cd3f1265d638c61027129fb4f7b99d975878082ca81787e97a1bcbf9567d3e47af4e18a35f5b0d2cdca7456574768bb5
║  e0d62185e1b11d4cb6dec6a89ce7ce3848cba06c58405a3e3f443cb7ca822bb834a82b5c07756114226e78e781c6e1e513ce6de70a539e982f9878d4497517c7
║  9bb98ae3ae40f7546da53ef515b916bfcad9e77f690f94ceda85042a6cfad62157bb06e9d7468319635e17b715a81432bc586cc6072623c19faeace9e96620d7
║  2b05106e6d9f2337fe06bc9ce35482c858df37d2433c6623d2350586069f452bca8bc8d7010936c9c0a9f6c90dcfdcb4af9b22f30e008c2c2ebf4f67803a84e3
║  060f67f9fba12bd3f5e9a88ced74e2a3484e4072bbfaa2d4a16ee6e7841d050064d5ad822ce71a150698d1dd25083aab202f25d408ce891a2bf0b3dae75cc08c
║  e5968b016e3da2474140e20934475c7f6499e97bca28633da3b8bc492d7e1f3745cc637164fe95c0f2a19fdebbe95d263fb9fa62e1fd27066897289453064b73
║  12da9887d609d18eddfde4fe566c57514deb01418c869ab9facae3bece59ead69d288a19451273789557b4d84109230e660198992909dd2c129ba7b0307d6a73
║  9896ce21e925d8291d8f6ba3a3df313b9e708ff910183360e88486d1717551080b797195f108859879137940fa44e5d3ce869a90c586f24d17715f5e78b05e2d
║  db54bebf6361dc3ac0f8b7c2351eb4059dd7eb2145fee9914ac583ff9474244b65f4af536fe1af9cc9e050e8e091588d55de8fca735ff675a502cdb18fbd21c1
║  4968b6ec9e8f95c09dd41b8051d785615129238b4894ad5d254d2376d8498f2403a1c14e5a53f9b517d18865a51210f1615591dd097a86381d9c70e5816e8146
║  814b9f06ca851453b2963b113e6640c79fdb4cdeb974c53e4f974f8c8f70456ed9dcf731a6a5032aacba6a5a0dfc0905755781ee376e8006a9d8e3122d361e81
║  37c549ddc621a8022a7a7d3b2b2b9be39f306d939a7200c9592cd2b8867ae1b95472d5212f3fe98308269ec7cadf941610c815068d9bf6ef8186f0ff1e84ed0b
║  7783aa1d2dbc7ab30850e62e7bb8ec1031e0d94df3f1f4f96db9556a5648ea31e4136bdde48655f019ac884373e62c89eba1051ae0c17864ed58d2486667c3eb
║  b7deab9232ca39a6f0c608f52b5d63aedd8913bf92e37b570e0a7f1031f352af858f5061349e40d7feff5dcdcd37aaf814c8916eeb725940f2ab2efb76b30f89
║  6bcdea04d8d99b01a9818d7708eff7460ff15387def368894472d621aa401f60e49617055ec357252ecc5891233ba690d6dcdf016586264a9ab74093f145c7d8
║  632b090f304559c7a70d1abb5efa14bc13ebc31a2234a722ca1771560ed4c858b12e7234817dc011b9646b9ad8507eff4fd5eefa2ef2dea67e045670b5814193
║  75bbcf474738cb9afef75367fce31bb66bd80b0dcd78fceb050e417424e48a27dc38e64a5ac65feb93a7b7d30a0851b4a8bdc4c723e40a416b2968a74fd13055
║  5045ffb7e5025e88a82b66f1a751baac3974fac87e005bff42e56a0f41a7bacc3a42b8b8a76404cc9d506abaf57ed0f4d4bdcf30ba7a92e26a70efb264e0fa66
║  b1f5d302e0b4bd91be2641ab7a0079066f0763a567b929c6809f68dc184de334a2bafadd16310bad75b2f699f406b43136d53a1b8a227ff72cb4770836b2f10d
║  52da7c39c25a3ecfd2dc72a82cb5b9d6bf37ca619c9e9c01d3f2cf6ec85e57e32ee1837e37254138fadbc8f4784e8d136419c8f86e90c9afd2ad528a65f2c5b2
║  9465618f01587351a4b54b093bb0be30d9b4cd38db23b7e33fb177129baf78a0de7d8e3bcc0276cc4763ed400f98980c6e0a2194dcf49e74585f0d936d9b68e9
║  46f54549d7f73a240c9d0f5df12d16b17c6348490df114722494eded143b335c5ce5ae2c6cf7a9b03622db0ded550603a4f536c5a09c97eeab7cad135ef04375
║  300abf6e090cf3d6b157cb9be7b97c28402d17b5e0af4ab592a98f4698b053f94ef6542a05a844166f3ce400e150f65612652d0c3e0f8116ee371096c8ffc854
║  2beaad8f8459421d3261ddee66c50466a8d64a981778d67b71491f0f19cf82d6d4dac6ac6251674f03e2ff0c23717afbf091c970ed9a04aa81761064ebb48f52
║  db3bf594e1b7e02bde1ebb5b637908c1e947a4d1e55eba4188606fda2b7856ffac4bfb7ae3a0d9ad15f76b6eb6902c00807d7fdf394fa2ca5870c2fb984e8996
║  7c72b81c0125d8a38c3ee26aeacbf8b0556adea3022643e941a6439f9dc22d35637aba4535c4bf77605d518883c3a6d9bcf7b9bc7da3572be1343d58e0036d32
║  ab5939649813589abf8ddd35613c9bb25e70d0c7ecd90f6553c6139089d756d387ffa970a46cd59ba41fef576f325e3ca9f8692ea670b7d00a883dbf079450c3
║  0dc79cdccf4834670065533525d5f83440865fe5761da6dd42a11466edd75baa187c72f3b5a0b15cd94df0ba5ff3cbb0c1bd27e0bfc3185b036a3a10baaf4d69
║  46123279e2e826f472010e6a47092dd4d86b9001a6ceecefa7787357a7277b4045ad6b2edde69587de236787b181a6daa9eb03bcdc9e9aeed952e0e4d7a2afcd
║  161c24c648a4383de32330be996ae34077794584176896e2c24d5314815ba4ec58fa2ffce7d52c2c15f2a901b883da3e1a17ebf825aaaab23ebdbe41fbc38adf
║  f250837b09140c2abb9b8a6e9e9ad5dd7ac6d13c218da05a0820cc2ee80de8997b01f2dad5ab6188c5d83fe01195ab37c8412ff1e27ad6310998f3cff0aa6355
║  3cb8131a8e86fef33af8aada218cbf97a04830b39ffd4df24432f470269b244dd2be627150923f2ca7e157d710cc0965dfe949958ecf463e549153d652d530e1
║  093d0805d7114d002292904807fe11224c5b0e1955f6f4abeb3408401b4f22725ee8b789389fe3fc36b0e774ef20f50449c46a249f9d8a894421e9080d8ea4f5
║  4adfa1f7447fc30a945759fbfa2863d5061ce4d43753de06ed47cf02d6b4f2aeb113c542bef6b0dc20c81dde8ddbf271619de00182b82834531a12cd00d51ba4
║  ed60dad2039d023a449033c35127ee18e86148e4cd42ede441cd3cfe84e9bf43e1a85dcd842665eebebf7e9534dc701c43718fff199c8927518f6c772043c5cc
║  4aa84f561a97a38a5a7fde714e563e478715b902eee7be3eb7edd10523b7376f7e63774bf1b4f24e0a2f8d8f7658587cf9fc51a237331e9aacdb9faf6341c92f
║  79e57ba0a1256dd110d6e312e35c17cd7e591410202b580114ec7a87a36d39b8c3c0e4a87c8ef50ab91154a57a3b368b0c030a0d464d90a519c444e76a15cfab
║  e5d81d204b250e2a4a8cc2b306a9d042743fa25d45395d11d96fa0650c957dd6cc6caa731817c942c89c34ec97b90de3e07d3827552f2408dafee33880b945f5
║  92b0e51f6712fd2b5244f0ed3b2fe70032bfa689622ca4a6b5af2c95b81fb3b523dc9e940597816dc0a41f4c8323cecc8c08c3747bce07f48ab1905d0f50dfb2
║  521e10c69f995982a385da6318b8e488f371448d76bff073caa1e2b2ebf031bd2ee068faed3adf53b7ef9d54c076f7d05da04ab35eb6729507d1d189164a50ba
║  4a4e59b1c2cf13191c415c6190cacbff0e274b4f7a838a8c91d3d4e1030b3a86f1083a00095d667ac82c3a6773090b8bc1c3d4d5d6dde5e8f100000000000000
║  000000000000000000000006101c2123292d39
╚═══ 1 ═══╝
*)
