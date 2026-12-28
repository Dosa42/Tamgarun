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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4d680180db9f6327eae4efff3d828f9102cbc539d3d4ae91f746a355d3db1f893a258224ec0ffb3358aa6495edc5ffbbbc911dad311d81874e568b4d12599302
║
║  420c22aeb22c492b2fe2ca32431b8f1607c1ef20236c5b6a55c641812cff57dc45fffe0a49b1c8f069d3fbdecb07815d3396585a320ace2659bfa86e07f70433
║  2eb7f76b90b6b3b4be12e6c07c168184ef2d7cfaee0e3ecbac3cb85e75728f214f6fb1ab6c845d8e708c9478664a9b2d40d89b4eb3e367c24d3a1546eacda324
║  84c7485df13d0d8f531d925ef7681c47800a871bb716ca684067c3eceb166c003295237f5c59b3881af53a7bfd26f2e7dfa235af4887ae896c11ed9879ac7d51
║  3260f9a8d958a876a25dea8bdc61ecf4459c5d734e58873bc1f900e5958d7a0a2cbf701ef910a5471d3e1a579c8c25aecbc3ef4a80e25f491e69ef79355ce861
║  8d9775dcb882b9bcdcc53a977464fa8d994813ec03375530f6325597de3e98ec7f3121827d451dad63b96781fd40d4d67d1e9778c2a6231892eb7a0c6a8d9dfe
║  8488ef9e61baa21cdc8b6f0858de32486ff2145756e5af95bfa4951b3f28b65e33baecae7cfc142b24053ce95f9f172a9599fd02998357b82d32ace1c06bf7d6
║  93800f48480ce7455085b67268e8019884cf260d2ea26c73c6a2f5302ad896582b244cb195dc7280539a5881052d7f887b864e611a8bdbb9c0ca6bb63036b9d8
║  1e0e16d4b47e9e75e9eafd331d1324c92a98ea08db5be5d90340f9217a798a5b37f78b03d82b9fcdb160249432a9d354e5c6887b00ffe15b8eef416ca17d2700
║  3251b5a7f9a37aa4c065fb1aa0196be823c1f71349d7a4c85e9b40fe735b46c8e58f1a81188ef3ca9586c728b0c11993ac9d20b20b6d366021456c1beb46ede4
║  fb8f8789460d7f561e3128333c39f739eff2a789201e037fd1df4e6ae8399a99c9943c265aca43fbc0c45d161239efb2a91a37fd6d9cd8e6f3897900e7370cc7
║  c1085d7bcf680e4cec727b338d647751481ebcba23e9ad39d79f02edd7c46b11abf75d17136da22b2a71d5a4e87503b0c7d78583dcc625d9b315ce8f7be075b2
║  d07957a0e1f74ffcc663c9bc51684226a7bbf206b7dff8a2a6464c59e99140ed66f6e398054cac8fc881d434d0dd50c11f4611f88cb32157432aa2306c6eca26
║  3a041ceb0af2a0a6362940015e33e8398a148937eead258e7907519e85a96374c0364593b00689fab122377766b4e0bc08ac438d2f867c96e6f31b192ae52b47
║  874f4862a00cf234ef774a2dc979f25714ad72b146408d9a86fd34bacbcef8363e7874171064c4912a348f7086d4e8c963624ce07981d672aa09f9c7bc3af933
║  23fc630dcc44339800330b39d9f5e78a1f472ca6b064ba309e0f14e7ccca77e1f32ac8ba1914e4b96f5c241e0b6be17aabe51626820cc51c6227ab4e3a723e80
║  88c5e77885029f0a67daa684169b7cad0ad4c0a0c80fd3d0199981b7642c403ea44cddb9a642091ee2eb978b104c96e881f88dffba7c27814619f79baf91e002
║  2a6a8a9c2a61545165a6ac3021d313d7b65f24ee8c7efbdfc1893e15df7171285b5f4dadde16bc25373420d5480bd8ca18074c0af1574930919035fa71de5cc8
║  343f847fc4524d8c9e627a9b89a1b2fb736e64074e1ffb2c4d7577b1854e6d29b882a4e61edbd66510524c05d9b36e4d9727bc6f5498cd671e90082ae772c53f
║  3c7561fe5012eafe68e7252bd957d454559ba29941f7a4240b9a0c18759995380f405553f7c1197f79bb949c8f12299ab0e3695293bcb603d7e7066f69d45313
║  f95e92f8d2fa2e32871f96bc5ecc5015cd7e9e63be2d942b0e792936fd6191246aed2ba426da87be0a63a5eff8af5266817b7979e575674f0a05c7bcdf92d8f5
║  440e37b3c720a587123ee4430ce7d4386bce381b5f74096a97df96397ac0c399fadc73b53f18d5a479e9172cc678fe2de477363e29cd7f2c8833fab5d6a20505
║  224b1727dd7249a144f9eba5345653fd35927cd44b168e8863df2cd51f34600987d57b236105126ed0558770dcaaf46c8d7553fc97d6990d54e7e43741ce0b48
║  f5e74e804da0af4504fadd8fad901626296c23272bf8aa1d9e3e0b814d089546a9448f695611552a139d4ab89ede4246d70f63544b0398ed19b327048a375c85
║  e1cdabf1f5da49e70ce4165a8ff8b29cb59df853700319a7975d40e2b2950127f68ac9219a1b807bb00af47e817421df15fa5d3348d73d681c578ec211a8fbb2
║  368c742df7ebcbb8013ffe8d0a4fc7910021b1f68deabf26a95a157c459051378088dd3b3070181374ebd84156fafc19dd7c4697b383956eed61a20c80e5abef
║  4184292ac4eb60a48be0cc6d0251bc619d00c913a5b23e0137a59e3f4b7ecfc6555ccedbc4ff117868e2daf493a83660e06f0c1b800e4153145fb043195e6e37
║  63d05678224a3a847d04c27b393ad99868f9ffbdda84836d7a91014788751361e609b580a30b39cc95bd00476016f59a22fd62c57ef0e58505b85cab19345d91
║  9271e496d0bc14212e378e5bca98e0df003f6d48630f163eaead83c7b115a2be8f7322bc4a3f0db35ceb8168e6f6fa703dd873e6707f9d87dbb7277c3872b809
║  b4b9dd893dccfb50be218fac2316e3af56018fc1f723a1577f3cda3bd37ca53c9bc512f9b079f96ff90f664fc9b4c04948eba068e5f53e8dd1d759c016d4add6
║  e2b4c98b58a0e96d880510136c7b1418e9c047811e4e45cf12d0db4e7bf6ee75d01d34ec6b77eebe9c75c93aff8bda4a07d3446271f84e7634a486b7ab1f7a41
║  c99bfb3072646645ebef64f949b43ca96353649af07354b6921510fa2b3b25ddb91d7c636afd8c5bb6149d83b27a0329ae2acfd54b35e95d83009261e037af3c
║  11f5242ff7122282ea7ac11f301e4224ba384df840df25c3c4786093911b6c822a46c4d17aa7b6514539eb2fb09c0dd5587c8df272db52cc507dc71db1176a42
║  788cc8bb3f62a68d86d47edb24753f2a20260be3d6d2e95871a732fef6d384670421cf010f8d5be3035c32d8f95ab9e15e9e333f23bf3da49ac360c8f603de1a
║  5630e8e76cb370d8baae5caecfdd995ea91a310d3d9acb71aa9ea6ef1e2c34c6a4a49ad9e2270ec255bfd0050295b32b46b97f6d6258fed2ff7070a19c390ec5
║  b7bfac9250ac3c30ac45d2ea02f51eb4b8f86c04a32b8ccc59ff758f01469c4df67fdb43e9d41712779f0844ca1bcdd227c9ccdcc523be5ad1eaa9849cc97ddf
║  1798af28c47cb47837b5f85c84f1a01df6851f213165d8ea1d5d16dd94601a12aba27327d6b89807a41420f02e73eddb73299e72c43cfb1bad213a69a9f101e9
║  f9deed1ad74e480e06dddfbb8375849765fdefe6577c0e8fa314653edf94af812e463a16f995b4bf056d4870b73dba11654b0c737187279a883b34f60d005ded
║  e0897fe2190275b0d5aac9761877074850de26656bbd0e1b3e88ed54dad08c00e83ef0d4af686211bd19b66cdcb339c4c223ade7b3dea1a3a7ca190b7c0a3d57
║  4b497258aa29ddf7c8a9fe4fe3af86d8204af252a8dd68fd2de15b967b7c822d8fe294a5dfa6d94b7219624b8e449ee6a9752a07919d837dd6671a124d9f7e82
║  5051385c11d81a65b7934651dffbe848dd6128237a0f073fe40f63f36b2dbdd28def8b5a114491bfc96b0bb66a456d306bb0fc62a788b1430374aa09cdf1aeaf
║  fcabd2da6454df2efa0103e02a91a66ccb807d7b9a094aacc64b719664e5f12edf07e75e0577a7fa67cb8cfc4ad68349877263bc9a91609f0cc225db871f6827
║  6bec3bfadc7c00fa0ab9e1ac4154e683b297dc0d6665c6411d6e7a7ad519e67ff90c2d2eb121fb424fb121d1e95228d8e7b1a1626354981d2a906e97320c0c98
║  154ba1a9c2f1647afef1cda6bc5a5ff681111a1f48132a81851f0763222606544c92b20e0888c3f63321cb928ab3ecb1e7b9bbefcbefd43f1435075eb4835e08
║  36da2ff333dd261498aed73755bab5900e055c79d603a35d21b1e87433e90948cf4e2587d85a73a5cc9b79b7d2da1e19832e574917ef8c43e1b7f1635f238fda
║  4773d008c6cd338bed8c3d8364f58f58e2a3ffdd29d7286d805e377963c61e6c3bac0f2027b8cba33d70b3adfa91e7eb3b2a518bbe3d00647b4d7950067533aa
║  ec4f21bb53c3c9690ea4078ea586648cf3fe1c9d20a89e89cd39204b5bae2fdf0362a059c663a98e759bd9b6ef22bd43723e5ab778a4e315f1792b031843af33
║  c4dab14972af6b74be388e880c11697d2d489bc94fadcad01e11b8726290384fc3c867b1896ece906ef1591e2538813d95f8cbb89758b056ae7c0c0e5be53d79
║  9e0f1d950f85613b80910f814d000e50fd3dd9d32d8d23e31b46a8aa40533098cf119e9fe07a1245a1f38079a99302bbd282dc0c42ed85f3fff6a6f9ac0f8a30
║  a04ecdaa7b9cadf981aed0ebda8120b0a620628a33b61444eba468aee73b2396917e72ee584dd9f3984948f4c0389fe4720eee99e4ad1668bca5d0f9727d397f
║  8555c49492b706dec38c0d914c84b15c8f9d976526d7aede87761247370ba52a5ca93cd6cebff70eb9469bbc0a21ade69da504302e9bd1b8e105d4e27f8aee25
║  a27ec62814ab5fdb0d2540960033026e97a5972bb2f26e4befd1a4460c01397decc74935f480e1f5f7e0a50a8f5e6b8b6b90fa14a130342eef19f724bbd1ffe2
║  3f6711f0733ecfaf13115a45b97ba835340b6f827e06344a7ce12dba77f3a9c648afbfdf491fb2864d033562d601c81256394cd8ccc636640a54eca92bacfcac
║  4be8ba74c05927bcb220a71c4ed2cfc7449ea45a3767d3ff570709c5a19db1690f2f4c63576f754081becb02ed9ae6845ab94d14da0e33153ea0fe5b24298092
║  7e3fd813a0783b91ebfc03c74feb82a27537c67ed5741d588d3c343fd4d8b0248f54a5a84092dc7b23297dfbaf29768e5f9c62c098da00e4e32ede205bb91b1c
║  8048446b6796c5d18cfe5669408db5852a0a7873bc660b1f361db7661075474e179f8fd2d525f6ec81639529742b2db000c54c794f9fda2a036e51cead008b96
║  80d537c788fca0e00cee6db12c63656464b76b89e64dc77e96f13760a7ba7432738cfba481f2823e67fc9dfff65a47857d758b5469227ad5f2620a058c1d1566
║  6fa5b1953e0a0b1cbaf04824bdb37a33f3bda3a4f0303d3c2cc01ba19c5081b1aaee67a6cc243cad8aaa068a91575afc107fb3b5a10892b13edc83a7645ee7c0
║  dad8cac4ad36aed9a4c497d36c710f72dad2a977b45b07d32f81a27a90bc30fdd43ca92ac2a0206a049cf130367476c38f015540a7adec3df02ea893d43d204f
║  2f0b36233c254952299ce15a60181cc53c15b9987be99efbd4f2ad466f583a32614b3c67f6ca3171cbf7a27cc0ccddea5ac2b0b7908a2040d2df42d3a3b84f33
║  e048cdfd334c1e2cacb10099c8064f8604b0aeddd1eb0314f0b4a3b62313008ec8264d009ba767435b49606635cc61919da0503df2ace61715db6c565839180f
║  3a888122164a6dcdd695a1cccc9988701e17fb406025617276cde43a556a870c273697821a71b00b03ca75266c24b33c03ac0a89b62600eb2497a16caa440d86
║  d6998cecbd0166c9385dedd1f23bd36396308a71cc6e20cdb59f34dd49ac994292b8bd52ae86329cb941e25b7542fc6fee45487dbd1a3267d4f09808780c9d68
║  af7eb1edc4ad83053f58debc526c464db6f3f20b94cbe3555de544d8c3c11604e9efd59f1a512bf18ef9689853dc7abb7934841ffb6dbdc5e98b50bfbf4ebd89
║  1676f0ceaff8d3589b0c883dc061e5b613097453b49ba0dd5c9606cca9022d656322195df4780c396bb34f196725b6bd797b15048de918fa1876aa2309da852a
║  70a29b99580984a632826dc50b5bb21edf8ffb74468828f0ee43e6f3e7fcf866fc5330d2e586f2162b19690bb379fd829b9f92e001640633b57e2e4c6e41cfb1
║  a708e768a24e012e8727d2e94252100472bd7c40d08214e0f1a5a27eb712c5a1645007309929bac173d25e20157be857b6e946565967d9426e1023c383ee3d94
║  6d36c45c8d49fc044c9ef9cdf0da3b8a848064ec8e1835c421e4a9f50994c42bd8a7b62721031ad128afe21419e64e0c2f57fe76e78f114d6ce591bde68da1d8
║  bb562cf103dc3c0da82abd77eed515e14c49224ff285928e571e74a192f55e80f7a6e040b6cd05d38d657f80f083d6253e43a70b8cbf41cc83e1309aca25012f
║  60bbafe085b9a2c6f8921fe3536540dd15ec9a96a2aa1118407767b15d7626c70f51b30d9553f48dc40943cb60c8d32fee5b5f5e8df2735d609d075329469a41
║  05eea2e6e803576ee922b76bc34db4200f42ffafcc93f72a36afffdbbe6a8c7c3938ed30d798adadb973855735d9cb10987627366bfe12c9823a45dea53fccfa
║  df9ca07e7bf7029b09cbc44e1b2b120eb996b3972bdef2359e8a01e4d6b55b394127097d677f0d45b4d25c2d50a1b5cdfba44f97d0ec9d76ec6ee403cdfcbb00
║  fb2e2fa8ebf907202d3b64686c787e8da2b038475f929aa00f282a494f758b9ea7add5d60939468aa6b5da29747f8c9bafc3d2d5f1152a4c5debf70000000000
║  000000000000000000000001061218242b353b
╚═══ 1 ═══╝
*)
