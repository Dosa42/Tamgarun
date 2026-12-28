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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  4445fab2b4c22c9e04a6a78bbf11b461a5be4ade99eaadaafa69ee4fc51da2254585589f057db31a1be22ae7dc0af4713cde5b2df441dc28a59159cb0f132002
║
║  af528a77d1becec8aafc0ed256b73783f53a43aa32aa5ee7aa56b63ce8ab23f765e82f5dfd3aacf4c136ae27561cb6cadd0a03cbf1e227ad778ec0be5c751b6c
║  6652974cd46000c9f332e0ef906743c2f9f2fdc9d41909964970f918ac5438fa06eb3abca559637531a7414a1adb9f452fbc54c17e7e364df6e8bc6873560412
║  316685ae19a4e34672bf688a3331d90d16dd57041bf55d52e68471326b51fd2932ac73a09f4ab710407a45da0cc3edb9b13fb7535167ee644f1f4fed3ee12ad0
║  1f9a2eaecc6cd52a5b61766021e08c73ab3c04d017308b4e8fb8b26da2e1f771662f4cbcc32bd48f193921fd1c3847d920a773afd02e31b9ab7cf510203c9b24
║  ed1c7eb7062cb6c1cee53c52bc1c8558188c2ce25c84579d1396bd444a2c47caf8a84393aab03bf58c85d9bbe7045899ea4cfddcff58c324c83424070503dd16
║  ec8a0f39724c09266675627b8b0e6922247dd87df6342a83f25315287a8ff41c566d8d64c4b89a358bf46889f78db27a05ada7ce0c7a7701363da2ff83a44b59
║  5d3db9ae505fc0d8bb3077dca5cef56d37a6754dd5d280e639d67b02d4576647644ee78f63d5ed303bc0307327b9a3690fc82eca0d6a06f4d8da15b0e0d80051
║  0a97746b852aaf301dc4546e0de612831aca693ebe2e46e0b5418175e8ead0a511db9bd65dc4315e8cf6f0b910ac9762d4c75fe31d56b22b042941ad6fbc7b57
║  f855cbe14e0210ed721bfe9023ac726f79cc8548e512a83ffb5b657b07d0d401d20bee1842c5818e19edf80891bd1f2ae0e1d5386681d11e921803c44c0d39f7
║  17f8bfb2534e507409d3c97c4fe7b2f6e27d541f3101c1940bd70f3a6c74d407b179bc206e4ce1c41a02fc4ecc3b5fcbedb33685cc9a2c41c65ae840f2a7a5bb
║  f72a2eb75a02061911b42119cd5e360cc15aef6d23eb924153db25c3f6baab978e4cfee20a8bb0f241cf474b52eb1b465cecea172114147d75dfc6f47d88447a
║  6f3c82a73668e6419b46ed4794c8e1086251f97d147de492f476b63ed12b0de023ee400a9f701d3785e481fc83e77241686ed0ccf1a331f0b2c15d3353d2912d
║  844c61115b056101c906f8da6ac8d2a53ed2a3495d0a773426ceb03a2616b46ac117aa6bf5603d4a4bbe2f296db382dd9b18f5f2355d6961def0e716cf53f3af
║  91225d8be2b6ed43df5332f130a6905e37014fbff36b6b2b6789cac05ba30718e209547e9b1f6107bbe204f44179f057013a9ec14d3b5f75ef44890451d23b5c
║  ce094f5eff2fe2dd7d81892770de8016c7d8c9890f5aeb708a21fe02338b20186e9889ae91675a3a55d2896804240784b87d24f51b24aebfad5b954714db7b4e
║  279134c9c7b6dcc61567cd83f96ac37f90ccf1639a49bc6941af81c36e9a3aa1d3eb878baf52d70b27d5945fcec3154959a99e42f8d0d55c0289b3f1072e07b9
║  28b28856f1b71544bbdee9b90c4781b6447ebba1a68f7504340a448a807f2e4f6e2c4a244f2b82ab51cb355b8d09df089a4b6ec74bea1ae5bb95802880178e73
║  7d11a17f597d1626da436374ca66f278ba6055e96e5c6cee4b63782c0a1452f10c1709ad2ab81d76ed2967bb397371fc81209ecb06e6aa2cb9234ec644d4abe7
║  daffff5b7cc495119e056bd631dba60cb768f9a754e2ff69d71b6e77cde7f522489d3ce6a4def9faf01b807cf287d72d4f26c16f90396fe7c5197211331fdf65
║  946d43895ffb196ab36851d2ab1b4d35c0d04784f961a6b87f799c0b37bf12eeeb202ea724d99c9bcb0e903fe45d8fc39ac15ed2e5ceba23479ff3a7b40a38eb
║  0616e653fdc790e76a2a3949e761842ee12e71f7407690d11d6a701a18bb7251d35480a2eec11efb1dde5111497637d4802795c087d8a626665c1eb1b9af562c
║  bff01a941c2cd62c52406bd42b9f2b2c5c6b754a88e8970c578bc79467d3beb7595993ee829f45db3b8a3bbde27da06fd444ad70e936bb1f0cddbf49311b0e56
║  89e5d4726f08fdd204230086c1e9c777bc807314a0d43e777983eb20ccdd98874da3beb990fe5e8f089a0985523cbaf3590f0df0c6de6e342a9fcdce97622e2d
║  231f3c6518d104fd9c2b81e39aa47e941f6e673f6e57ee20313d7b58cdf64b69e805991f5fabe0ade65acf92b03d3066ca51abb3d6e259f09fb6f9a22ac5de1a
║  179fe7637d52c655bd9c8cb4b7c38ffc395576d82beacb4d20db0d5c5307daf665c64cfd11c50dd6b9bdb50b5e27c29776c6d93d74ef33412714ba661d37ede0
║  7f960788095e699004abb621512e8898a5137e4b3b61e951edb5d9981b2dc0f01f167cd72cfbcecdc00dd42714b87dee0180704a631c36fbbab5777b7f06dd45
║  9ac89dbdf638e67cb7dd3f403ef780a996475227c13a1ab09349943c84abc71737cdb60d1e8e3eb5350231a7b9f293f048f5732d30fa97a4a6ec64da26299549
║  7023836f2af8c90daef666cef63c8e0869dc61d6ccfb4b0f18c0d0e4be8bba2f3dab5a2ff509a49dcbfcc49ff655a6d60fb5a9c990668bbbeec22ab00ea3d03e
║  44a566c5902cb3ad90af652c0f04bf3d03236b82e0dc8c1c7b9abc3e85545b24565ac9bb3a2edc17a7a6d20da5932305e5da9364c393bd3cbbf458df782821f0
║  be6d56192e28eea224402a58807bf587780d4f0f02140b4fb63b6135a377fcf32712960a56eaa59c9ec6ac3e713726226a9ea0d9570f82eca383b25a324673ff
║  cf70bc867a31e25e77225a4748512f9531362013894819a4349a560498d94d77501a045701daba18250d1532acd2c4b021a6b519b5d4e301e04f3f7aa14ff4b9
║  629f3c8214cb8613bcf5bdbd07c23b5fa144c26dbfde3d1fa346d9bb1a552770ac1c7bacf93743219ef57b3811634c0939fb007f183042720ddabf34d8e5ecc7
║  d9afcda9fc7bb6799a340cfc9774833f73dda66a5bb2ab650cc7079e7c73c98b30a61fb9cd5555f03c62cba92ec5c1896479dc352cc87b1bd1826181bc758e66
║  e4e914fad89381e7f1696ce276cd62ccceb6ea5f3b642bad4b2b347b6e5a38474ab90dec4b7f79ee329804edd86258a51c6f37c0b6c573c2099bc602282569aa
║  35ccc45ef70c8d981d4201911fb3e117bd67246bcbeb7285a451667e816542e853e2c937c1e447ee0b41e9491e2fe60c76d40cfecf2b3217ab6567386857e34b
║  5129cd868608f90dcbde9a69dd82cedbd050ae86c0abffdcb97eb9a89ca9e504814a38a7fbdc6c187355c860b9ceef57d2e10780c28f6f6d59d936b78552bb61
║  669abea7e86bf49f927cfc1e63b1507497da279c0b75fac9e28bcaadf3695b53bb16c380accad56b6c5abb8ae006b751452b54d578ad1a979988dc4473468194
║  ed5390da98c0af02145c06bbfcea18ef1450b0c2ed352f128ea8f1557b1bdd357d97456bd351c7a4232dee7635bdb5c727e39aa144f3638d8583cd03bdbbb1a9
║  e062500ae4f93746d959af74749de37e90d092d9b0ab309c32d21f1575362aa981afee4c850f08cbe4032c0288c5476e7aadb72c1a3cba79636847f2c4fe9b2c
║  2c0f93121daa5b1af0812f8c3810d494814e70e38cd469029e8d5214dbddbd6219cce9c3f47cf01af8b81004aaa9e82bbf85a3e909398a494bbd00ef56f69cba
║  f05d41a9364d0bb6c9d1a5aa15f1d5671b6a394ba43c86906dd66d76d47e2a3c122d6fce11c2b972b8971d21d6afab3dc88f7f3f794736bd29f8488339947592
║  adc8fefa84b283af5bcde704f9e15d5490654aa9a31d010d0c0b991d0ecfed802da2638bae0acd4ce51e6f141146eea612376a4795de1f5c391b5e99c7ca2bf2
║  d0471094c1a3f374a3d49b5e8d8cc2494cb4e17306810be1ba1a161823b30ea1e16a8320fea8d925e98f9dfb9721bf2aba0f2002ca2297c9c0f54662cb39a42e
║  8e2a18db3b12c81fa1c0db4fcd3d3f4585113efaa0935bd54aaedff81ee2f44d07cb5ac44c51ee7128b59a5f34c14cb5090f0a42b4e43dca9cebe622a204c041
║  d96ae4a96329123d8123a6dc4561d719c50f7afccb1d8cfa0aac9377d0a22a10f94d06c5a3c708aba00afee96a88c0f32b51f2d7066c41a24bb2f61992fd0e4f
║  d20692607c259181a61af9254dbf26f30ba01042be9b8bb6a8a0b1e9fe18c70a619767a52c9fa7b72057d37cdb7da085d929686c821e1be6370464c7ac47a358
║  3cccd2ad0b4d40cd8fa0f4c9a03932b370cc855da286dc43fdfc3bd9fb761bfc70e1501efafc743b20fe32da9d7e6ea9d63487090b1cfd426517b428bfe39adb
║  16bf4a79c56494dbca60931ff080baf9188f50e3422cef9551d12b598c25e2c47343436947033a77bf27926f271eb3ee2d9b324d86a54cbbf63ad52a9cc63d1b
║  e640f1cef74b54ced0af565949d25e769b46b002f8e5b99e96362e191a94625f68158e0a75b63aa7d2375d2e201ca7fee655d5fb5f83817e69675898db563fcb
║  67b95aa402cbfc42d97053465427301d3492dc393dcaf3a1c95433591f790951e0531ac7d1b6eff304168bc473b61cb8ddc880c027bdcc4a0ade11be19e2cb06
║  301b85bdecc423fe43767a657d6aa3ea78ac5690467786996510fa15cee4944971ef66407dd6df12e04797afa3c48d9f7a788915e72976b0300b901714ed700b
║  546b7d1340a7e7f09b59c77a0004902e83213ba0b0824a207ef6d43c4055a2b0ef0103d2976ae643eaff48f799af62ffc141de8e822d08695d94f3c752f4a3e8
║  3787a06afae6b48aebb98a7fea7fee67f9d3a8d1d4a157fde5ed9f27ff4f15bdf20d957a9e7e2be8c8decd53fbaa2e8d909afbcc53b46f479067dc10f394731d
║  53e6d324927a73401de9ed3ceb10c2bd5886df5545b02484f6d322eead3aba2825b16adafd37402209068af3e9b4271fa86dc2afe08abe0f9ae1dbcbde0003c1
║  89ef7c5721c3085d5662f94554ff494594f93981ee071b10594905455cf782ebcbaf51d095f7a9ae3adcc431d9b7e69d31bde7bacb7cd00f9f101fe8c775c40f
║  2ea766890e1d5406035eb874a2e565dd6e64436cb778051d2acdcdfae648a57f1ea37393c7a49da64da9066b36662756ff6e6efb102d37237239719d93b13f27
║  f5ba7944e6151348d695fb9b71c66f74586791fb35c50785e93bb216dac3f7fb04ba9aacaf3299e22d8e0ac2ef97f2e301afefbeff084d1fe28ce953dc6cbeb6
║  2da74b06202704bede5e9b0ffaaf2581fe7cf62e3f76442b61ce72d7f2e99c6dcabb65df08b8574af22de1397583fe5fb258889f448765abdd6082681bab3835
║  099c856b06de071d282b6c11b2023e32b9524e9b49006bfefdb7f2f50ad1188c767d3cbd372628c5bd6c9fb4d1b4657e06fed635b803550198efb6e74e58bd60
║  85e1edaaebd3e8b40234a4898e9f1855753482b70546cd629dbbb2fbaf136039bdf77d78124c302e7470920726253c925cf3703a8b383fabf0f9529b91fb9bd8
║  9a3949cf8e0cb9513d92dc5beae582c188e31dc9febaf578511df53523671069588cd337bff2637f2e9c908770a7bf9c12405ec6b00c4ec485e721b5ae1f6122
║  b8644fbaae0736a35bda3fe0057d5fad2eed8e1df2dadf56a713ef07c052ea4293c03e8b086f02a62613938624a736f96a5839081f66d922679c92e0e4e76c2c
║  a21ce8e7a9abc40c936aeb6be1884bb1f8f06539c47c5628c15323e82d3ee01d6e60f9ef877a5e36c0056dd32cc0b0ece6686c69b8d4467bf1d58ec2fb10e296
║  a305a041ac77e4a051a29f4e77791c57da4727d9c915e81c2cd79933353ff403b8055c29e71bc050c52472aec44a6f1fd06a0d15bb56e2e3d6aaf2617583e914
║  09f308544bb47b88749f40b8b42511e38ea1183c96ed641d71bb231d8d8db9b19e96b07654cb20ba4ad033c69b0021a58748c7831056ce9aeea4d931da9b8975
║  d4aaa2d4c6b1ad40f5a25316fa90d28313aa6837599aa27fdb08aef4aa1b77d4b3bb725d2ad9e8143f4ee531c88365fd7dbc07bcb5bb81542773757ca9252be8
║  aac731a548130f2dbce0a7ee8c8e51c45a7fecb7aca4d5c830b7d8ca792c0d5adc8e6c842be42728ea8001bcdd0ca304628dd5e28fdef13ba2d7e49630ba2652
║  a80c3dbc31a5aec1a9912563962a06fc1937a2d90123069928ae07f3979f07e7f6c471b221461899614a8a2e2c71ac50b9d77535554554020540545128922b07
║  2bbdf8e16c0a3d11723f1a8f764944428ae35ef19cd6277151b30f82b5e0b7fbf5610d183366141b3528bdda1069d090e77e6504a8fec1cedb25b48faa4c4b04
║  2f785a32474a6a530ed96f1f28d6bc7939e9cd7c7c321bbe14a85d4927c3f2d1edc171638ce1ffc47a55d8c8e2ec102d1fdeb6cea5cc08f1c6d3982f5266c1a6
║  5827503a300f24c1ca2f9c66f86a157cc67ad7c9285db0de0de7a32cf4521c0ef08b4dc01190b5fed3b87d08acde5b5992d4827a894ee96470058a1a3e7ebbc1
║  0e144854698a8d99a3b1c8d4d9083f40656a82bbc5c9d9253974c6f6060c1c808391ac04356485c2e8f6f9295688b9e0fe0c587072a0b7d2dbfcfd4665baeef0
║  f1000000000000000000000d171c232b313b41
╚═══ 1 ═══╝
*)
