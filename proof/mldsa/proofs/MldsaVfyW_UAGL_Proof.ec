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
