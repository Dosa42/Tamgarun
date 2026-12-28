(* mlkem_poly_invntt against invntt of Spec/Rq.ec, and the product in
   Z_q[X]/(X^256 + 1).

   uagl_poly_invntt_spec_h  liftw r = invntt (liftw V) * 2^16 for |V[i]| <= 32767
   uagl_mul_h               mlkem_poly_ntt a; mlkem_poly_ntt b;
                            mlkem_poly_basemul r a b 0; mlkem_poly_invntt r:
                            liftw r = liftw a &* liftw b, |r[i]| < q
                            condition: a, b disjoint; |a[i]|, |b[i]| <= 45561 *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array128 Array256.
require import NttTree.
from Spec require import GFq Rq NttRing.
(*---*) import Zq.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Centered representative of a polynomial                                    *)

op repw (p : poly) : wpoly =
  Array256.init (fun i => W32.of_int (cq (asint p.[i]))).

lemma repw_bnd p : cbnd (repw p) 1664.
proof.
move=> i hi; rewrite /repw Array256.initiE //=.
by have := cq_bnd (asint p.[i]); rewrite W32.to_sintK_small /=; smt().
qed.

lemma repwK p : liftw (repw p) = p.
proof.
apply Array256.tP => i hi; rewrite liftwE // /repw Array256.initiE //=.
have h := cq_bnd (asint p.[i]).
rewrite W32.to_sintK_small /=; 1: smt().
by rewrite -{2}(asintK p.[i]); apply incoeff_cong; apply cq_cong.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_invntt = invntt * 2^16                                          *)

lemma map_scale (p : poly) (c : coeff) :
  Array256.map (fun x => c * x) p = scale p c.
proof. by apply Array256.tP => i hi; rewrite /scale !mapiE //= ZqRing.mulrC. qed.

hoare uagl_poly_invntt_spec_h (V : wpoly) (_r : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_invntt :
    v_r = _r /\ to_uint _r + 1024 <= W64.modulus /\
    Glob.mem = _m /\ coefs_at _m (to_uint _r) = V /\ cbnd V 32767 /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = scale (invntt (liftw V)) (incoeff 65536) /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
conseq (uagl_poly_invntt_h (repw (invntt (liftw V))) V _r _m 1664).
+ move=> &hr /> hr hV hsafe.
  by rewrite repwK nttK; split; [apply repw_bnd | done].
move=> &hr _ mem safe [#] h _ hb hf hs.
by rewrite h repwK map_scale.
qed.

(* ------------------------------------------------------------------------- *)
(* Product in Z_q[X]/(X^256 + 1)                                              *)

module UMul = {
  proc main (v_r v_a v_b : W64.t) : unit = {
    UMlkem.f_mlkem_poly_ntt(v_a);
    UMlkem.f_mlkem_poly_ntt(v_b);
    UMlkem.f_mlkem_poly_basemul(v_r, v_a, v_b, W64.zero);
    UMlkem.f_mlkem_poly_invntt(v_r);
  }
}.

op disj32 (a b : int) = a + 1024 <= b \/ b + 1024 <= a.

op frame3 (m0 m : global_mem_t) (r a b : int) =
  forall x, !(r <= x < r + 1024) => !(a <= x < a + 1024) => !(b <= x < b + 1024) =>
    m.[x] = m0.[x].

lemma frame_coefs (m0 m : global_mem_t) (p x : int) :
  frame32 m0 m p => disj32 p x => coefs_at m x = coefs_at m0 x.
proof.
move=> hf hd; apply Array256.tP => i hi; rewrite /coefs_at !Array256.initiE //=.
apply W4u8.wordP => k hk.
by rewrite !loadW32_bits8 // /loadW8 hf //; smt().
qed.

lemma scaleM (p : poly) (c d : coeff) : scale (scale p c) d = scale p (c * d).
proof. by apply Array256.tP => i hi; rewrite /scale !mapiE //= ZqRing.mulrA. qed.

lemma scale1 (p : poly) : scale p Zq.one = p.
proof. by apply Array256.tP => i hi; rewrite /scale mapiE //= ZqRing.mulr1. qed.

lemma mul_final (A B V : wpoly) (NA NB : wpoly) :
  liftw NA = ntt (liftw A) => liftw NB = ntt (liftw B) =>
  liftw V = scale (basemul (liftw NA) (liftw NB)) (incoeff 169) =>
  scale (invntt (liftw V)) (incoeff 65536) = liftw A &* liftw B.
proof.
move=> -> -> ->.
rewrite -mul_comm_ntt invntt_scale invnttK scaleM.
by rewrite ZqRing.mulrC r_rinv scale1.
qed.

hoare uagl_mul_h (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) (Ba Bb : int) :
  UMul.main :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    disj32 (to_uint _a) (to_uint _b) /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    0 <= Ba /\ Ba + 6 * 3329 < 65536 /\ cbnd A Ba /\
    0 <= Bb /\ Bb + 6 * 3329 < 65536 /\ cbnd B Bb /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &* liftw B /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame3 _m Glob.mem (to_uint _r) (to_uint _a) (to_uint _b) /\ UGhost.safe.
proof.
proc.
ecall (uagl_poly_invntt_spec_h (coefs_at Glob.mem (to_uint v_r)) v_r Glob.mem).
ecall (uagl_poly_basemul_h (coefs_at Glob.mem (to_uint v_a)) (coefs_at Glob.mem (to_uint v_b))
         (coefs_at Glob.mem (to_uint v_r)) v_r v_a v_b W64.zero Glob.mem).
ecall (uagl_poly_ntt_h (coefs_at Glob.mem (to_uint v_b)) v_b Glob.mem Bb).
ecall (uagl_poly_ntt_h (coefs_at Glob.mem (to_uint v_a)) v_a Glob.mem Ba).
auto => /> &hr hr ha hb hd hsa hsb hBa0 hBa hA hBb0 hBb hB hsafe.
move=> m1 s1 hl1 hb1 hf1 _.
have eB: coefs_at m1 (to_uint _b) = coefs_at _m (to_uint _b) by apply (frame_coefs _ _ _ _ hf1).
rewrite eB; split; first by done.
move=> _ m2 s2 hl2 hb2 hf2 _.
have eA: coefs_at m2 (to_uint _a) = coefs_at m1 (to_uint _a).
+ by apply (frame_coefs _ _ _ _ hf2); smt().
rewrite eA; split.
+ apply (bok_bnd _ _ 1664 1664) => //.
  + by move=> i hi; have := hb1 i hi; smt().
  by move=> i hi; have := hb2 i hi; smt().
move=> _ m3 s3 hl3 hb3 hf3 _; split.
+ by move=> i hi; have := hb3 i hi; rewrite /acc_val /=; smt().
move=> _ m4 s4 hl4 hb4 hf4 _; split.
+ rewrite hl4; apply (mul_final _ _ _ _ _ hl1 hl2).
  by rewrite hl3 /bmspec.
by move=> x h1 h2 h3; rewrite hf4 // hf3 // hf2 // hf1.
qed.

lemma uagl_mul_ll : islossless UMul.main.
proof.
by proc; call uagl_poly_invntt_ll; call uagl_poly_basemul_ll; call uagl_poly_ntt_ll;
   call uagl_poly_ntt_ll; auto.
qed.

phoare uagl_mul_ph (A B : wpoly) (_r _a _b : W64.t) (_m : global_mem_t) (Ba Bb : int) :
  [ UMul.main :
    v_r = _r /\ v_a = _a /\ v_b = _b /\ Glob.mem = _m /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    to_uint _b + 1024 <= W64.modulus /\
    disj32 (to_uint _a) (to_uint _b) /\
    sep32 (to_uint _r) (to_uint _a) /\ sep32 (to_uint _r) (to_uint _b) /\
    coefs_at _m (to_uint _a) = A /\ coefs_at _m (to_uint _b) = B /\
    0 <= Ba /\ Ba + 6 * 3329 < 65536 /\ cbnd A Ba /\
    0 <= Bb /\ Bb + 6 * 3329 < 65536 /\ cbnd B Bb /\ UGhost.safe
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = liftw A &* liftw B /\
    (forall i, 0 <= i < 256 => `|W32.to_sint (coefs_at Glob.mem (to_uint _r)).[i]| < 3329) /\
    frame3 _m Glob.mem (to_uint _r) (to_uint _a) (to_uint _b) /\ UGhost.safe ] = 1%r.
proof. by conseq uagl_mul_ll (uagl_mul_h A B _r _a _b _m Ba Bb). qed.
