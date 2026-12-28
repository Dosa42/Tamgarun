require import AllCore IntDiv List.
from Jasmin require import JWord.
from JazzEC require import Array256.
from Spec require import Parameters GFq Rq MLDSA_W32_Rep.
from Spec require VecMat.

(* The 32-bit representations of the vectors of polynomials *)
abstract theory W32VecT.

clone include VecMat.VecMatT.

import Round ZModQ Zq PolyLVec PolyKVec PolyMat MLDSAParams.

lemma invntt_obound_add_eta_le :
  0 <= invntt_obound /\ invntt_obound + Eta <= q - 1.
proof. by have := param_sets; rewrite /invntt_obound /=; smt(). qed.

type wpolylvec = wpoly LArray.t.

op liftu_wpolylvec(wv : wpolylvec) : polylvec =
  map liftu_wpoly wv.

op lifts_wpolylvec (wv : wpolylvec) : polylvec =
  map lifts_wpoly wv.

op liftm_wpolylvec (wv : wpolylvec) : polylvec =
  map liftm_wpoly wv.

op unlift_polylvec (v : polylvec) : wpolylvec = map unlift_poly v.

op polylvec_urng(p : polylvec, b : int) = all (poly_urng b) p.
op polylvec_srng(p : polylvec, bl bh : int) = all (poly_srng bl bh) p.

op wpolylvec_urng(pw : wpolylvec, b : int) = all (wpoly_urng b) pw.
op wpolylvec_srng(pw : wpolylvec, bl bh : int) = all (wpoly_srng bl bh) pw.
op wpolylvec_infnorm_lt(b : int, pw : wpolylvec) = wpolylvec_srng pw (b-1) (b-1).
op wpolylvec_ntt_irng (pw : wpolylvec) = all wpoly_ntt_irng  pw.
op wpolylvec_ntt_orng (pw : wpolylvec) = all wpoly_ntt_orng  pw.
op wpolylvec_intt_irng(pw : wpolylvec) = all wpoly_intt_irng pw.
op wpolylvec_bmul_irng(pw : wpolylvec) = all wpoly_bmul_irng pw.

lemma wpolylvec_ntt_orng_bmul_irng (pv : wpolylvec) :
  wpolylvec_ntt_orng pv => wpolylvec_bmul_irng pv.
proof.
rewrite /wpolylvec_ntt_orng /wpolylvec_bmul_irng !allP.
by move => H p Hp; exact (wpoly_ntt_orng_bmul_irng pv.[p] (H p Hp)).
qed.

lemma wpolylvec_srng_ntt_irng (pv : wpolylvec) :
  wpolylvec_srng pv (q-1) (q-1) => wpolylvec_ntt_irng pv.
proof.
rewrite /wpolylvec_srng /wpolylvec_ntt_irng !allP.
by move => H p Hp; exact (wpoly_srng_ntt_irng pv.[p] (H p Hp)).
qed.

(* Monotonicity of wpolylvec_srng *)
lemma wpolylvec_srng_widen (pv : wpolylvec) (a1 b1 a2 b2 : int) :
  a1 <= a2 => b1 <= b2 => wpolylvec_srng pv a1 b1 => wpolylvec_srng pv a2 b2.
proof.
rewrite /wpolylvec_srng !allP => Ha Hb H p Hp.
by apply (wpoly_srng_widen pv.[p] a1 b1 a2 b2 Ha Hb); apply H.
qed.

lemma wpolylvec_bmul_orng_intt_irng (pv : wpolylvec) :
  wpolylvec_srng pv (q-1) (q-1) => wpolylvec_intt_irng pv.
proof.
rewrite /wpolylvec_srng /wpolylvec_intt_irng !allP.
by move => H p Hp; exact (wpoly_bmul_orng_intt_irng pv.[p] (H p Hp)).
qed.

lemma wpolylvec_infnorm_liftE (b : int) (pw : wpolylvec) :
    0 < b <= q %/ 2 =>
    wpolylvec_infnorm_lt b pw => PolyLVec.infnorm_lt (lifts_wpolylvec pw) b.
proof.
move => Hb.
rewrite /wpolylvec_infnorm_lt /wpolylvec_srng /lifts_wpolylvec allP /= => H.
rewrite /infnorm_lt allP => i; rewrite mem_iota /= => Hi.
rewrite allP => k; rewrite mem_iota /= => Hk.
rewrite mapiE 1:/# /= mapiE 1:/# /=.
have := H i _; 1: smt().
rewrite /wpoly_srng allP => Hi'.
have /= := Hi' k _; 1: smt().
by  have /# := incoeffK_centered (to_sint pw.[i].[k]) _; 1: smt().
qed.

(* Reverse direction: spec infnorm implies word infnorm, given range ensuring incoeffK_centered applies *)
lemma wpolylvec_infnorm_unliftE (b bl bh : int) (pw : wpolylvec) :
    0 < b <= q %/ 2 =>
    bl + 1 <= q %/ 2 => bh <= q %/ 2 =>
    wpolylvec_srng pw bl bh =>
    PolyLVec.infnorm_lt (lifts_wpolylvec pw) b => wpolylvec_infnorm_lt b pw.
proof.
move => Hb Hbl Hbh Hrng Hinf.
rewrite /wpolylvec_infnorm_lt /wpolylvec_srng allP => i  Hi.
rewrite /wpoly_srng allP => k /= Hk.
move: Hinf; rewrite /PolyLVec.infnorm_lt /lifts_wpolylvec allP /= => Hinf.
have /= Hi' := Hinf i _; 1: smt(mem_iota).
move: Hi'; rewrite allP /= => Hi'.
have /= Hk' := Hi' k _; 1: smt(mem_iota).
rewrite mapiE 1:/# /= in Hk'.
move: Hrng; rewrite /wpolylvec_srng allP => Hrng.
have /= Hrng_i := Hrng i _; 1: smt().
move: Hrng_i; rewrite /wpoly_srng allP => /= Hrng_i.
have /= Hrng_k := Hrng_i k _; 1: smt().
have := Hk'; rewrite /lifts_wpoly mapiE 1:/# /=.
by  have/#  := incoeffK_centered (to_sint pw.[i].[k]) _; 1: smt().
qed.


type wpolykvec = wpoly KArray.t. 

op liftu_wpolykvec(wv : wpolykvec) : polykvec =
  map liftu_wpoly wv.

op lifts_wpolykvec (wv : wpolykvec) : polykvec =
  map lifts_wpoly wv.

op liftm_wpolykvec (wv : wpolykvec) : polykvec =
  map liftm_wpoly wv.

(* representatives with the same value have the same Montgomery reading *)
lemma liftm_wpolykvec_lifts (v1 v2 : wpolykvec) :
  lifts_wpolykvec v1 = lifts_wpolykvec v2 => liftm_wpolykvec v1 = liftm_wpolykvec v2.
proof.
move=> h; apply KArray.tP => k rgk; rewrite /liftm_wpolykvec !KArray.mapiE //.
have := congr1 (fun v : polykvec => v.[k]) _ _ h.
by rewrite /lifts_wpolykvec /= !KArray.mapiE // /liftm_wpoly => ->.
qed.

op unlift_polykvec (v : polykvec) : wpolykvec = map unlift_poly v.

op polykvec_urng(p : polykvec, b : int) = all (poly_urng b) p.
op polykvec_srng(p : polykvec, bl bh : int) = all (poly_srng bl bh) p.

op wpolykvec_urng(pw : wpolykvec, b : int) = all (wpoly_urng b) pw.
op wpolykvec_srng(pw : wpolykvec, bl bh : int) = all (wpoly_srng bl bh) pw.
op wpolykvec_infnorm_lt(b : int, pw : wpolykvec) = wpolykvec_srng pw (b-1) (b-1).
op wpolykvec_ntt_irng (pw : wpolykvec) = all wpoly_ntt_irng  pw.
op wpolykvec_ntt_orng (pw : wpolykvec) = all wpoly_ntt_orng  pw.
op wpolykvec_intt_irng(pw : wpolykvec) = all wpoly_intt_irng pw.
op wpolykvec_bmul_irng(pw : wpolykvec) = all wpoly_bmul_irng pw.

lemma wpolykvec_ntt_orng_bmul_irng (pv : wpolykvec) :
  wpolykvec_ntt_orng pv => wpolykvec_bmul_irng pv.
proof.
rewrite /wpolykvec_ntt_orng /wpolykvec_bmul_irng !allP.
by move => H p Hp; exact (wpoly_ntt_orng_bmul_irng pv.[p] (H p Hp)).
qed.

lemma wpolykvec_bmul_orng_intt_irng (pv : wpolykvec) :
  wpolykvec_srng pv (q-1) (q-1) => wpolykvec_intt_irng pv.
proof.
rewrite /wpolykvec_srng /wpolykvec_intt_irng !allP.
by move => H p Hp; exact (wpoly_bmul_orng_intt_irng pv.[p] (H p Hp)).
qed.

lemma wpolykvec_srng_ntt_irng (pv : wpolykvec) :
  wpolykvec_srng pv (q-1) (q-1) => wpolykvec_ntt_irng pv.
proof.
rewrite /wpolykvec_srng /wpolykvec_ntt_irng !allP.
by move => H p Hp; exact (wpoly_srng_ntt_irng pv.[p] (H p Hp)).
qed.

(* Monotonicity of wpolykvec_urng *)
lemma wpolykvec_urng_widen (pv : wpolykvec) (b1 b2 : int) :
  b1 <= b2 => wpolykvec_urng pv b1 => wpolykvec_urng pv b2.
proof.
move => Hb; rewrite /wpolykvec_urng !allP => H p Hp.
by have := H p Hp; rewrite /wpoly_urng !allP; smt().
qed.

(* Fully reduced kvec coefficients give liftu = lifts *)
lemma wpolykvec_urng_lifts_eq_liftu (pv : wpolykvec) :
  wpolykvec_urng pv q => lifts_wpolykvec pv = liftu_wpolykvec pv.
proof.
rewrite /wpolykvec_urng KArray.allP => H.
rewrite /lifts_wpolykvec /liftu_wpolykvec.
apply KArray.tP => k kb.
rewrite !mapiE 1,2:/# /=.
by apply wpoly_urng_lifts_eq_liftu; apply (H k _); smt().
qed.

(* Monotonicity of wpolykvec_srng *)
lemma wpolykvec_srng_widen (pv : wpolykvec) (a1 b1 a2 b2 : int) :
  a1 <= a2 => b1 <= b2 => wpolykvec_srng pv a1 b1 => wpolykvec_srng pv a2 b2.
proof.
rewrite /wpolykvec_srng !allP => Ha Hb H p Hp.
by apply (wpoly_srng_widen pv.[p] a1 b1 a2 b2 Ha Hb); apply H.
qed.

lemma wpolykvec_infnorm_liftE (b : int) (pw : wpolykvec) :
    0 < b <= q %/ 2 =>
    wpolykvec_infnorm_lt b pw => PolyKVec.infnorm_lt (lifts_wpolykvec pw) b.
proof.
move => Hb.
rewrite /wpolykvec_infnorm_lt /wpolykvec_srng /lifts_wpolykvec allP /= => H.
rewrite /infnorm_lt allP => i; rewrite mem_iota /= => Hi.
rewrite allP => k; rewrite mem_iota /= => Hk.
rewrite mapiE 1:/# /= mapiE 1:/# /=.
have := H i _; 1: smt().
rewrite /wpoly_srng allP => Hi'.
have /= := Hi' k _; 1: smt().
by  have /# := incoeffK_centered (to_sint pw.[i].[k]) _; 1: smt().
qed.

lemma wpolykvec_infnorm_unliftE (b bl bh : int) (pw : wpolykvec) :
    0 < b <= q %/ 2 =>
    bl <= q %/ 2 => bh <= q %/ 2 =>
    wpolykvec_srng pw bl bh =>
    PolyKVec.infnorm_lt (lifts_wpolykvec pw) b => wpolykvec_infnorm_lt b pw.
proof.
move => Hb Hbl Hbh Hrng Hinf.
rewrite /wpolykvec_infnorm_lt /wpolykvec_srng allP => i Hi.
rewrite /wpoly_srng allP => k /= Hk.
move: Hinf; rewrite /PolyKVec.infnorm_lt /lifts_wpolykvec allP /= => Hinf.
have /= Hi' := Hinf i _; 1: smt(mem_iota).
move: Hi'; rewrite allP /= => Hi'.
have /= Hk' := Hi' k _; 1: smt(mem_iota).
rewrite mapiE 1:/# /= in Hk'.
move: Hrng; rewrite /wpolykvec_srng allP => Hrng.
have /= Hrng_i := Hrng i _; 1: smt().
move: Hrng_i; rewrite /wpoly_srng allP => /= Hrng_i.
have /= Hrng_k := Hrng_i k _; 1: smt().
have := Hk'; rewrite /lifts_wpoly mapiE 1:/# /=.
by have /# := incoeffK_centered (to_sint pw.[i].[k]) _; 1: smt().
qed.

type wpolymat = wpoly KLMatrix.t.

op liftu_wpolymat(wv : wpolymat) : polymat =
  map liftu_wpoly wv.

op lifts_wpolymat (wv : wpolymat) : polymat =
  map lifts_wpoly wv.

op unlift_polymat (v : polymat) : wpolymat = map unlift_poly v.

op polymat_urng(p : polymat, b : int) = all (poly_urng b) p.
op polymat_srng(p : polymat, bl bh : int) = all (poly_srng bl bh) p.

op wpolymat_urng(pw : wpolymat, b : int) = all (wpoly_urng b) pw.
op wpolymat_srng(pw : wpolymat, bl bh : int) = all (wpoly_srng bl bh) pw.

end W32VecT.
