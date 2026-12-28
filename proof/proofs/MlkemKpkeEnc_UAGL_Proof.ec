(*
UAGL ─ MlkemKpkeEnc_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_indcpa_enc against K-PKE.Encrypt of FIPS 203, and the statements of the
   three K-PKE functions against KPKE of Spec/KPKE.ec.

   encrypt_kf           UMlkemKem.mlkem_indcpa_enc ~ KF.encrypt
   indcpa_keypair_spec  mlkem_indcpa_keypair ~ KPKE.keygen
   indcpa_enc_spec      mlkem_indcpa_enc     ~ KPKE.encrypt
   indcpa_dec_spec      mlkem_indcpa_dec     ~ KPKE.decrypt                      *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32 Array33 Array256 Array384.
from CryptoSpecs require import Keccak1600_Spec.
require import NttTree.
from Spec require import GFq Rq NttRing Compress Serialization Symmetric Sampling SamplingCBD.
(*---*) import Zq Serialization.
require import UAGL_Sem Mlkem_UAGL MlkemGen_UAGL Sponge_UAGL MlkemKem_UAGL.
require import MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof.
require import MlkemMul_UAGL_Proof MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof MlkemCompress_UAGL_Proof.
require import MlkemVecSpec_UAGL_Proof MlkemCbd_UAGL_Proof Sponge_UAGL_Proof MlkemSample_UAGL_Proof.
require import MlkemKpke_UAGL_Proof.

abstract theory KpkeEncLink.

clone include KpkeLink.
import VL VL.VM VL.VM.PolyVec VL.VM.PolyMat.

(* ------------------------------------------------------------------------- *)
(* mlkem_indcpa_enc: frame [S - 36000, S), callees below it                   *)

op [opaque] egeo (ct msg pk r S : int) =
     36736 <= S < W64.modulus /\ ct + (32 * du * kvec + 32 * dv) <= W64.modulus /\ msg + 32 <= W64.modulus
  /\ pk + (384 * kvec + 32) <= W64.modulus /\ r + 32 <= W64.modulus
  /\ disjN (S - 36736) 36736 ct (32 * du * kvec + 32 * dv) /\ disjN (S - 36736) 36736 msg 32
  /\ disjN (S - 36736) 36736 pk (384 * kvec + 32) /\ disjN (S - 36736) 36736 r 32.

lemma egeoP ct msg pk r S : egeo ct msg pk r S =>
     36736 <= S < 18446744073709551616 /\ ct + (32 * du * kvec + 32 * dv) <= 18446744073709551616
  /\ msg + 32 <= 18446744073709551616 /\ pk + (384 * kvec + 32) <= 18446744073709551616
  /\ r + 32 <= 18446744073709551616
  /\ (S <= ct \/ ct + (32 * du * kvec + 32 * dv) <= S - 36736) /\ (S <= msg \/ msg + 32 <= S - 36736)
  /\ (S <= pk \/ pk + (384 * kvec + 32) <= S - 36736) /\ (S <= r \/ r + 32 <= S - 36736).
proof. by rewrite /egeo /disjN /= /#. qed.

equiv encrypt_kf (_ct _msg _pk _r _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_indcpa_enc ~ KF.encrypt :
    v_ct{1} = _ct /\ v_msg{1} = _msg /\ v_pk{1} = _pk /\ v_coins{1} = _r /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
    arg{2} = ((bytesv _m (to_uint _pk), bytes32 _m (to_uint _pk + 384 * kvec)),
              bytes32 _m (to_uint _msg), bytes32 _m (to_uint _r)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) (to_uint _sp)
    ==>
    res{2} = (bytesu Glob.mem{1} (to_uint _ct), bytesd Glob.mem{1} (to_uint _ct + 32 * du * kvec)) /\
    fr2 _m Glob.mem{1} (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _sp - 36736) 36736 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc.
pose S := to_uint _sp; pose F := u_sub _sp (W64.of_int 36000).
pose tv := bytesv _m (to_uint _pk); pose rho := bytes32 _m (to_uint _pk + 384 * kvec).
pose mm := bytes32 _m (to_uint _msg); pose rr := bytes32 _m (to_uint _r).
pose th := ofipolyvec (decode12_vec tv); pose mp := decompress_poly 1 (decode1 mm).
seq 29 0 : (
    v_ct{1} = _ct /\ v_msg{1} = _msg /\ v_pk{1} = _pk /\ v_coins{1} = _r /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
    v_two{1} = W64.of_int 2 /\
    UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    pk{2} = (tv, rho) /\ m{2} = mm /\ r{2} = rr /\
    vfact Glob.mem{1} (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem{1} (S - 36000 + 136) mp 1665 /\
    to_uint v_prho{1} = to_uint _pk + 384 * kvec /\ o_prho{1} = 384 * kvec /\
    frameN _m Glob.mem{1} (S - 36736) 36736).
+ conseq (: _ ==> true) (:
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\
    Glob.mem = _m /\ UGhost.safe /\ UStack.v_sp = _sp /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S
    ==>
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    to_uint v_prho = to_uint _pk + 384 * kvec /\ o_prho = 384 * kvec /\
    frameN _m Glob.mem (S - 36736) 36736) _.
  + by move=> &1 &2 [#].
  + by move=> &1 &2 [#].
  + seq 19 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    frameN _m Glob.mem (S - 36736) 36736).
    + auto => &hr [#] -> -> -> -> -> -> -> -> -> hs -> hg; have hG := egeoP _ _ _ _ _ hg.
      rewrite /= hs hg -/F (frame_o _sp 36000 136) 1,2:/# (frame_o _sp 36000 1160) 1,2:/# (frame_o _sp 36000
        2184) 1,2:/#.
      rewrite (frame_o _sp 36000 3208) 1,2:/# (frame_o _sp 36000 7304) 1,2:/# (frame_o _sp 36000 11400)
        1,2:/#.
      rewrite (frame_o _sp 36000 15496) 1,2:/# (frame_o _sp 36000 19592) 1,2:/# /=.
      by do 8! (apply fr_zero; [smt() | smt() | smt() | ]); apply fr_refl.
  seq 6 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    to_uint v_prho = to_uint _pk + 384 * kvec /\ o_prho = 384 * kvec /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (frombytes_w (S - 36000 + 3208) (to_uint _pk) m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg  hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have esb: bytesv m2 (to_uint _pk) =
      bytesv _m (to_uint _pk) by apply (bv_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    have e3: to_uint (W64.of_int (384 * kvec)) = 384 * kvec by rewrite to_uint_small //= /#.
    have ep := lea8_at _pk (384 * kvec) _ _; 1,2: smt().
    rewrite /= mul_cc e3 ep (loc32 _sp 36000 3208) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite /th /tv -esb h /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    to_uint v_prho = to_uint _pk + 384 * kvec /\ o_prho = 384 * kvec /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (frommsg_w (S - 36000 + 136) (to_uint _msg) m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 hr1 hr2 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have esb: bytes32 m2 (to_uint _msg) =
      bytes32 _m (to_uint _msg) by apply (b32_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    rewrite /= (loc32 _sp 36000 136) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN hr1 hr2 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite /mp /mm -esb h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
    auto => &hr [#] -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 hr1 hr2 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    by rewrite /= hs hg hr1 hr2 h1 h2 hfr ?kv_int /=; smt(kk16).
  wp; call{1} poly_frommsg_ll; wp; call{1} polyvec_frombytes_ll; auto.
seq 1 1 : (
    v_ct{1} = _ct /\ v_msg{1} = _msg /\ v_pk{1} = _pk /\ v_coins{1} = _r /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
    v_two{1} = W64.of_int 2 /\
    UGhost.safe{1} /\ UStack.v_sp{1} = F /\ v_fp{1} = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    pk{2} = (tv, rho) /\ m{2} = mm /\ r{2} = rr /\
    vfact Glob.mem{1} (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem{1} (S - 36000 + 136) mp 1665 /\
    matf Glob.mem{1} (S - 36000 + 19592) a{2} /\
    frameN _m Glob.mem{1} (S - 36736) 36736).
+ exists* Glob.mem{1}, v_prho{1}; elim* => m1 r1.
  call (gen_matrix_spec (u_lea32 (u_frame F 19592) W64.zero) r1 W64.one F kvec m1).
  skip => &1 &2 [#] <- -> -> -> -> -> -> -> -> -> -> hs -> -> hg -> -> -> h1 h2 hr _ hf;
    have hG := egeoP _ _ _ _ _ hg.
  have eF: to_uint F = S - 36000 by rewrite /F subc /#.
  have hk := kk16; have hk1 := kvec_rng; rewrite (loc32 _sp 36000 19592) 1,2:/# hr eF /=.
  have er: bytes32 m1 (to_uint _pk + 384 * kvec) = rho by apply (b32_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hf));
    smt().
  have e1: W64.one <> W64.zero by rewrite W64.to_uint_eq.
  rewrite hs hg er /disjN e1 /=; split; first by smt().
  move=> _ M mem safe sp' [#] h hf2 -> -> /=.
  rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf2 _ _ h1) 1,2:/# (pfact_out _ _ _ _ _ _ _ _ _ hf2 _ _ h2) 1,2:/# /=.
  split; last by move=> x hx; rewrite hf2 1,2:/# hf.
  rewrite /matf => i j hi hj; rewrite /pfact; have [h3 h4] := h i j hi hj.
  by rewrite h3; split => // x hx; have := h4 x hx; smt().
exists* a{2}, Glob.mem{1}; elim* => A m1.
conseq (: _ ==> true) (:
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    matf Glob.mem (S - 36000 + 19592) A /\
    frameN _m Glob.mem (S - 36736) 36736
    ==>
    (bytesu Glob.mem (to_uint _ct), bytesd Glob.mem (to_uint _ct + 32 * du * kvec)) =
      en_out (amat A) (tv, rho) mm rr /\
    fr2 _m Glob.mem (to_uint _ct) (32 * du * kvec + 32 * dv) (S - 36736) 36736 /\
    UStack.v_sp = _sp /\
    UGhost.safe) _.
+ by move=> &1 &2 [#] -> -> *.
+ by move=> &1 &2 [#] -> <- _ _ _ _ _ _ _ _ _ _ _ _ _ -> -> -> _ _ _ _ mem safe sp' /= -[] e [] h1 [] -> h3;
    rewrite e.
  pose sv := noisev eta1 rr 0; pose ev := noisev eta2 rr kvec.
  seq 3 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 7304) sv 3 /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    matf Glob.mem (S - 36000 + 19592) A /\
    v_nonce = W64.of_int kvec /\
    frameN _m Glob.mem (S - 36736) 36736).
  + exists* Glob.mem; elim* => m2.
    while (
      v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
      v_nonce = W64.of_int (0 + to_uint v_i) /\ to_uint v_i <= kvec /\ bytes32 m2 (to_uint _r) = rr /\
      nois m2 Glob.mem (S - 36000 + 7304) (S - 36000) eta1 rr 0 (to_uint v_i)).
    + wp; exists* Glob.mem, v_i; elim* => m3 i.
      call (noise_w (S - 36000 + 7304 + 1024 * to_uint i) (to_uint _r) (0 + to_uint i) eta1 F m3).
      auto => &hr [#] -> -> -> -> -> -> -> -> -> -> -> hs -> -> hg -> hi hsg hv hlp.
      have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
        have eF: to_uint F = S - 36000 by rewrite /F subc /#.
      have [he1 he2] := eta_ok.
      have h0 := W64.to_uint_cmp v_i{hr}; have hlt: to_uint v_i{hr} < kvec by move: hlp; rewrite lt_k.
      rewrite /= mul_ci (loc32x _sp 36000 7304 (256 * to_uint v_i{hr})) 1..4:/# eF hs hg hsg /=.
      have ->: to_uint (W64.of_int (256 * to_uint v_i{hr})) = 256 * to_uint v_i{hr} by
        rewrite to_uint_small //= /#.
      split; first by rewrite /disjN; smt().
      move=> _ mem safe sp' [#] h hf -> -> /=; rewrite inc_c 1:/# ?add_cc ?addzA /=; split; first by smt().
      rewrite (nois_seed _ _ _ _ _ _ _ _ _ hv) in h; 1,2: by rewrite /disjN /#.
      rewrite hsg in h; apply (nois_step m2 Glob.mem{hr}) => //; 1,2: smt().
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 hm hfr /=.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have hsd: bytes32 m2 (to_uint _r) = rr by apply (b32_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    rewrite hs hg hsd nois0 /=.
    move=> mem safe sp' i n' hc' [#] -> -> hn' hi hv /=.
    have e: to_uint i = kvec by move: hc'; rewrite lt_k // /#.
    have {hn'} hn': n' = W64.of_int kvec by rewrite hn' -e -of_intK.
    move: hv; rewrite e => hv; have [h0 hf] := nois_end _ _ _ _ _ _ _ hv; rewrite h0 /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
    by rewrite hn' /=; apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 11400) ev 3 /\
    vfact Glob.mem (S - 36000 + 7304) sv 3 /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    matf Glob.mem (S - 36000 + 19592) A /\
    v_nonce = W64.of_int (2 * kvec) /\
    frameN _m Glob.mem (S - 36736) 36736).
  + exists* Glob.mem; elim* => m2.
    while (
      v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
      v_nonce = W64.of_int (kvec + to_uint v_i) /\ to_uint v_i <= kvec /\ bytes32 m2 (to_uint _r) = rr /\
      nois m2 Glob.mem (S - 36000 + 11400) (S - 36000) eta2 rr kvec (to_uint v_i)).
    + wp; exists* Glob.mem, v_i; elim* => m3 i.
      call (noise_w (S - 36000 + 11400 + 1024 * to_uint i) (to_uint _r) (kvec + to_uint i) eta2 F m3).
      auto => &hr [#] -> -> -> -> -> -> -> -> -> -> -> hs -> -> hg -> hi hsg hv hlp.
      have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
        have eF: to_uint F = S - 36000 by rewrite /F subc /#.
      have [he1 he2] := eta_ok.
      have h0 := W64.to_uint_cmp v_i{hr}; have hlt: to_uint v_i{hr} < kvec by move: hlp; rewrite lt_k.
      rewrite /= mul_ci (loc32x _sp 36000 11400 (256 * to_uint v_i{hr})) 1..4:/# eF hs hg hsg /=.
      have ->: to_uint (W64.of_int (256 * to_uint v_i{hr})) = 256 * to_uint v_i{hr} by
        rewrite to_uint_small //= /#.
      split; first by rewrite /disjN; smt().
      move=> _ mem safe sp' [#] h hf -> -> /=; rewrite inc_c 1:/# ?add_cc ?addzA /=; split; first by smt().
      rewrite (nois_seed _ _ _ _ _ _ _ _ _ hv) in h; 1,2: by rewrite /disjN /#.
      rewrite hsg in h; apply (nois_step m2 Glob.mem{hr}) => //; 1,2: smt().
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 hm -> hfr /=.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have hsd: bytes32 m2 (to_uint _r) = rr by apply (b32_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    rewrite hs hg hsd nois0 /=.
    move=> mem safe sp' i n' hc' [#] -> -> hn' hi hv /=.
    have e: to_uint i = kvec by move: hc'; rewrite lt_k // /#.
    have {hn'} hn': n' = W64.of_int (2 * kvec) by rewrite hn' e; congr; ring.
    move: hv; rewrite e => hv; have [h0 hf] := nois_end _ _ _ _ _ _ _ hv; rewrite h0 /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
    by rewrite hn' /=; apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  pose e2 := cbd_poly eta2 (PRF eta2 rr (W8.of_int (2 * kvec))).
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 11400) ev 3 /\
    vfact Glob.mem (S - 36000 + 7304) sv 3 /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    matf Glob.mem (S - 36000 + 19592) A /\
    pfact Glob.mem (S - 36000 + 1160) e2 3 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (noise_w (S - 36000 + 1160) (to_uint _r) (2 * kvec) eta2 F m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 h4 hm -> hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    have hsd: bytes32 m2 (to_uint _r) = rr by apply (b32_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hfr)); smt().
    rewrite /= (loc32 _sp 36000 1160) 1,2:/# hs hg hsd eF /disjN /=; split; first by smt().
    move=> _ mem safe sp' [#] h hf -> -> /=; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 11400) ev 3 /\
    vfact Glob.mem (S - 36000 + 7304) (nttv sv) 1664 /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    matf Glob.mem (S - 36000 + 19592) A /\
    pfact Glob.mem (S - 36000 + 1160) e2 3 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (ntt_w (S - 36000 + 7304) 3 sv m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 h4 hm h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 7304) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h2 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h5) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  pose W := ntt_mmul (amat A) (nttv sv); pose T := mapv sc169 W; pose w := ntt_dotp th (nttv sv).
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 11400) ev 3 /\
    vfact Glob.mem (S - 36000 + 7304) (nttv sv) 1664 /\
    vfact Glob.mem (S - 36000 + 3208) th 4095 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    pfact Glob.mem (S - 36000 + 1160) e2 3 /\
    vfact Glob.mem (S - 36000 + 15496) T 1664 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + exists* Glob.mem; elim* => m2.
    while (
      v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
      to_uint v_i <= kvec /\ vfact Glob.mem (S - 36000 + 7304) (nttv sv) 1664 /\
      matf Glob.mem (S - 36000 + 19592) A /\
      rowv m2 Glob.mem (S - 36000 + 15496) T 1664 (to_uint v_i)).
    + wp; exists* Glob.mem, v_i; elim* => m3 i.
      call (acc_w (S - 36000 + 15496 + 1024 * to_uint i) (S - 36000 + 19592 + 1024 * (to_uint i * kvec))
                  (S - 36000 + 7304) 3328 1664 (mrow A (to_uint i)) (nttv sv) m3).
      auto => &hr [#] -> -> -> -> -> -> -> -> -> -> -> hs -> -> hg hi h1 hm hv hlp.
      have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
        have eF: to_uint F = S - 36000 by rewrite /F subc /#.

      have h0 := W64.to_uint_cmp v_i{hr}; have hlt: to_uint v_i{hr} < kvec by move: hlp; rewrite lt_k.
      have h16 := ik16 (to_uint v_i{hr}) _; first by smt().
      have ek: kvec * (256 * to_uint v_i{hr}) = 256 * (to_uint v_i{hr} * kvec) by ring.
      rewrite /= !mul_ci (loc32x _sp 36000 15496 (256 * to_uint v_i{hr})) 1..4:/#.
      have ->: to_uint (W64.of_int (256 * to_uint v_i{hr})) = 256 * to_uint v_i{hr} by
        rewrite to_uint_small //= /#.
      rewrite ek (loc32x _sp 36000 19592 (256 * (to_uint v_i{hr} * kvec))) 1..4:/# (loc32 _sp 36000 7304)
        1,2:/#.
      have ->: to_uint (W64.of_int (256 * (to_uint v_i{hr} * kvec))) =
        256 * (to_uint v_i{hr} * kvec) by rewrite to_uint_small //= /#.
      have hrow := matf_row _ _ _ (to_uint v_i{hr}) _ hm; 1: smt().
      rewrite kv_int hs hg h1 hrow /disjN /=; split; first by smt().
      move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite inc_c 1:/#.
      rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
      rewrite (matf_out _ _ _ _ _ _ _ _ hf _ _ hm) 1,2:/# /=.
      split; first by smt().
      by apply (rowv_step m2 Glob.mem{hr}) => //; [smt() | rewrite /T /mapv KVec.mapiE 1:/# /= /W mmulE 1:/#].
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 h4 hm h5 hfr /=.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    rewrite hs hg h2 hm rowv0 /=.
    move=> mem safe i hc' [#] -> hi h2' _ hv /=.
    have e: to_uint i = kvec by move: hc'; rewrite lt_k // /#.
    move: hv; rewrite e => hv; have [h0 hf0] := rowv_end _ _ _ _ _ hv; have hf := fr2N _ _ _ _ hf0;
      rewrite h0 h2' /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h5) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 4 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 11400) ev 3 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    pfact Glob.mem (S - 36000 + 1160) e2 3 /\
    vfact Glob.mem (S - 36000 + 15496) T 1664 /\
    pfact Glob.mem (S - 36000 + 2184) (sc169 w) 1664 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2;
      call (acc_w (S - 36000 + 2184) (S - 36000 + 3208) (S - 36000 + 7304) 4095 1664 th (nttv sv) m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 h4 h5 h6 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 2184) 1,2:/# (loc32 _sp 36000 3208) 1,2:/# (loc32 _sp 36000 7304) 1,2:/# hs
      hg ?kv_int ?du_int ?dv_int /disjN h2 h3 /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h5) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h6) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 11400) ev 3 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    pfact Glob.mem (S - 36000 + 1160) e2 3 /\
    vfact Glob.mem (S - 36000 + 15496) (invnttv W) 3328 /\
    pfact Glob.mem (S - 36000 + 2184) (sc169 w) 1664 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (invntt_w (S - 36000 + 15496) W m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 15496) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h4 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h5) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 11400) ev 3 /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    pfact Glob.mem (S - 36000 + 1160) e2 3 /\
    vfact Glob.mem (S - 36000 + 15496) (invnttv W) 3328 /\
    pfact Glob.mem (S - 36000 + 2184) (invntt w) 3328 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (pinvntt_w (S - 36000 + 2184) w m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 2184) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h5 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h1) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  pose uu := invnttv W + ev; pose vv := invntt w &+ e2 &+ mp.
  seq 4 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    pfact Glob.mem (S - 36000 + 1160) e2 3 /\
    vfact Glob.mem (S - 36000 + 15496) uu 3331 /\
    pfact Glob.mem (S - 36000 + 2184) (invntt w) 3328 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2;
      call (add_w (S - 36000 + 15496) (S - 36000 + 11400) 3328 3 (invnttv W) ev m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h1 h2 h3 h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 15496) 1,2:/# (loc32 _sp 36000 11400) 1,2:/# hs hg ?kv_int ?du_int ?dv_int
      /disjN h1 h4 /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h3) 1,2:/# /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h5) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 4 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    pfact Glob.mem (S - 36000 + 136) mp 1665 /\
    vfact Glob.mem (S - 36000 + 15496) uu 3331 /\
    pfact Glob.mem (S - 36000 + 2184) (invntt w &+ e2) 3331 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2;
      call (padd_w (S - 36000 + 2184) (S - 36000 + 1160) 3328 3 (invntt w) e2 m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h2 h3 h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 2184) 1,2:/# (loc32 _sp 36000 1160) 1,2:/# hs hg ?kv_int ?du_int ?dv_int
      /disjN h3 h5 /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h2) 1,2:/# /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 4 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 15496) uu 3331 /\
    pfact Glob.mem (S - 36000 + 2184) vv 4996 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2;
      call (padd_w (S - 36000 + 2184) (S - 36000 + 136) 3331 1665 (invntt w &+ e2) mp m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h2 h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 2184) 1,2:/# (loc32 _sp 36000 136) 1,2:/# hs hg ?kv_int ?du_int ?dv_int
      /disjN h2 h5 /=; split; first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 15496) uu 1664 /\
    pfact Glob.mem (S - 36000 + 2184) vv 4996 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (reduce_w (S - 36000 + 15496) 3331 uu m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 15496) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h4 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h5) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 2 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    vfact Glob.mem (S - 36000 + 15496) uu 1664 /\
    pfact Glob.mem (S - 36000 + 2184) vv 1664 /\
    frameN _m Glob.mem (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (preduce_w (S - 36000 + 2184) 4996 vv m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 2184) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h5 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (vfact_out _ _ _ _ _ _ _ _ _ hf _ _ h4) 1,2:/# /=.
    by apply (frN_2 _ _ _ _ _ _ _ _ _ hfr hf) => /#.
  seq 3 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    bytesu Glob.mem (to_uint _ct) = encode_vec (compress_polyvec du uu) /\
    pfact Glob.mem (S - 36000 + 2184) vv 1664 /\
    fr2 _m Glob.mem (to_uint _ct) (32 * du * kvec + 32 * dv) (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2; call (compress_w (to_uint _ct) (S - 36000 + 15496) 1664 uu m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    rewrite /= (loc32 _sp 36000 15496) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h4 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (pfact_out _ _ _ _ _ _ _ _ _ hf _ _ h5) 1,2:/# /=.
    by move=> x hx1 hx2; rewrite hf0 1:/# hfr.
  seq 6 : (
    v_ct = _ct /\ v_msg = _msg /\ v_pk = _pk /\ v_coins = _r /\ v_k = W64.of_int kvec /\
    v_eta1 = W64.of_int eta1 /\ v_du = W64.of_int du /\ v_dv = W64.of_int dv /\ v_two = W64.of_int 2 /\
    UGhost.safe /\ UStack.v_sp = F /\ v_fp = F /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) S /\
    bytesu Glob.mem (to_uint _ct) = encode_vec (compress_polyvec du uu) /\
    bytesd Glob.mem (to_uint _ct + 32 * du * kvec) = encode_poly (compress_poly dv vv) /\
    fr2 _m Glob.mem (to_uint _ct) (32 * du * kvec + 32 * dv) (S - 36736) 36736).
  + wp; exists* Glob.mem; elim* => m2;
      call (pcompress_w (to_uint _ct + 32 * du * kvec) (S - 36000 + 2184) 1664 vv m2).
    auto => &hr [#] <- -> -> -> -> -> -> -> -> -> hs -> -> hg h4 h5 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    have [he1 he2] := eta_ok.
    have e3: to_uint (W64.of_int (32 * du * kvec)) = 32 * du * kvec by rewrite to_uint_small //= /#.
    have ep := lea8_at _ct (32 * du * kvec) _ _; 1,2: smt().
    rewrite /= mul_ccc e3 ep (loc32 _sp 36000 2184) 1,2:/# hs hg ?kv_int ?du_int ?dv_int /disjN h5 /=; split;
      first by smt().
    move=> _ mem safe [#] h hf0 -> /=; have hf := fr2N _ _ _ _ hf0; rewrite h /=.
    rewrite (bu_out _ _ _ _ _ _ _ hf) 1,2:/# h4 /=.
    by move=> x hx1 hx2; rewrite hf0 1:/# hfr.
  auto => &hr [#] _ _ _ _ _ _ _ _ _ hs _ -> hg h1 h2 hfr.
    have hG := egeoP _ _ _ _ _ hg; have hk := kvec_rng; have hc := cl_rng;
      have eF: to_uint F = S - 36000 by rewrite /F subc /#.
    rewrite hs /= (loc32 _sp 36000 7304) 1,2:/# (loc32 _sp 36000 11400) 1,2:/# (loc32 _sp 36000 136) 1,2:/#
      (loc32 _sp 36000 1160) 1,2:/# frame_back /=.
  pose M1 := u_memset Glob.mem{hr} _ _ _; pose M2 := u_memset M1 _ _ _; pose M3 := u_memset M2 _ _ _;
    pose M4 := u_memset M3 _ _ _.
  have hf: frameN Glob.mem{hr} M4 (S - 36736) 36736.
  + move=> x hx; rewrite /M4 memset_get // ifF 1:/# /M3 memset_get // ifF 1:/#.
    by rewrite /M2 memset_get // ifF 1:/# /M1 memset_get // ifF 1:/#.
  rewrite (bu_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# (bd_out _ _ _ _ _ _ _ (fr2N _ _ _ _ hf)) 1,2:/# h1
    h2; split.
  + by rewrite /en_out /en_u /en_v /en_r.
  by move=> x hx1 hx2; rewrite hf // hfr.
wp; call{1} poly_compress_ll; wp; call{1} polyvec_compress_ll; wp; call{1} poly_reduce_ll; wp;
  call{1} polyvec_reduce_ll.
wp; call{1} poly_add_ll; wp; call{1} poly_add_ll; wp; call{1} polyvec_add_ll; wp; call{1} uagl_poly_invntt_ll.
wp; call{1} polyvec_invntt_ll; wp; call{1} polyvec_basemul_acc_ll; wp.
while{1} (true) (to_sint v_k{1} - to_sint v_i{1}).
+ move=> _ z; wp; call polyvec_basemul_acc_ll; auto => /> &hr h; by rewrite (sadd1 _ _ h) /#.
wp; call{1} polyvec_ntt_ll; wp; call{1} (getnoise_ll 2); wp.
while{1} (v_two{1} = W64.of_int 2) (to_sint v_k{1} - to_sint v_i{1}).
+ move=> _ z; wp; call (getnoise_ll 2); auto => /> &hr h; by rewrite (sadd1 _ _ h) /#.
wp; while{1} (v_eta1{1} = W64.of_int eta1) (to_sint v_k{1} - to_sint v_i{1}).
+ move=> _ z; wp; call (getnoise_ll eta1); auto => /> &hr h; split; first by smt(eta_ok).
  by move=> _; rewrite (sadd1 _ _ h) /#.
by auto => /> *; rewrite /u_lt /#.
qed.

(* ------------------------------------------------------------------------- *)
(* K-PKE of Spec/KPKE.ec                                                      *)

(* ek = t^ || rho at p, c = c1 || c2 at p                                    *)
op pkof (m : global_mem_t) (p : int) : pkey = (bytesv m p, bytes32 m (p + 384 * kvec)).
op ctof (m : global_mem_t) (p : int) : ciphertext = (bytesu m p, bytesd m (p + 32 * du * kvec)).

equiv indcpa_keypair_spec (_pk _sk _d _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_indcpa_keypair ~ KPKE.keygen :
    v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_d{1} = _d /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\
    arg{2} = bytes32 _m (to_uint _d) /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    kgeo (to_uint _pk) (to_uint _sk) (to_uint _sp) /\ to_uint _d + 32 <= W64.modulus /\
    disjN (to_uint _sp - 29648) 29648 (to_uint _d) 32
    ==>
    res{2} = (pkof Glob.mem{1} (to_uint _pk), bytesv Glob.mem{1} (to_uint _sk)) /\
    frw3 _m Glob.mem{1} (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (384 * kvec) (to_uint _sp - 29648)
      29648 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
transitivity KF.keygen
  (v_pk{1} = _pk /\ v_sk{1} = _sk /\ v_d{1} = _d /\ v_k{1} = W64.of_int kvec /\ v_eta1{1} = W64.of_int eta1 /\
   arg{2} = bytes32 _m (to_uint _d) /\ Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
   kgeo (to_uint _pk) (to_uint _sk) (to_uint _sp) /\ to_uint _d + 32 <= W64.modulus /\
   disjN (to_uint _sp - 29648) 29648 (to_uint _d) 32
   ==>
   res{2} = (pkof Glob.mem{1} (to_uint _pk), bytesv Glob.mem{1} (to_uint _sk)) /\
   frw3 _m Glob.mem{1} (to_uint _pk) (384 * kvec + 32) (to_uint _sk) (384 * kvec) (to_uint _sp - 29648) 29648
     /\
   UStack.v_sp{1} = _sp /\ UGhost.safe{1})
  (arg{1} = arg{2} ==> ={res}).
+ by move=> &1 &2 h; exists arg{2}; split => //; exact h.
+ by move=> &1 &m &2 h <-; exact h.
+ by conseq (keypair_kf _pk _sk _d _sp _m).
by apply kf_keygen.
qed.

equiv indcpa_enc_spec (_ct _msg _pk _r _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_indcpa_enc ~ KPKE.encrypt :
    v_ct{1} = _ct /\ v_msg{1} = _msg /\ v_pk{1} = _pk /\ v_coins{1} = _r /\ v_k{1} = W64.of_int kvec /\
    v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
    arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _msg), bytes32 _m (to_uint _r)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) (to_uint _sp)
    ==>
    res{2} = ctof Glob.mem{1} (to_uint _ct) /\
    fr2 _m Glob.mem{1} (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _sp - 36736) 36736 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
transitivity KF.encrypt
  (v_ct{1} = _ct /\ v_msg{1} = _msg /\ v_pk{1} = _pk /\ v_coins{1} = _r /\ v_k{1} = W64.of_int kvec /\
   v_eta1{1} = W64.of_int eta1 /\ v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
   arg{2} = (pkof _m (to_uint _pk), bytes32 _m (to_uint _msg), bytes32 _m (to_uint _r)) /\
   Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
   egeo (to_uint _ct) (to_uint _msg) (to_uint _pk) (to_uint _r) (to_uint _sp)
   ==>
   res{2} = ctof Glob.mem{1} (to_uint _ct) /\
   fr2 _m Glob.mem{1} (to_uint _ct) (32 * du * kvec + 32 * dv) (to_uint _sp - 36736) 36736 /\
   UStack.v_sp{1} = _sp /\ UGhost.safe{1})
  (arg{1} = arg{2} ==> ={res}).
+ by move=> &1 &2 h; exists arg{2}; split => //; exact h.
+ by move=> &1 &m &2 h <-; exact h.
+ by conseq (encrypt_kf _ct _msg _pk _r _sp _m).
by apply kf_encrypt.
qed.

equiv indcpa_dec_spec (_msg _ct _sk _sp : W64.t) (_m : global_mem_t) :
  UMlkemKem.f_mlkem_indcpa_dec ~ KPKE.decrypt :
    v_msg{1} = _msg /\ v_ct{1} = _ct /\ v_sk{1} = _sk /\ v_k{1} = W64.of_int kvec /\
    v_du{1} = W64.of_int du /\ v_dv{1} = W64.of_int dv /\
    arg{2} = (bytesv _m (to_uint _sk), ctof _m (to_uint _ct)) /\
    Glob.mem{1} = _m /\ UGhost.safe{1} /\ UStack.v_sp{1} = _sp /\
    dgeo (to_uint _msg) (to_uint _ct) (to_uint _sk) (to_uint _sp)
    ==>
    res{2} = bytes32 Glob.mem{1} (to_uint _msg) /\
    fr2 _m Glob.mem{1} (to_uint _msg) 32 (to_uint _sp - 11344) 11344 /\
    UStack.v_sp{1} = _sp /\ UGhost.safe{1}.
proof.
proc*; call{1} (indcpa_dec_ph _msg _ct _sk _sp _m).
call{2} (kf_decrypt (bytesv _m (to_uint _sk)) (ctof _m (to_uint _ct))).
by auto => /> &1 *; rewrite /ctof /#.
qed.

end KpkeEncLink.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemKpkeEnc_UAGL_Proof.ec ◇
║  kapsam ─ 44664 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b175e70aa68520b4fc727141b23ea5c85da1eb8afb739d3a69879b17e411ddf171a64f9e2d16bed17cc7324930ae8257bf3b29248bd2450681417a6f192e1f0a
║
║  8b982b9722b97da5ca713aa9ff3846a78fa45574af4de7308d987726904c501f94484af4a93939af361d088858f09069d36f5a75e2c9a7fcd204cfdb482182c6
║  190efd7460e9c522281007cdcf5dd3d030b89599b1723e46ddf778be6d5a29ea16bf847081cbe03cde16ec074ed55ca07acf4947b012da119c47bad31dbf10f9
║  2e0a844490cac72d03b8b92671ef5b58cd7abf2882a85e147cfe606028a1ab11268f449f9ce661537ca70012fbba4593bb32687a725df70d4812df13b1e5187b
║  e4dfb94c387c07e6ed2b3c86b04bd72ade2161c594fe8c6435df02ee8243d29e6f9dada348f8b9b3a807a79329dcb49fff0234f6ea656453ef579856065f8693
║  39a139202b72af025031f37b7d67dd86f195d6830520d2dd28f3f090ad7f01dd402be071f7c533f4964ab0e7aa1a9f8754ec5cd83f87dfa2756ba5c1611bd003
║  9227cf3f75acb275947ee5550fb2864a78d52f54cbc9892aeeec409cdcac21b82de69006a6af4a20d28e3f3d1808bf863b6ae054280564528ad1ca688ec71d59
║  bba069d419cc2d32c5f493acf646b231654370145f3b67299024fc313dff73162b592e92dfb82254281481448b5cca933c6e520a711dd1accfe56a0ecbd0c4b2
║  89cfcc9dce0d8b71e86e6d07352fa4b2d7761976aa4585bbd74b00a31b3e7f1e3e2a36a27cb35706ecf52e5e174c1b94eca373d60cb097d366c111856845cd80
║  634c00d2cfe7362c2e53323398217ecd5a1b46898d70d4a469ba72d64a95749aa3714f19d63c45e3332933a7d8bca988fcd1ca2da18deb2a87d2d23a9229d053
║  2c8897e3e36c1a13c5257c0789d0f3431f19be54a3710f2652aa68136e5ad3093a023c8490fad4174614bf68404a569ff4d43444c28f35516f75c66a0b73291f
║  419f1fe2ac60b3e01cf2f2d6aca208c7fc9a01c560a2c7edff61f0488ce3213027976488801e6f531c8183269be4b7aa3efedb4b255d8ab15c44cf93c85d0f15
║  8df71eaeb209b6505e3b6efcb9de16b16a4052288cfa3f8d2f6519e98ddf5830cb3be0644415b712379512abe61daf60f9c3998d69dfe42d4a5ca6c9748a6072
║  fdc28256193257070cdcf9454b84ba8693a288c773117d314056d9b694d38ee4c93a1da4ec3f08faa64ca02dbc101e38a5486f6c2bb2ad4aeea3651096880ed8
║  27c2a966dbac0716346981d5d29562b8b65a2180b3dff545cb766a2aefd8d08448972799e6f7f1d9bdd15ddf7d3054e4806c321e6f2a99da8dbbc478c5bf968c
║  7e36b90f52ee58890a12ab04370914b31c64dbe3da523ff758058e260e9f03628a84bbe01e5ee162701c367612558cce88a7f32e3cbeded8468ccaff9bf045bd
║  a99f2b70306f61fa5cb6bf642c2e37bb0f32d930ac8c7999e5a6a38c43b7347ea009cf3d5445d17f2f83417bb0ce41157e6eae4a501903ac1c0ffd3839c4e6f5
║  5c7ce1ef9a0f310d40e300338ea7ef006578008bea4b7d138c9f9c25817ff67cf60410c97b42f135d98ad303986e999de6992bf0fdad1dafbe10bcf62f1f165f
║  d6c41c8b6d24c40c68d63f855e97f58a0d579925ae440427c95ab881f7cd786158cef04256f2bb5d1bef35ae2105fab1576f81b82362a830bf39ae2ae03afe8f
║  0c9cea306b0fd1e8a6dd81753046649bd5229339fab22a4cf75ac991f7f7219e6ebc623b95ababb69b2b22d7de13ed5c525a683cc590edd0a44bbb52eb4b2eb8
║  3fdb54b773ced65a4a80d15d9e302379424e64388a0b93fec219a9fc1021c8b147a27b72b8adb40988597a5a67792bf5fb0f23c97566539944fe6c11f1cc13b4
║  4d9ac7819268925b36ab73a57eade0ba1c0592ed30e490ca7f821b5cab82920956e0c9fe91b88af91f1cdeda7213e0d7dc607d2d10eb07570075381873f0a303
║  433b0c8340adc94f42e71ea9c3b0b2485259afc0f1b723cb631ffe90c73d4804fbb12406732ce6ddd0c3d400951c561bbc68e5cbcb0d5fa1b6b5aec2664d8b64
║  e59b6196b6ee9d9d1d94cfb56ab6308d004ae6bc7528908bdd7fff15d60315e3bc9c63f104c754db0fb78b1da7ae574332e7a27ef6cb2d8c062e41f12cec3ae8
║  0ec187f47e6d806a5d7bca32f0b1b270701324fd37762f61239ac2476e386075965870fb4099f868a42f3aac0e7730dde7a8b9cf5a69026550e2a2bad397cc5b
║  97a19412ae9d4143b63a6abdf23e8615234230442409755d3f3fd65cfaae7bb5ce1784cff5410cef08038db6918b60ff93635780665c10864e7e3e7074074166
║  3b2b53709e03a9e6566327e03118013f5d1836b9ce0d38a267f8ed7b9082fdcaed476ea4706aca2f558b36d6e072793ff6e55e4e190e7f02ffcf8e4be37cf14c
║  cff32a18637290d06b5f5b23f5180bb79f52e91921bdcf93753ae7e3deb71fe6743f5728a628f479b15187edf60273d98bf33a6a48de0a95fd79c67ad0e63afb
║  24072e7bad07b15bc3875efcd7a0205ba54b752b2f66945d5cb650b4525832490200d569a6a1489bce6aed2c4988eb05697e5ac116445da094bf09f35bf901b5
║  0948e78ea92f8ed92d7935b0c0ca287b2d8efea1da2d21fcfce7dff5cf27e5aeea68e4b60d29e4e42f61c89771f5a3d4845964fe5a32f6619cd19f8fdb602144
║  cbf0873a03225fb12b5482270c23e84496f77e0530b8a5c357ae94b1ac95bb82bdf25cd58beccc31ad29c4e8caad553cd3d29b64bc6d81e848c6ceb8d8a0547c
║  85d79867fd6bcdb8f2c7fe85e8a2c091edbfbc0daf19cac8e8f5266d489c862004e66265a4d7f911ff81d8a569989883f6491756016f8bf0564516a71f64203f
║  4b286e4c830be56de91286c351d84c3d8853e150b498adb4f2159158eea76bb1b3874bbea3e291ee96a445630d0734aff10bf19eeb3b18d6a50785839c891f46
║  3b9d3533b60faea4a2709fc08b18ed7fbeaf03a933254ecd4e432dce7a6433c74ebe1afa4e61cb7261663348242d6d0609906ee335fb0397ace7e5c8de3f1411
║  a3869fbb5e2303ff236272aee977c3fd01618df2eb50cc0a215411b9e9b42fe5fdbb1403c18f84de01625abf9291ab5676977098e9018c82e039a09ff8359508
║  b9a7fdfd3dec77163a958f753806e5e8fd8d7909f026ad3acacbd552046384caf0f0a082afb0ad0be10154d8dbf19e232f74533dbb5b5b54521ff93cd14df790
║  d31fbaf48b19b54eaed85aea4133df76d05555f6a57052092d59190c8aff7d0bb61924571cc900efa1a667925e4ca1d4dc00d7d73525260a61d6c2318af59821
║  925f3c67575406754ff2323a5b1a54b1d310c12e512404a2796bb7d8ec499df72853b0bdd740ed1780b0cebe24558c7cc6984e8969f9e9251361829a44099c0f
║  88b20d2588380177fd8f99de96e86448744facb3a2d9b7446307b7035250452f734279a15c426e4025d64fbbc80486daee47733fbbcade89a8956724191fb365
║  19eebeb9cfecbea6664cf19d7e28189eb657c068d4a0e4e84adb89dbb50feabe330a3a76aea1c3447f6453e06987082796ce247c8134ae8d7ad8dfa7b1bd9dd1
║  ba41c530dc1f866874d1402677d00fba14e950e767ff8d1e7cbd7cb02cc76dfc8eb03cec4e190ce02bf2a4a470d12001a7eaf29637975bd71177592fd4c46dcf
║  4dc134bf064af39613d7d5842317ee41dec7115f4e3434e4fff93a012a5ac5eb757d9bf1d3fdb0f50d8e611110b272434cae73a7cd7f022486854554ce6a9cfa
║  d21cae7b6803f94c46292408d87452d63908fcc98eb3e502f0cb7ac8b7bad22f826fbb7043e0a2d219c1ee59afebb99fe0706d4296e0f00a2bb1e42d21011799
║  651e22f7ebb931eab76a465f3a1daa7b031341638641c00d3fb6e4ecb9be2e3b1a8269b6b761cee4db21dc4ebc87b2f5525d576416718c40a1bfd2a58787d8af
║  4b5df59386cefe73940c328557b8fd857c84c689afb34cce657d7f55ce86c827cd5e72790f26d2c60372c28e2dedad92ea10ca6ef7c13329c5373378d87627e7
║  1ed0a7c7a6984052de28eb4cc40ba66c5e40b9b5a0766795fe772b23a201079d887dca53c34e8975c4ef2b93ab8d8c26681aee14239d41b2f983a11c02af5f47
║  4c0e1464b1032becb60ba7e8d121c581fa1c1d21a7a8736ddc9dfb624130284ab21e5128c8a775d53174cc053075631ee9d4282ac64845ddeeb773996a5fb4e9
║  be23ff7fe6d67276db71ca0007d145cf96f9e1d60d565ae268b1c696a1538e5b37c271143926932d074e0b5fa6ad0bc0d466a7d13f7fdd1cd9ca405723113f23
║  b615215fea3eeb7439fd6680513d763f420b03767d9dd70680ed9fa7f7252a03ecfe4177e3db4809a98ba1db1cd162b20eee2b56d221addf3e3f0e9455dfc021
║  dec155be66805ab846920b2ed6604d2cd8fdf6b88538780b1d79a160bfc27df1e3bd879ca29f8ba70783d4cabcd1f26a91f3909fa668553cf268ff4a1b03afc1
║  e6e4aca2d2e91df7a69f21d0d671a93061aab90517dbf4759eaacbfc5e04144c278a7e36a7411f11bef3afcc84e422f4cf2e38dd0cd30c3d9ac9659d6f00ead6
║  def86f39b22e00b2d0b60906cbc6c7049a357b603b2c4088a379298dce1c4605f204496dc9eaa5e35def7aa0143fa7734d6d9e80945a8d662c0182cf5f83946b
║  17f3dd2ed50c0f34c1764fc7e70b2689b902d86f6737897b7ac0b073d1130c060bec120a0eb5454e583db6f41c4f47e913ff4a3fbe81a3f119dd55187345fcae
║  f469af749042c38244ac4e1dc51956c861e4d2573d57fc0d293a5b8b1617941d0076dd0b83c0d72879f34d6a44c3c57ed0e089b8a0a790b9c28afc870208a112
║  cd1a0459760d95822f6e233b20d4064ce791521dbf75a3663724333f77cebc17a271b8ef4f8d3c46152d7ba8ac52566f226176432c6b6581c92801c727866228
║  1d296d0e6d64550bb2992f5480875ffaf688ff826d7927c554f00e692eb7d4530324f5dfaf61879840e32743f5a5a5df735dd65135a5034c63c9a71c39b3a1ef
║  75e4a0f00f3d59eae9eb93fe1771bb4cd2f186fe9a066be6781919a089426528d482da83d49a70e0fcdd7d5d11923040916d025fefd53008926a168a617d2f52
║  79ce080c523aa809d97b5a1b762b9736cb7da915e47d7e22210183aa8b91161019e88c23d5b76a0c1744ba17bd1919de3ca167435a142b2696628c9803f97d0d
║  b4d2874cec4319d86cfd3183acfc8c43d5b4435f7edeb85c5ef47ea579cf6803820f0636175f1083328ba31edcf6745cec9f639baff2ba05e28ae81b9211ed7f
║  0a51b3f2019874dda11414df1b3c172ccfd7bafd9c26ac2b7e52a5ad6a9c1f0f2b6b60ad6b4fcb667bc5cc9d5717fa90d95ae71c9c224271c4c7cf6fe3233ec6
║  a602b62d5ce2ccdddcfe66ced4b326efad366c293de60848d7561c5fae6262e45b85409937e135cfdd31176c027d18faee5b8be607ceadc96495867947814286
║  9048f3b8815c3c5d50db632bcbb0f5f22f74cdb1a4f0586327b1abb4cea65db236d337834f609825abc0d3d5f6095ecf898c4e3b997cb005d4c8fd3d154aba8e
║  35ae8fb7e1d801fd2286869a0cf1be5fe82cdec5523ef2f8995d29ebaf974f58568c82177a116a3daaf4faea8d6fa6e729a45a969e6856cf40c2deb40ebd0c45
║  8bb53f89489e3e0834a20349403831b29db8f9cea75aaf853b25511910e69aba7ea4e3e5fc3d23f4c80eb8511a3f806e05c708d3f0e691cdae948bf1e7c26792
║  1bfb1bee6298d554a164ed53a82d4f9e2e212b197b81386adac6714b9be98ca74403fa41e57f5551301f53ad402047ce399069a1668a73fc21bb6c9e08e50592
║  48b438f2aba8e9c19e0874bff7454aaa822ac63cdaa426dafd2e0d39c935e9da307c870e044fecb46ba7b765c9786662ac6eed970bd75d3ba8bdd45a2520663e
║  22878aeafc74ca2f8788f2c22d8c1e812fe2ddf8a36d2605f1566c640cf6f0b7268a19392a09d84ff81af3981706c4a6aa23284d05c87028bfe377995a6bc12e
║  b1f74786aa09c1d5f5fc672e4ef284860200cc537b057ca45b1242c454a317b93566fe0c14f6f807cc0439e86ac6f6607c1546ddac39566b3d377b7214eb1b25
║  74b6c090cb75cb38aafb4e0359a99e01f17606edbda46e66003c21165296e8ab0a15906b556d5408136b69e1b3657d8392c756fee312e951d1e452c1cc6543e0
║  2072919c433e433618c3b1491ca532e1a2f010a54fdaefe05a50c308fef29356a10b1f88cbea883d28bec485fcefae31a57cdfc5ec2da86c355a3df3a6b96e35
║  e2b098373a91be2740e4ec1b4fcdd6518ab8527078ebe6a5c9c7932a83c05bbc142f188d8d8fb1c8f4e914dcab5b01f465939638b36203576ba6ac44ac5c2704
║  9131d7fc3acb689b40d7ac0617327f419a1b030ac151a40b5a7914873f353dcfcfc494b3beaebd9f6e6186484caec86b52df98685dd8c6e8576f735bf825823b
║  1c21316fbceaf2fa1721505f86a6a7abcd0b0d2d5284aa63b4b9dcee07707a85c1d3e70032c6f6f7fa0d16494b5a929df1fb0f3142559bb0b500000000000000
║  00000000000000000000000811171c23293239
╚═══ 1 ═══╝
*)
