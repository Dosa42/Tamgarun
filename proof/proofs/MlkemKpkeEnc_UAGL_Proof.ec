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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1b4272bac7d30a8682cb806988dcad2eace4b86f819aa4b1b06c466981ded2e06cc5d668ffaecd9f1b5e46f7c91a6ce0a3d712e44d1f26edbac18282be0f9501
║
║  99988668705b8fd1db4feca48bc8ab191ab3192d1b187f7a83a8b878c87e9031a675d0eafa6d3970f6263d2c84b2612c8f0941fb54895b18158a8112b5a9c03d
║  815822802608d286320f3fb01c0ec011fbe1d2d6ca8df2e735fc11981e0d11ec87f63c58acb37862dc077397fe23c2dd2c34643575c2486250e0e06b1cd4e961
║  aa3cbd4dd8ffa98be76d9b4712329511c047f99c86f8e0a160b0543865e037a3abdc5d44b90f78a56de0ee10741d4dafa43d721966794143168eb5a4fa79c9c9
║  7a5c6a1ce4e5113d6bea76697ac2ea250797010f71bb2053e6da2ef00c53cbb89d32601f900c86cba7dc749003949ac095a2a0bffb44aab8d67be463b4961d68
║  51f5b47a8efa48206fd6afb5e19ead1c964200dfc666bd480b3b68120c3b01ca55292515bdadf3ee7bd5d3cde53f30e05d0279004e1bb308e5a64fd371e0b2b1
║  1ac8d206a12498e8ce1ce118e4cb15df0a4cbc7cf56dfd290b57c6db13784eec3f8714ab3a726fc8c8f03aed288745ffc6b61b686fb5a6043bd1d7acf90afed1
║  dc79e1d806de4472c5b3c6ad2ae62ec65eedbe79a6229ba01c00931c341f70d42f9cd440c02763b595f9c5cac3c38e44b98f673415a01f3d9bfe20da3f59d657
║  04de716e74d55d42940b6899f42f502802dc38e4510cd1128dcefdd8f7fdf4b8db6d29b9420d262b84ecf1271839f5f7b5506cb51b711571893e5f3e25a02589
║  510e2602cb57c2f9b1f494ffca3af6a2500f899f4c3daab6df68388c6489c8626b6bb9a2798064a89b97bea55cbd81422df8d8b36ba16e76a1ba8373ba8b715d
║  20ae1cc716df45f89029e5c5b4d1941501f5eeff8b6761023c241d2df45fbd895b62041ffdab8c129ed206694548c49b3425670d6ca006c242073a6e6d7e194d
║  d7fffde0cb8974ac6d625fff3888f47c90cb80cc4fa57962e40b8a7aa5188cd8bb7f0ac7e040fb54381344d2527b756c7b7e92f8cd2531d11c4e5ef40b440762
║  3b9b1460b26eeaf867310b8759f9172c9113ba07255d8b0354aaf38e19a7a981c832075a6b9a1caf2fada60c231cde1d4ea50bbdc17f0921d9a5b8e2fc96bc13
║  5c9a2d7b69f3cee38a513d5bf17a704150fe8cebbe7eadc2c370b6bf46514b71f9e05a5a980a940eac8347da4abaaf6688e96991c163c74974ae9bf2e8fab18d
║  08679bae9929d9683e52a742c9ba05271c9abe0c184107dc85b14db1af7861ca233e78e00159e6f52641bef31b253f9195df4a404523bd695fb83e6978f6a268
║  bdef1c90dcde7bfa6151b69bb40e96c71db0bf2a959b7b435df9b398ec84f78c9b50f751f193e00c4b14ff6637668aab06c3ec49852b0b9552221204f3a0ce75
║  8502090f6e6588f3861d3343c825f2f8db247794aa54331dc5c10ca405b19cdb3aa315e28e8ae0e5c8210b95045b607e130672a743777b76ed751063798178ee
║  e753d02083a589ca9816fb02cca5cf8379f5f59050dfc8bf383c37b9bdb19723261cadd0e516c1616e71940d2e709e45eda7a323a4034f8057ec38caa867abe9
║  def3baee96e4e58fda1ff3ed72b36ba9885dd28f4e0101a35b394bb3c39e5a5d89de61d76b8a6b82ecd6bbd8d0e8a6e93867eb76525646765e4abf3af675ceaa
║  f68527c671dbfadf52f27cd35a5b56848ea3dbe388e1baec87d59a77bca8010a26c784ba32435648038893f81a73016f6be8d969d52870c3c2ced1e1b4fc49e0
║  4cd156309c1bf8f2b313cb4f89fe3e9b5642db353aea233899bcfeb312fc9d026dea593cb8befe0b74349e73056d28132af30cd1ffc90310c7af44ed601ac192
║  35533037ad6fcb4c491fe3abd451d484cbe1cc06337d4e8c13900ca77da5b170ef35288e4cdd97a8e7dd7ccf35cfecc117e963f50a3263657b4031b754f940e1
║  3334edf2ce9c1feb24256771fb98c39d121342b638122c9844bf10ea60d9f2734566bd9533af5165a5728e6fc9077dc0e3e49370bf4c7d7733a929d7bc5ce8ba
║  c263f5125665377abfcacedd5b6a5f0f1831900307e088e3244a75461d33c0ead1278a472123122b81461b5e0e6e147336f31a88cc47f8c55577148fdc525bb1
║  89f1b31a0f8416df2a4a3a084103260eadecf1978dbd35782c0b8623b553c8d02a08781f7dc53adaa53aedf63a673a2ab200f6be8a483ae6424212060ede8688
║  c75f85e6c0ccba596429923c50bdf72cab3a082cbf282ae50f787aebfe536aade65ebda38888ca3ff03625c48639e60715191887624d7c10edd4410b80bb1137
║  afcf95ebf3f28e238ce5309eac8671964084f63fdcd1a0ee898266fb9859169a75cd2586bab76b19a66429c94eed8af6c31b136955f8af8f7cadbe1fe906cfb7
║  688144a2f9efdb5ef259be3e6f7126674938cb4a769b7b19ce6540fde7ab9702069e02d1820a849dc42e3b3dd89384a211dfe447159f6558ff7ee9682224df13
║  15168e6ace0e53ea29d22610da48f56e205e1c7f04250d673ff925fae4f2f5caa3371ed90949fde919f90f3dec22898684c9f7a94b0d097013137b1d130bf29f
║  d7969adf22927d055a2b9dcb4137e5e4def3fa4856e81482d5143f1261e271096ac844258bdb39258b0731d8d3bdd00486a5c494a502d5411cd7e02d4345cf31
║  2bb2d89782bcf403d91cc6056a2f06bd0a9d682ce94c1b7678772d338a053b4278f2aebce3e6e52424dcc32d6a9c7ddde0ec4946fb0755661dc03deaacf83723
║  f1d4544d472ab95bd05740d790846bac3ff26a18465b6f031c283d86b5f6b71f51b72deec387d93f784daf2a355dbeb1cda511290ed3809e5bead053235033f0
║  673455a7e1349de22a3110d0602c53994877bb37c8c804da84ff44fc1389941b36c9b5155427daa05a0c156c84bccacf56aacee9b63b37d1e3649f224838dcb9
║  87999a33cf7c0eb887260fe01af8d72dcf6136d278aead3ef64b385ce3fe77ddd992aff79de03bd97da4936be6c1b54e4c32f128c8b846bc576b1d1b662c654e
║  bd47d8b6a8a2cabf42a18bfa4dcdfa5261247e721497302c87985bae740c50dd5bdb217e8dce26bb2cd8d3528f472d49c96a51827718557eef6e75f1a8243b0f
║  f6aa957f9445c98770d7c98e2e2f659a4f03f0ebeb970957a90f9bc580f1e422a06e6ba67988f62bce8d6644916688b1eb9e6825113394d307ed18a49f78fe10
║  7f24628e5f0f89aee2928d5fc857ac3e235cc5993a6cecba16787d4286eb672beead4a6c183748d5fc3247f31b77fcef33a1bf7ece2f659c15bc4724470772a4
║  c3c06bb29326ca84c41429dde4ddd5e154d2f3fc442e965a25bcc7cad669f38be81a5267a439597ec280c8135dc5a950f1d621c65c3e86a23a2c51622cb47671
║  ffcfa0aa67bef4f0ebd1aa4646e4f29bf101d63827d299d5ff597779e7d8a5ffed59a4546cbc4926e08261ebdbe14fa30c1c83a5353457dcebbd7c13c06a1fa8
║  8a11e2ca280781b1df37911b7e47912df2fbc0ffd008f8255b8e5e28ce37f923199b780f4104ade223ac13ad861661b8d8e22e5ab84be07453eb224e1a3a3212
║  580c6623d6e143a41c9cb569510263ed120fc3ea5029fc46228380adb5a00a85a62ce0ae3552e60faa6ea55b7ad90e67d7c7d33913b22f859acae1e2b9cfac8f
║  6afb52418b6795df72cc2f1316def32b0e55d3165610ecd1bc04fbe6eeabc2bf41cbcc1172e385170c233b9030f4c98901c907250fb97879c65a6cb526a922e6
║  330958728dfa384383780f744178f0b19e32150bb315c595fa803c7269f2c58aea97e0d391a38697c07363032b35ae8322707302aab0671399a978ac8ce2ef92
║  896b7ad8c7187417583e1835bd3ba947d2f0e1452df2adf0992e0e57dda4309a39278540e6bc72c6fc3a92d6a2ddc3dff04a6cac5951a15615cb2e07da727f7a
║  dd3675d8dbe6fbb2a16df4b83e96f58bb560f1af306e75ba4271e23f537496b4b17373d437fcd4931e10ea21ee97081343d02bc92bf1f1c4d10c15feb9a87497
║  6244118299bef2b399be56d4da24297a138d1ecdc30642b2957b630773326cf6a472e8164bed53ade197420bffd5ee50cf21fcd517341186fafa44116f9b824d
║  a9f885b5da7903db06663726b4500a68eb10c24912993d3442fd4431b817c0b5a14a94ce63dcf62a4893106824ac2f205a0a09f31c8f165a6075d1b7a22f6dab
║  966357045d0ea5f4415e5780849d6bb1483d46334ca058dfd5123002770f1e5b10b8eaa8fcd504bc1b0d25abccf25e60d59efd3c12e399bb84a775e05bc4b465
║  7a9bcf16a64758db9a41dac577dbe808b7fa11b34d9d4e628192879b662fbd3e786560eed94ba1d7ece29e50973a30d29dbd5b52c7d2418f05c1bc579023c5e0
║  b855e0f3aeeb86ee2c8988f2e80dda59f52a2cde4a730e3fa441107d7c663e93cea40ef91a7bdde049f6f2a49fde2717ca59daea8180f2a4bfc4147d148f7a3f
║  990ab215c62786bdeb968adaf912e8dd49de038585af75bb5f039b6b360f6ee7eb81266c169e44d24d96660df49ec23984eff6e89bc302cb374c90fc8e198b0a
║  25f88cc1d9bd1c5acaa3bca0acbce1e8cb5f6a659dc3b6edf679af03e4977ea8850e1d055de1e7a87c2008382e5ab444c65005c7ad5d50705706d2bf5c430ca2
║  f130bad71029336d96478176aaf13011f2d01fee033e17caf634f0dc1ce4540b4a487796aea183949a11b23f1866e4c2ec9c0fefa44ff6fd606e26d22774ccc3
║  5780e93d4588806d7a0ac0d718d42fc9fd5faca35bcb4333195e0a426cb6b5ad175eefbc41e70fae2f9ed2e5eb3f4512eedcfac2a0c7980ed50abc71f62816e4
║  3b863d51f838803f6dd6574d0d9c846b86233bf802935d78f75ee24446c2ed5c269a5c2b46c315830a570e63037a36fc514838773b14a98526af181dd449c696
║  49e7ea0e0926932b44ac2a4dafcfc158919ef60913703565ef986360e47666dad266f1ddfbbcf0f2b68742f693c1d43c794cdae296ac3956be19c1b74aae0d72
║  74b953a28cb6abae620e2a78f7b0b3b3e9ae20c26479d379a8f11adcefe2bc7c8fca9611c360ad736fa05151e15fc655e427958be05f02310023f924002aed5f
║  88d12e6714d1c3bf79d293d53beca7d76719fd12f80c05a7396b40a21829039f7b247cefce771ce46863ac29ce65c8cbf481955f5224e9c39cd7840cf96917e0
║  5247b7a5fcfbb823f9ca068fd2aeaf4a29098f70e8f9c7af916c8303cb85385cdbb96e19d61961d3d72b40c251e91747517111d71dbe092fa4fad525cc6a265f
║  e29ee90df4fcfc7ce69139500b20b960daf5393064e62505235d8ebf7ca1d21a9e358e7c55713915ebc2933acd7c47650cc2f4d4cbca16ddc78e3f91bcd8b4d0
║  2486397581254a4ff5383bbf9cb9aa363ba83aac2b75c884f6e2dba4708ea7fe09b7fb49e04a81f183348f9f2c7161c51974eee88fe3fd374395fb8d168eb211
║  fa5b48590d2396f7531547c7df4892a80c33a1056254f0d35ecdf323b6bf3a2ae81d3912d875d01d36012b24e17abd116b14263e9891f133f515011f08b613f5
║  76b8849bca300cf88c377085c1721637c5bb0a543850c18497145db7e21b2ae9d8af130d770e85f33c28f8ed43dfbd93071a8f65d96135566af88ddea56ad9c3
║  9cd8f8c2a7d3e1dcfff5571df3ee85ab4e96906e0012092342067529795d23e937eb51ff34a6802cdf6e43a3164b41127c64efe043fdbcf59db59e2533e0f98b
║  ab4111bb1218c7cacd0bc6bf2db7bc1d3b4c2396735c24b1aa95abe42acf01dddbf38a8471c44f6b17e0b8daa214c6460822a73583db7141fc339645ac2f2b13
║  9ed1ecf81e992f72d0f02f9d66ff67d58ac31aea4dcf070243b8cf575c7735d682c7765e3d3407452b6e2990fe0c6704dc30f7b78f381416d01ca70b11fdfd65
║  86da1c5b7c406f43b137ad333e1c704e5343b7334f943e8abaf3606c7e617d174919b3a337d7c29d3afdaccf98956aac2b9ad680861018d639c8adde08a22e87
║  eec652dd38a2fb4e2a7cbbe9fb27a6a7dbeadd93b90ab130a070402c7f57b8557b2e898f8fd5adf34e5a0aea1e333f940320ac494e1db51f15af0d5dfc06a882
║  1688859771120f0b8fbbb3dfd5a3e40d6b05d35d9b085b305a6e2e623d2d50db8cc8ca8bf87b26df20b5dacd6bfe1ec013c0fd006df8d39a6caa921247f4447f
║  7ac389aaf44bf26c9ca527e9c34a55bd6efea8260a63ea9d1ede019e9ebf618dac48da25ea8b27244dbcaf4e127dc1abac12ff79f7c61ae122e7899782b40310
║  2da376e18e8e402f03466fb7682e6694279365c9f2575d624a5bbf517eb6dbdff71d40c14407ecf7842bb94400f772d6b07e1ec69d7bc2cee5c2e9b53e89e9f6
║  846a351b3b7be4074da418b3699323d0cc038233cdf8447ce17ce7e968029cde69bdd4620fe67b0b7b5d28df1f5f44130619ce6be40b6cfc05f846f818d94779
║  2c589fa0a5b4bbc5c90c0f48aad7e9061a3243509709193761020717324bcfeff21d575d7b8ee4edfcfd297199bad9e8eaf7fafbfd4173dc0000000000000000
║  0000000000000000000000090f1519212a3538
╚═══ 1 ═══╝
*)
