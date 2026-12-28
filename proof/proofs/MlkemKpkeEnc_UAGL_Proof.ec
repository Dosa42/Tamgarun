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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  7a6ca2fc94813607a605a035762cb84f49a8435f212b89f90efd7f25893cfc923e31ee567a68bd1ca47bd8bd261f0cea59659869d223080aeee7a9bdda78e202
║
║  e6630f6eeedcb1df43243a5e664af5fda3602ae118b5bce5c49afbcee1f3ac6ef6e87aa9e57d42e9b85bb6209911d0cb14b713ddaa147eefdbc19ab5e73580dd
║  0b9a1dbca0fb8e46c10cb6a85d16c6610914a3582e36a1a066d7676a1bf0b4a4a56f6300596c131978d8c3c4fb12ad3165f74e66698fb55dedee79083b0bb313
║  b02ab6f9fdcce923b1785306a9dedfabd032c89145187bc7cdfdaaec3c02067f8f06822efded586989a31de1298f10d43a767b0e8369396cf8050c61211e06e1
║  ac7a85354a78695a200967f371062e0f035d6a9eed4a3819ff915bcbabc8e875ef64df66ca08bd3b06a5a576589d671eef86820d355538c0b3e3e2cd5ee9bf68
║  68339144fae1776fe6457d51870cfdc1f33e82252c935a218f366e0375597f0a794f85914143038c063c2ac3dce9c852b8156e88d92eee1ea19a91d90aacb955
║  c10e29bf6cae3db96b688962801b4749b25a85603ade18c45ebcd707ad18c23fc2986a19df6910e24e662d420709da63129e7360d6e462d34d447e2a934238b9
║  66f67147043b487fac54a42dc64d76e263a5d1c297dd90c2bf486e89c7f9fa9df104fffcc705240e2475d2a96f4e24da9a0cf4231f0f46416f26fa2376235606
║  fb244ecc8e22364d2343297bd0b66c2942d9a23442fac678f96c135034cf73a77b5953d0a19210ea7653c58cc2bcec68220db08c3d4afe6b5207b259cbc517aa
║  83717151df5af476765413661be2ab4f5a4706cf01728b187eab96c5319bda6b3fc9e03c48ff0bb6626ee7c65a843da58b0fd2beb334f0f964a3ee3367a93e32
║  886d64f87c5f512d3d822079c3153ac8e004390c7bb7e652ad16fdc00218f0eb7e88c6c27952e35924aa38a121b348caf77385b0680dd0297b7ff45be22910e8
║  192bef80b6493378685e0125049a1b4092684b0ede2497af137839e9d697983c8df8b78b5856c388f4f921c4df151285d17b7a96e51ef16d10f8740a88a25d26
║  d6348824590a246a63846498fece90bd5f303a2f6fd14c1598fa23be0c67af0af1fab2bce96c33562efdfddfb6d99ee886b710a8ea320c6e2bc51f4c8fb0d933
║  39425ed743548d2153752ce5493727bbe222f5a9b26a89e459b3d34568fc5496b3002a44997c2f5b65b54422ad99f68a30145819c09bad8b75ddfeeb0a6926af
║  3dd69d87a620c427386f5d65bbc0b08356532250c211f9d45b2521de5a537568c2d1224285bb6a8617ed6c3f8cd4e24b69ae39e8eba1a59678c4c06d7df5e130
║  4e4d26059228da5896e14250c0d3e8c8ae430f82bf1171ebbeba8bb0e9d577ef0e0f1d93c4a56270f168ee358a9c5eb77b9587f5537f08f2247a7ba794d3c580
║  9fa9bfe4945ec0fb5a963135c9eba4ad40b8bf40944fc498b93cb721c155fd8176214a06825f75d0b89482c41f499d5391934cd09ed59045de4c1164f31c1014
║  c664dea2cf5497f1f1d86d5a35d54b09432afb3f24cfba40c7aa571aa9f2ea810d591e4a9cc9d31ff93b5d8e41c8ba2a1a38870fa0c26dbd249255e9ed4714a9
║  de25a6ca29afdc2b765ddd54e6e7c9f34a938d85ef4ebec26bda23c63fd88fc0f085b1ad5eb0e57cc98d6197802ecab2f35d838d7d4ee3bfad151e6d81cfc643
║  e7325ae95d70867b19b57f1b49c72f10524ae5e7826ccd9fdb11faf36fd665a1d4577a47f1fbfeef747e547c21ee5593d17e49c2cc74435b5cf1890f3697dc0e
║  2233c8d9c44d0af5ffa70e3aa9f5c71c4de2a2229c534367f3af32b1683fbbbdebaf917fbeac70096e02b3cb09bb44f97b7913c51a795045b67748d5ccc9bfb9
║  f4a5b392b407a7e7e34d87f0b8cf636f39ac7a02abe60a0288c93099170a8e6145e83b68be34588a3538108ad4c48fd65823367fd9bf5edf13b4f47b45554f2d
║  8720eb097539cd099c0e0d7b7433890fce88d8c56a51cae30de84ac31046ae7d15d79121260fc0ce27f1f917448b1b4bac5bac002d2adb05f439ec42b4faa000
║  3ba83f36f5c6c1c7f4ac0be09e1e4eb168b60f27e86de369a79dc5d51ae174669f34a4430f2578a0c2378ec0deb826ed248bfde25fe6376364e4bdb12be66f4d
║  9521798d0dbb42c38bdd97d6b6c2349e2e6858b571e139e0e54094bf5d977193dae76d6c62b0d22e1b5df6f1d363b1c4af4d8eb8d360470f339cc398d7c03f8f
║  b2127539270dd740e20301692931ae42b79133d751a21ca561d2b4aef6cac5bba181f1ef397b837244d0abd8554ca35bf85ca2faf47e610c940bcd4ab625503f
║  74ad36c5bdb0eed1f67aeadca45dd65b8a2fac0cdf6ff29f11aa996fe2d5c705a852142ac75855109832df11b127e95edd2c279999b46cf088353262b208df8e
║  2be9c5101e06b76a3315342a64905888f92825308578e1ddfeade0ca02aca3c3be2ea34ad17463a3064deb3c62f1860ce999880074571e56ee06394867a25c26
║  af2037d7f44866f260575d9aed070556d96ee6b5e41615e2958dfd9deb0de7f81f3693aaea827e2f4e7ff3482ea04b42e05d32a728a449a2b0de73334e7f008f
║  07c3d5bfb489038e21ab1e722a44dc75403fe2e33fd15afac3efddb0c7cd032caa149bde37ec95a61a20709953ba82755d4f88176b02ddc4c8460561821961ad
║  f41d4d87fe236802ebef40febd397b41dda57ea54550952867c96ce47986991fc6e117d97d14393b50da54411e282408f8be45b903aced10e28a7ba3037d1ba5
║  7fbd7db6f0b8ab1b042ff03af62a773fe163a52aa3756d3f8ee31d301ef41598ca4b7be66346992a20b17d2c6663fc89ba579201e7f456757e4b9c16020d596d
║  b95efbf467f157f20c01ea133caae46a33c4bd054fcb8c78040b12a6484b51f6568c7ae8fbeb9ac4d352ab244489c02be190ee034d979ab3d365a78783a78a51
║  648ae3889a3c4ec0e65b707aa521fbcddb6029875ee5af60f2ebf785ad5538b26a9099a9a8e7715e50e3610b6e7054053f7488ac8cf4f05d5be1c6659ff091a2
║  bf870f37d431a3b24d3f86f72cf380dcd96106f56ab30fc8840ee7dddb4b5983b29682b522b52af8048e5ea0884abbbafe449c5b2ce630a3840faa116ce21cfe
║  f3c2a72ba053603b243cfa0ca7ca0c4d6c359b4b6acee5ce2eceaefb4c469e5cf7f961ece1e8cce379489f7d11978d558ed14bde4dcf6b4a7682e383257196dd
║  68a500521d29f4835560c433f6b2b70df971c24381ec5942413c3c970b22a1fb1505e66fa0224c55f00cf00789e83dc37151600d94e2a209ad834bae5eb3f244
║  60d8bea221c9860841a0331fbe5159b0169c7a3b0ad5d85a43517cb62ed8dea3bddcc11cba9cbcefc5b05ada070ec47071a3c3476e72f54688306b962e5d17ae
║  7f468b47fc3254b114e3a41991d969d691d9c5e988f0b3a49a7a44eefd5f2e743ad4ee0c75400c1ac8a785ed8d15362d529e8b7883d3a9a10008f12552112c7f
║  44fe8ce96d477246e15f42219e70c7bdc36b97b3fdb87af487d0d9e3b880062d785ad7929148b1b873fac682f2adb782171ba07c616ca102a26ab5f9ffbfa506
║  c4b2bb65cceba18743f1477e958caadb22f875d495b3a0e016b1981b3ac5e8db47a30646f3ac8663ee81f4982ce74bb1a487f5a1f9da8aad8326a59cce7ac1ff
║  ecd483154717f406a7c8b9beb43f61e5ed8efd4c0144d7d0d7dd8ab547ea16c17cc3381d2c3521e1935bcb65ee835c6967260301ed305512f5a3b1d49f7b6283
║  e385f0333f85dbf2b0813d637f379599bd053e81444906095a26444c77da403dcc89b05085440cc755c08fc0996ab460e75d04838cf4bc5fa8ec2fce0e4487fe
║  4e3e5be22e3ee82f327ecd498385e9d4bfb1b5418a72aaa141d242ef6476048c3779449d9b79adfbb73b7503acdc0e414d57c0253961ddde896f66420e6e334f
║  7ab7668bdb3b3e6fad16886437396b3cc1467f377756179548daa81266e463954193b8d242e82194878d7a30e648fb244b44ecc8078fba11e9b4ac32e33b5294
║  9d0bcc6fdb87eb5484362466e80b757f1a7c0d97c645141eb8485ec273e3f3a37411104e66a6befc39f56cb712a61bb420ea5d629ebcb97ac92b2c9864bf4fde
║  2716a79bdb40f4227f5393d38370bb10320b66bdf73c4422d6b0c7c40bdfc25e37430111c1795e8b7377903250e9e1c64bb9e763935743af295f7799e4815857
║  6ea2799d16f58c0d3a631ae8364e699b8449d2a9840b5201ce674d443408840e227ebfdfc22ff61849cc76807b40e77356768e76b869b8f94c8aba6df29899c6
║  e00fd8c0491aad43c59641d1be7693b90c632cb800b15ad345d0f11a2c3260b2ccb041bd7b8a4348d44b51e99c1e9618a5c0346f0af01477dd7b9204b6c1957e
║  25af5c92552e0f02931c92b6668e88c66cab2ad323d696fa93e553931850a52fb833e2df334c034966d8f4942c6c55e1a0d8c6d395de2daefea87d7578fb6ce7
║  b7184e641e16db9262db21a44fa0f2b59b79c0f9aba8c820594d0e1f2b821adfbe6c7ec4b8fd7eac63f8911542f3b467bf30beeed7c08ab13451cf595bf8e584
║  064c4c494d1b4827b85ed8ca7526657c8f69e17b029702b15f50d530dd36c424b75740d9ed27943413fe0f785791decbf8276e3f4dbedc9489f87f1c02a49896
║  f724a6c09e6749889a52bccfcb3a37c915b9479b6ead86bc18876dee9f3f8b0352a630941efc31467aeb306298b1043a44b3fc0b0e8b355e1a77bd472c3a5ae8
║  7432a382901f9a3b39d628327cf5c089b4e83113d59d63728e4e9bc6399798f1e01ee5bff1c926bd6bbb0f5bdb1033a627c6c3c791a52b31f46e3ad275f82042
║  e1f00cae8acba175fe66fcb0b238d8cd5478a9f5360ed5c660c6e09c8ca74ee8d2abbd0831e36d744690395fb455b18cb763bc5d2e945337a5f9b3a932edbfc6
║  a2bc06341cd70328fb901adce5f04fe468cbb992449fdfb0f773db8e11e39d9b91ebc03be61c5b3b7d496649a63c24cae4bfadcca88d00a466ecec98dbbea684
║  fc71aa19dae21d857229da48f7eeed8d298a42bc4944b4272e956d1976ca2d45ce7b5f1663b49a5e41017dd42fa23158ac5da9bb2fd28a1503d274fd4e003d56
║  8b66e07bcfa87cf037924a81a939cb6120c74926b6c3512bffbe1885a97c8e32baa2573876f4375c77437ad24650ffb4c2965cda4cc2eb6667ab132f73528677
║  db9cd144da0f25174c91bf87ad0ab131e905950bfa399573eab87f95a31f56313bb9dec304155d3a0d1433e0447ffef2499bcf0ffb0a9bcb9f4f7337396c87a0
║  fc3b824e6be64d716226732528e8b66ac6ffb5a9cb58b785a7734978e5053c4cf6000ccbb063db8df54e1de4ce1e50bfbe6883f347f9d34a9e8e6a717b31422f
║  805cc288f7d487b11e8ce8c60b6bc1e62161ef850ac7e24f4f39cff6fef8abf125da51c812534d08dd8c4df660bf86f7f336167d29301ed2eda2e04fe424c37d
║  b897149c0d23e2b0968e4a9e1446eaaf67a7efcadb6d874e41f2e7a8ef48a46fa4ca80e46d22fdc4f0e6669ac183b4963fedebbc00805f8843efd39844877f4e
║  a374b1c8a141caa1c2cfcd6f7e40b14460316c0e770758406fcb1555b18c473dd6eea3d7fcd7a33c7b8bce31ff3e2e5343ba3a74a3c8c81bd28063777c4e034d
║  7b8cbbea3ef25954226e8daad869d760da6db3dbe067a6f495575c333caaee88fea82b93dbfece7450cb0f73fbde877aeea9e6ab4a2164b0dfac6bd89bac255c
║  b69c7db3a806f3d209a036dd77f7568c17dc85bda9bf2c5c0cf80c008fac44fa7341701aeb550171ab9741df5eae3db3a105204f2825ee073f3e81392e10400b
║  93e6a7573506224366d7fff320b1b8366ffefda2d110f6ba6d3ec34ac1742c0add5f1bc793ff7b9e464cbe5a20438bc38449c1fd945df747d09a1a02de08200a
║  28eaab20895d7d7eb05cfdf79552f0c3af95babc3cec65685f8ee0ac18b29ac4fb65e79ddbb766ffe7e01619b61dd3de0c6072a4ee5a4ed837378082a7519d72
║  ddba02c862af38daae603d81355a5fcb80e6ccb3b87831631ee6ffabed12b0f2d30c77327247c2e7e94855719a569ff0267f3de86d15fd25eacf5282eeddb482
║  fe7b62eb47d561c27a3abf781fb828e5bb137ad6d2e53bea4b49e3cb3224df78996c6375a8f5e496d637ff11e37693f518f0692eea44c15594177a126bd9b0c0
║  02c3c9f4b374ee752603022f485cff9ceaa06067571b81567873afd900ccb4ec36e1982ec6831d9f8f6dd228985dbacb4bf834ce09353220f4898c788c39c398
║  da44e1f60b68597400673a67c18cefe3249209194c79c05742b7f3c029edfbfaeb67081eebf3d6174c30ab62d27dea5d73ab3bbb575285f0229e903dddfda6c9
║  0d3c47b48326ecda3c6c9bb9041935d2367c74da9f586e91d4d6f5eba8f0303bcd90e794d4424b0e9f07e143b409eb9e1a579bfed2e0b5620928a36c4867d01f
║  5f718587d7031d21abace2e618213b4865a3acc6e5f45fa5b0cefb304ba0c9cd1a215d6f72d8e5e9f8879394b3b5c4f218728ea1e5f400000000000000000000
║  0000000000000000000000050c161b20293036
╚═══ 1 ═══╝
*)
