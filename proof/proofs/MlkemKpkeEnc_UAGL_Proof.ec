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
