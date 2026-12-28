(*
UAGL ─ Sha512Digest_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* SHA-512 (model USha512) against FIPS 180-4: the digest of the streaming
   functions, sha512_final, and the one-shot sha512 and sha512_oneshot. *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL Sha512_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* sha512_final                                                               *)

op hvn (H : hv) (i : int) : W64.t =
  nth W64.zero [H.`1; H.`2; H.`3; H.`4; H.`5; H.`6; H.`7; H.`8] i.

lemma hvn_at m p i : 0 <= i < 8 => loadW64 m (p + 8 * i) = hvn (hv_at m p) i.
proof.
move=> hi; have h: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 by smt().
by move: h => [->|[->|[->|[->|[->|[->|[->|->]]]]]]].
qed.

lemma size_hvb H : size (hv_bytes H) = 64.
proof. by rewrite /hv_bytes /= !flatten_cons flatten_nil !size_cat !size_be. qed.

lemma nth_hvb H i j :
  0 <= i < 8 => 0 <= j < 8 => nth W8.zero (hv_bytes H) (8 * i + j) = nth W8.zero (be_bytes 8 (to_uint (hvn H i))) j.
proof.
move=> hi hj; rewrite /hv_bytes /= !flatten_cons flatten_nil cats0.
have h: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 by smt().
by move: h => [->|[->|[->|[->|[->|[->|[->|->]]]]]]]; rewrite /hvn /= !nth_cat !size_be //=; smt().
qed.

(* the pad buffer before the length is written                               *)
op pbuf (L : W8.t list) (j : int) : W8.t =
  let r = size L %% 128 in
  if j < r then nth W8.zero L (128 * (size L %/ 128) + j) else if j = r then W8.of_int 128 else W8.zero.

lemma npad_bnd r : 0 <= r < 128 => r + 17 <= 128 * npad r /\ (npad r = 1 \/ npad r = 2).
proof. by rewrite /npad /#. qed.

lemma len_words (x : int) :
  0 <= x < 18446744073709551616 =>
  to_uint (u_shl (W64.of_int x) (W64.of_int 3)) = (8 * x) %% 18446744073709551616 /\
  to_uint (u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int x) (W64.of_int 61))) = (8 * x) %/ 18446744073709551616.
proof.
move=> hx; split; first by rewrite shl_of // W64.of_uintK /=; smt().
have ->: u_shl W64.zero (W64.of_int 3) = W64.zero by rewrite (shl_of 0 3).
rewrite /u_or W64.or0w shr_of // to_uint_small /=; smt().
qed.

op fr3 (m0 m : global_mem_t) (p n q l r k : int) =
  forall x, !(p <= x < p + n) => !(q <= x < q + l) => !(r <= x < r + k) => m.[x] = m0.[x].

op [opaque] fgeo (s o z n : int) =
  s + 216 <= 18446744073709551616 /\ o + 64 <= 18446744073709551616 /\ n <= z < 18446744073709551616 /\
  disjN s 216 o 64 /\ disjN pK 648 s 216 /\ disjN (z - n) n pK 648 /\ disjN (z - n) n s 216 /\ disjN (z - n) n o 64.

lemma final_h0 (_s _o _sp : W64.t) (_L : W8.t list) (_m : global_mem_t) :
  size _L < 18446744073709551616 => fgeo (to_uint _s) (to_uint _o) (to_uint _sp) 352 => sha_st _m (to_uint _s) _L =>
  hoare [ USha512.f_sha512_final :
    v_st = _s /\ v_out = _o /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA512 _L /\
    fr3 _m Glob.mem (to_uint _s) 216 (to_uint _o) 64 (to_uint _sp - 352) 352 /\
    UStack.v_sp = _sp /\ UGhost.safe ].
proof.
move=> hL; rewrite /fgeo => [# hs1 ho1 hp0 hp1 d1 d2 d3 d4 d5] hst; have hL0 := size_ge0 _L.
proc.
pose q := size _L %/ 128; pose r := size _L %% 128; pose B := to_uint _sp - 336.
have hr: 0 <= r < 128 by smt().
have h8: 0 <= 8 * size _L < 18446744073709551616 * 18446744073709551616 by rewrite /= ; smt().
have hB: forall x, 0 <= x < 336 => to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 352)) 16) (W64.of_int x)) = B + x.
+ by move=> x hx; rewrite loc8x 1..4:/# /B; ring.
have [#] hk hss e1 e2 e3 : ktab _m /\ sst _m (to_uint _s) _L /\ loadW32 _m (to_uint _s + 192) = W32.of_int r /\
     loadW64 _m (to_uint _s + 200) = W64.of_int (size _L) /\ loadW64 _m (to_uint _s + 208) = W64.zero.
+ by move: hst; rewrite /sha_st.
have a1 := fldo _s 64 _ _; 1,2: smt(). have a2 := fldo _s 192 _ _; 1,2: smt().
have a3 := fldo _s 200 _ _; 1,2: smt(). have a4 := fldo _s 208 _ _; 1,2: smt().
have eB: to_uint (u_frame (u_sub _sp (W64.of_int 352)) 16) = B by rewrite frame_o 1,2:/# /B; ring.
have hbuf: forall m, frameN _m m B 256 => forall j, 0 <= j < r => m.[to_uint _s + 64 + j] = pbuf _L j.
+ move=> m hf j hj; rewrite hf; first by move: d4; rewrite /disjN /B /#.
  by move: hss; rewrite /sst /pbuf => [[_ h2]]; rewrite h2 1:/# /= ifT /#.
(* the message bytes, the bit 1 and the zero bytes *)
seq 17 : (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
          v_bitlen_lo = u_shl (W64.of_int (size _L)) (W64.of_int 3) /\
          v_bitlen_hi = u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int (size _L)) (W64.of_int 61)) /\
          to_uint v_total_pad_len = 128 * npad r /\
          (forall j, 0 <= j < 256 => Glob.mem.[B + j] = pbuf _L j) /\ frameN _m Glob.mem B 256).
+ seq 12 : (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
          v_bitlen_lo = u_shl (W64.of_int (size _L)) (W64.of_int 3) /\
          v_bitlen_hi = u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int (size _L)) (W64.of_int 61)) /\
          to_uint v_total_pad_len = 128 /\ to_uint v_rem = r /\
          (forall j, 0 <= j < 256 => Glob.mem.[B + j] = if j < r then pbuf _L j else W8.zero) /\ frameN _m Glob.mem B 256).
  + while (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
          v_bitlen_lo = u_shl (W64.of_int (size _L)) (W64.of_int 3) /\
          v_bitlen_hi = u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int (size _L)) (W64.of_int 61)) /\
          to_uint v_total_pad_len = 128 /\ to_uint v_rem = r /\ to_uint v_i <= r /\
          (forall j, 0 <= j < 256 => Glob.mem.[B + j] = if j < to_uint v_i then pbuf _L j else W8.zero) /\
          frameN _m Glob.mem B 256).
    + auto => /> &hr hs ht hrm hi hm fr hlt; have h0 := W64.to_uint_cmp v_i{hr}.
      have hi': to_uint v_i{hr} < r by move: hlt; rewrite ltv; smt().
      have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
      rewrite ei !addr8 ?a1 ?eB 1,2:/# trunc_zext8 /loadW8 (hbuf _ fr) 1:/#.
      split; first by smt().
      split; first by smt().
      split; last by apply frameN_store8 => //; smt().
      by move=> j hj0 hj; rewrite storeW8E get_setE; smt().
    auto => /> &hr hs; rewrite a2 a3 a4 eB.
    have hz: forall x, (u_zero _m B 256).[x] = if B <= x < B + 256 then W8.zero else _m.[x] by move=> x; rewrite zero_get.
    have fz: frameN _m (u_zero _m B 256) B 256 by move=> x hx; rewrite hz ifF.
    have -> : loadW32 (u_zero _m B 256) (to_uint _s + 192) = W32.of_int r.
    + by rewrite -e1; apply ld32_ext => x hx; rewrite fz //; move: d4; rewrite /disjN /B /#.
    have -> : loadW64 (u_zero _m B 256) (to_uint _s + 200) = W64.of_int (size _L).
    + by rewrite -e2; apply loadW64_ext => x hx; rewrite fz //; move: d4; rewrite /disjN /B /#.
    have -> : loadW64 (u_zero _m B 256) (to_uint _s + 208) = W64.zero.
    + by rewrite -e3; apply loadW64_ext => x hx; rewrite fz //; move: d4; rewrite /disjN /B /#.
    have er: to_uint (u_zext32 (W32.of_int r)) = r by rewrite /u_zext32 W32.of_uintK /= to_uint_small; smt().
    rewrite er /=; split.
    + split; first by smt().
      by split => // j hj0 hj; rewrite hz ifT 1:/# ifF 1:/#.
    move=> mem safe i hn _ hi hm fr j hj0 hj.
    by rewrite hm //; have -> : to_uint i = r by move: hn; rewrite ltv ?er; smt().
  while (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
          v_bitlen_lo = u_shl (W64.of_int (size _L)) (W64.of_int 3) /\
          v_bitlen_hi = u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int (size _L)) (W64.of_int 61)) /\
         to_uint v_total_pad_len = 128 * npad r /\ r + 1 <= to_uint v_i <= 128 * npad r - 16 /\
         (forall j, 0 <= j < 256 => Glob.mem.[B + j] = pbuf _L j) /\ frameN _m Glob.mem B 256); last first.
  + auto => /> &hr hs ht hrm hm fr; have hn := npad_bnd r hr.
    have h0 := W64.to_uint_cmp v_rem{hr}.
    have e1': to_uint (u_add v_rem{hr} W64.one) = r + 1 by rewrite uaddc //; smt().
    rewrite addr8 eB hrm 1:/# trunc8_of e1' gec 1,2:/# hrm.
    have hm': forall j, 0 <= j < 256 => (storeW8 Glob.mem{hr} (B + r) (W8.of_int 128)).[B + j] = pbuf _L j.
    + move=> j hj; rewrite storeW8E get_setE; case: (j = r) => [-> | hne]; first by rewrite /pbuf /= ifF.
      by rewrite ifF 1:/# hm // /pbuf /=; smt().
    have fr': frameN _m (storeW8 Glob.mem{hr} (B + r) (W8.of_int 128)) B 256 by apply frameN_store8 => //; smt().
    split => hc.
    + have -> /= : npad r = 2 by rewrite /npad ifF 1:/#.
      by split; [smt() | split; [smt() | split; [move=> j hj0 hj; apply hm' | apply fr']]].
    have -> /= : npad r = 1 by rewrite /npad ifT 1:/#.
    by split; [smt() | split; [apply ht | split; [smt() | split; [move=> j hj0 hj; apply hm' | apply fr']]]].
  auto => /> &hr hs ht hi0 hi hm fr hlt; have hn := npad_bnd r hr.
  have h0 := W64.to_uint_cmp v_i{hr}.
  have es: to_uint (u_sub v_total_pad_len{hr} (W64.of_int 16)) = 128 * npad r - 16 by rewrite subc /#.
  have hi': to_uint v_i{hr} < 128 * npad r - 16 by move: hlt; rewrite ltv ?es /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  rewrite ei addr8 eB 1:/# trunc8_of; split; first by smt().
  split; first by smt().
  split; last by apply frameN_store8 => //; smt().
  move=> j hj0 hj; rewrite storeW8E get_setE; case: (j = to_uint v_i{hr}) => [-> | hne]; last by rewrite ifF 1:/# hm.
  by rewrite /pbuf /=; smt().
(* the length *)
seq 4 : (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
          v_bitlen_lo = u_shl (W64.of_int (size _L)) (W64.of_int 3) /\
          v_bitlen_hi = u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int (size _L)) (W64.of_int 61)) /\
         to_uint v_total_pad_len = 128 * npad r /\
         (forall j, 0 <= j < 128 * npad r => Glob.mem.[B + j] = nth W8.zero (pad _L) (128 * q + j)) /\
         frameN _m Glob.mem B 256).
+ exists* Glob.mem, v_total_pad_len; elim* => m0 T.
  case @[ambient]: (to_uint T = 128 * npad r) => hT; last by exfalso => /#.
  have hn := npad_bnd r hr; have [l1 l2] := len_words (size _L) _; first by smt().
  pose lo := u_shl (W64.of_int (size _L)) (W64.of_int 3).
  pose hi := u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int (size _L)) (W64.of_int 61)).
  have b1: to_uint (u_sub T (W64.of_int 16)) = 128 * npad r - 16 by rewrite subc /#.
  have b2: to_uint (u_sub T (W64.of_int 8)) = 128 * npad r - 8 by rewrite subc /#.
  have c1: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 352)) 16) (u_sub T (W64.of_int 16))) = B + 128 * npad r - 16.
  + by have := hB (128 * npad r - 16) _; [smt() | rewrite -b1 W64.to_uintK b1 => ->; ring].
  have c2: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 352)) 16) (u_sub T (W64.of_int 8))) = B + 128 * npad r - 8.
  + by have := hB (128 * npad r - 8) _; [smt() | rewrite -b2 W64.to_uintK b2 => ->; ring].
  seq 2 : (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
          v_bitlen_lo = u_shl (W64.of_int (size _L)) (W64.of_int 3) /\
          v_bitlen_hi = u_or (u_shl W64.zero (W64.of_int 3)) (u_shr (W64.of_int (size _L)) (W64.of_int 61)) /\
           v_total_pad_len = T /\ put m0 Glob.mem (B + 128 * npad r - 16) (be_bytes 8 (to_uint hi)) /\
           (forall j, 0 <= j < 256 => m0.[B + j] = pbuf _L j) /\ frameN _m m0 B 256).
  + call (store64_be_h (u_lea8 (u_frame (u_sub _sp (W64.of_int 352)) 16) (u_sub T (W64.of_int 16))) hi m0).
    auto => /> &hr hs _ hm fr; rewrite b1 c1; split; first by smt().
    by move=> _ _ _ _ mem safe hp _.
  exists* Glob.mem; elim* => m1.
  call (store64_be_h (u_lea8 (u_frame (u_sub _sp (W64.of_int 352)) 16) (u_sub T (W64.of_int 8))) lo m1).
  auto => /> &hr hs hp hm fr; rewrite b2 c2; split; first by smt().
  move=> _ _ _ _ mem safe hp2 _; split; last first.
  + by move=> x hx; rewrite hp2 hp !size_be // !ifF 1,2:/# fr.
  move=> j hj0 hj; have /= := nth_pad _L j; rewrite -/q -/r hj0 hj /= => eP.
  case: (j < 128 * npad r - 16) => hj1.
  + have -> : nth W8.zero (pad _L) (128 * q + j) = pbuf _L j by rewrite eP /pbuf /= -/q -/r hj1.
    by rewrite hp2 hp !size_be // !ifF 1,2:/# hm /#.
  have {eP} -> : nth W8.zero (pad _L) (128 * q + j) = nth W8.zero (be_bytes 16 (8 * size _L)) (j - (128 * npad r - 16)).
  + by rewrite eP ifF 1:/# ifF 1:/# ifF.
  rewrite (be16 _ _ h8) 1:/# hp2 hp !size_be //; case: (j < 128 * npad r - 8) => hj2.
  + by rewrite ifF 1:/# ifT 1:/# ifT 1:/# l2; congr; ring.
  by rewrite ifT 1:/# ifF 1:/# l1; congr; ring.
(* the last blocks *)
have hvs: forall m, frameN _m m B 256 => hv_at m (to_uint _s) = hblocks _L q.
+ move=> m hf; have <- : hv_at _m (to_uint _s) = hblocks _L q by move: hss; rewrite /sst => [[h _]].
  by apply hv_ext => x hx; apply hf; move: d4; rewrite /disjN /B /#.
have hks: forall m, (forall x, pK <= x < pK + 640 => m.[x] = _m.[x]) => ktab m by move=> m h; apply (ktab_ext _m).
have hK1: forall m, frameN _m m B 256 => ktab m.
+ by move=> m hf; apply hks => x hx; apply hf; move: d3; rewrite /disjN /B /#.
seq 3 : (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
         fr2 _m Glob.mem B 256 (to_uint _s) 64 /\ hv_bytes (hv_at Glob.mem (to_uint _s)) = SHA512 _L).
+ exists* Glob.mem; elim* => m0.
  have dB: disjN B 256 (to_uint _s) 64 /\ disjN B 256 pK 640 by move: d3 d4; rewrite /disjN /B; smt().
  have dK: disjN pK 640 (to_uint _s) 64 by move: d2; rewrite /disjN; smt().
  have mbE: forall m m', frameN m m' (to_uint _s) 64 => forall o, 0 <= o <= 128 => forall t, 0 <= t < 16 =>
              mblk m' (B + o) t = be_word (mkseq (fun k => m.[B + (o + 8 * t + k)]) 8).
  + move=> m m' hf o ho t ht; rewrite /mblk; congr; apply eq_in_mkseq => k hk0 /=.
    by rewrite /bat /loadW8 hf; [move: dB; rewrite /disjN /# | congr; ring].
  seq 2 : (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
           to_uint v_total_pad_len = 128 * npad r /\
           (forall j, 0 <= j < 128 * npad r => m0.[B + j] = nth W8.zero (pad _L) (128 * q + j)) /\ frameN _m m0 B 256 /\
           hvis Glob.mem (to_uint _s) (compress (hblocks _L q) (mblk m0 B)) /\ frameN m0 Glob.mem (to_uint _s) 64).
  + call (compress_h _s (u_lea8 (u_frame (u_sub _sp (W64.of_int 352)) 16) W64.zero) (u_sub _sp (W64.of_int 352)) m0).
    by auto => /> &hr hs ht hP hf; rewrite lea80 eB hvs // (hK1 _ hf) /=; smt().
  if; last first.
  + auto => /> &hr hs ht hP hf hh fr hge; have hn : npad r = 1 by move: hge; rewrite gec ?ht; smt(npad_bnd).
    split; first by move=> x hx1 hx2; rewrite fr // hf.
    rewrite (pad_blocks _L (fun j => m0.[B + j]) (hv_at Glob.mem{hr} (to_uint _s)) (hv_at Glob.mem{hr} (to_uint _s))) //=.
    + move: hh; rewrite /hvis => ->; apply compress_ext => t ht'.
      by have := mbE m0 m0 _ 0 _ t ht'.
    by rewrite hn.
  exists* Glob.mem; elim* => m1.
  call (compress_h _s (u_lea8 (u_frame (u_sub _sp (W64.of_int 352)) 16) (W64.of_int 128)) (u_sub _sp (W64.of_int 352)) m1).
  auto => /> &hr hs ht hP hf hh fr hge; have hn : npad r = 2 by move: hge; rewrite gec ?ht; smt(npad_bnd).
  rewrite hB //; split.
  + split; first by apply (ktab_ext _ _ _ (hK1 _ hf)) => x hx; apply fr; move: dK; rewrite /disjN /#.
    by smt().
  move=> _ _ _ mem safe hh2 fr2 _; split; first by move=> x hx1 hx2; rewrite fr2 // fr // hf.
  rewrite (pad_blocks _L (fun j => m0.[B + j]) (hv_at m1 (to_uint _s)) (hv_at mem (to_uint _s))) //=.
  + move: hh; rewrite /hvis => ->; apply compress_ext => t ht'.
    by have := mbE m0 m0 _ 0 _ t ht'.
  rewrite hn /=; move: hh2; rewrite /hvis => ->; apply compress_ext => t ht'.
  by have := mbE m0 m1 fr 128 _ t ht'.
exists* Glob.mem; elim* => m3.
wp; while (v_st = _s /\ v_out = _o /\ v_fp = u_sub _sp (W64.of_int 352) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
       to_uint v_i <= 8 /\
       (forall x, Glob.mem.[x] = if to_uint _o <= x < to_uint _o + 8 * to_uint v_i
                                 then nth W8.zero (hv_bytes (hv_at m3 (to_uint _s))) (x - to_uint _o) else m3.[x])).
+ wp; exists* Glob.mem, v_i; elim* => m4 i.
  call (store64_be_h (u_lea8 _o (u_mul (W64.of_int 8) i)) (hvn (hv_at m3 (to_uint _s)) (to_uint i)) m4).
  auto => /> &hr hs hi hm hlt; have h0 := W64.to_uint_cmp i.
  have hi': to_uint i < 8 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  have [l3 [l4 l5]] := lea_bytes _o i 8 8 _ _ _; 1..3: smt().
  rewrite l4 l5 ei; split.
  + split; last by smt().
    have -> : u_addr64 _s i = to_uint _s + 8 * to_uint i by rewrite -{1}(W64.to_uintK i) addr64i 1,2:/#.
    rewrite -hvn_at 1:/#; apply loadW64_ext => x hx.
    by rewrite hm ifF //; move: d1; rewrite /disjN /#.
  move=> _ _ _ _ _ _ mem safe hp _; split; first by smt().
  move=> x; rewrite hp size_be // hm.
  case: (to_uint _o + 8 * to_uint i <= x < to_uint _o + 8 * to_uint i + 8) => hx.
  + by rewrite ifT 1:/# -(nth_hvb _ _ _ _) 1,2:/#; congr; ring.
  by smt().
auto => /> &hr hs fr hd; split; first by smt().
move=> mem safe i hn _ hi hm; have e8: to_uint i = 8 by move: hn; rewrite ltc //; smt().
split.
+ rewrite -hd; apply (eq_from_nth W8.zero); first by rewrite size_mkseq size_hvb.
  by move=> j; rewrite size_mkseq => hj; rewrite nth_mkseq 1:/# /bat /loadW8 hm e8 ifT 1:/#; congr; ring.
split; last by rewrite /u_add /u_sub; ring.
by move=> x hx1 hx2 hx3; rewrite hm e8 ifF 1:/# fr //; smt().
qed.

lemma final_ll : islossless USha512.f_sha512_final.
proof.
have st: forall (t : W64.t) (n : int), 0 <= n < 9223372036854775807 => to_uint t <= n => u_lt t (W64.of_int n) =>
           to_uint (u_add t W64.one) <= n /\ n - to_uint (u_add t W64.one) < n - to_uint t.
+ by move=> t n hn ht hlt; have := step_ok t n hn _ hlt; smt(W64.to_uint_cmp).
have sv: forall (t n : W64.t), to_uint n < 9223372036854775807 => to_uint t <= to_uint n => u_lt t n =>
           to_uint (u_add t W64.one) <= to_uint n /\ to_uint n - to_uint (u_add t W64.one) < to_uint n - to_uint t.
+ by move=> t n hn ht hlt; have := st t (to_uint n); rewrite W64.to_uintK; smt(W64.to_uint_cmp).
have en: forall (t n : W64.t), to_uint n < 9223372036854775807 => to_uint t < 9223372036854775807 =>
           to_uint n - to_uint t <= 0 => ! u_lt t n.
+ by move=> t n hn ht h; rewrite ltv; smt().
proc; wp; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ by move=> z; wp; call store64_be_ll; auto => /> &hr hi hlt; apply st.
seq 23 : true => //.
+ seq 17 : true => //; last by auto; call compress_ll; auto; call store64_be_ll; auto; call store64_be_ll; auto.
  while (16 <= to_uint v_total_pad_len <= 256 /\ to_uint v_i < 4294967297)
        (to_uint (u_sub v_total_pad_len (W64.of_int 16)) - to_uint v_i).
  + move=> z; auto => /> &hr h1 h2 hi hlt; have h0 := W64.to_uint_cmp v_i{hr}.
    have e : to_uint (u_sub v_total_pad_len{hr} (W64.of_int 16)) = to_uint v_total_pad_len{hr} - 16 by rewrite subc.
    have hi': to_uint v_i{hr} < to_uint v_total_pad_len{hr} - 16 by move: hlt; rewrite ltv ?e /#.
    by rewrite uaddc // /#.
  wp; while (to_uint v_i <= to_uint v_rem /\ to_uint v_rem < 4294967296) (to_uint v_rem - to_uint v_i).
  + by move=> z; auto => /> &hr hi hr hlt; apply sv => //; smt().
  auto => /> &hr; pose R := u_zext32 _; have hR: 0 <= to_uint R < 4294967296.
  + rewrite /R /u_zext32; pose w := loadW32 _ _; have /= hw := W32.to_uint_cmp w.
    by rewrite to_uint_small /#.
  split; first by smt().
  have e1: to_uint (u_sub (W64.of_int 256) (W64.of_int 16)) = 240 by rewrite usubv !to_uint_small.
  have e2: to_uint (u_sub (W64.of_int 128) (W64.of_int 16)) = 112 by rewrite usubv !to_uint_small.
  have e3: to_uint (u_add R W64.one) = to_uint R + 1 by rewrite uaddc //; smt().
  move=> i; split; first by move=> h1 h2 h3; apply en; smt().
  by move=> _ _ _; rewrite e1 e2 e3; split => _; (split; first by smt()); move=> t h1 h2; apply en; rewrite ?e1 ?e2; smt().
seq 1 : true => //; first by if => //; call compress_ll; auto.
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

phoare final_ph (_s _o _sp : W64.t) (_L : W8.t list) (_m : global_mem_t) :
  [ USha512.f_sha512_final :
    v_st = _s /\ v_out = _o /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\
    size _L < 18446744073709551616 /\ fgeo (to_uint _s) (to_uint _o) (to_uint _sp) 352 /\ sha_st _m (to_uint _s) _L
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA512 _L /\
    fr3 _m Glob.mem (to_uint _s) 216 (to_uint _o) 64 (to_uint _sp - 352) 352 /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
case @[ambient]: (size _L < 18446744073709551616 /\ fgeo (to_uint _s) (to_uint _o) (to_uint _sp) 352 /\ sha_st _m (to_uint _s) _L).
+ by move=> [h1 [h2 h3]]; conseq final_ll (final_h0 _s _o _sp _L _m h1 h2 h3).
by move=> h; exfalso => /#.
qed.

(* ------------------------------------------------------------------------- *)
(* sha512, sha512_oneshot                                                     *)

lemma pad_hblocks M : hblocks (pad M) (size M %/ 128) = hblocks M (size M %/ 128).
proof.
have h0 := size_ge0 M; have hz := size_pad M; have hn := npad_bnd (size M %% 128) _; first by smt().
apply hblocks_ext; [smt() | smt() | smt() | move=> j hj].
by rewrite /pad -catA nth_cat ifT /#.
qed.

op [opaque] ogeo (o d z n k : int) =
  0 <= n < 2305843009213693952 /\ o + 64 <= 18446744073709551616 /\ d + n <= 18446744073709551616 /\
  k <= z < 18446744073709551616 /\ pK + 648 <= 18446744073709551616 /\
  disjN (z - k) k pK 648 /\ disjN (z - k) k d n /\ disjN (z - k) k o 64 /\ disjN pK 648 d n.

lemma sha512_h0 (_o _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  ogeo (to_uint _o) (to_uint _d) (to_uint _sp) _n 576 =>
  hoare [ USha512.f_sha512 :
    v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA512 (mbytes _m (to_uint _d) _n) /\
    fr3 _m Glob.mem pK 648 (to_uint _o) 64 (to_uint _sp - 576) 576 /\
    UStack.v_sp = _sp /\ UGhost.safe ].
proof.
rewrite /ogeo => [# hn0 hn ho hd hp0 hp1 hk d1 d2 d3 d4].
proc.
pose L := mbytes _m (to_uint _d) _n; have hL : size L = _n by rewrite size_mkseq /#.
pose q := _n %/ 128; pose r := _n %% 128; pose S := to_uint _sp - 552; pose B := to_uint _sp - 312.
have hr: 0 <= r < 128 by smt().
have hnp := npad_bnd r hr.
have ex: forall (T j0 : W64.t), to_uint T = 128 * npad r - 16 => ! u_lt j0 T => to_uint j0 <= 128 * npad r - 16 =>
           to_uint j0 = 128 * npad r - 16.
+ by move=> T j0 hT hj hj2; move: hj; rewrite ltv ?hT /#.
have e2: to_uint (u_sub (W64.of_int 256) (W64.of_int 16)) = 240 by rewrite usubv !to_uint_small.
have e3: to_uint (u_sub (W64.of_int 128) (W64.of_int 16)) = 112 by rewrite usubv !to_uint_small.
have eS: to_uint (u_frame (u_sub _sp (W64.of_int 576)) 24) = S by rewrite frame_o 1,2:/# /S; ring.
have eB: to_uint (u_frame (u_sub _sp (W64.of_int 576)) 264) = B by rewrite frame_o 1,2:/# /B; ring.
have hB: forall x, 0 <= x < 312 => to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 576)) 264) (W64.of_int x)) = B + x.
+ by move=> x hx; rewrite loc8x 1..4:/# /B; ring.
have eM: forall m, fr2 _m m pK 648 (to_uint _sp - 576) 576 =>
           forall x, 0 <= x < _n => m.[to_uint _d + x] = nth W8.zero L x.
+ move=> m hf x hx; rewrite hf; 1: (by move: d4; rewrite /disjN /#); first by move: d2; rewrite /disjN /#.
  by rewrite nth_mkseq.
have e_n: to_uint (W64.of_int _n) = _n by rewrite to_uint_small /#.
have e_q: to_uint (u_div (W64.of_int _n) (W64.of_int 128)) = q by rewrite /u_div e_n !to_uint_small //; smt().
(* writes to the pad buffer *)
have hW: forall m m', frameN m m' B 256 =>
           fr2 _m m pK 648 (to_uint _sp - 576) 576 => ktab m => hvis m S (hblocks L q) =>
           fr2 _m m' pK 648 (to_uint _sp - 576) 576 /\ ktab m' /\ hvis m' S (hblocks L q).
+ move=> m m' hw fr hk0; rewrite /hvis => hh; split; first by move=> x hx1 hx2; rewrite hw 1:/# fr.
  split; first by apply (ktab_ext _ _ _ hk0) => x hx; apply hw; move: d1; rewrite /disjN /B /#.
  by rewrite -hh; apply hv_ext => x hx; apply hw => /#.
have fW: forall m x v, B <= x < B + 256 => frameN m (storeW8 m x v) B 256.
+ by move=> m x v hx y hy; rewrite storeW8E get_setE ifF 1:/#.
(* the initial hash value *)
seq 12 : (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L 0)).
+ call (init_h (u_frame (u_sub _sp (W64.of_int 576)) 24) (u_zero (u_zero _m S 216) B 256)); auto => /> &hr hs; rewrite eS eB.
  split; first by move: d1; rewrite /disjN /S; smt().
  move=> _ _ _ _ mem safe hst fr _; split.
  + move=> x hx1 hx2; rewrite fr //; first by rewrite /S /#.
    by rewrite !zero_get // !ifF 1,2:/#.
  move: hst; rewrite /sha_st /sst /hvis => [# hk1 h1 _ _ _ _]; split; first by apply hk1.
  by rewrite h1 !hblocks0.
(* the full blocks of the message *)
seq 3 : (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L q) /\ to_uint v_nblocks = q).
+ while (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L (to_uint v_i)) /\ to_uint v_nblocks = q /\
         to_uint v_i <= q); last first.
  + auto => /> &hr hs fr hk0 hh; rewrite e_q /=; split; first by smt().
    move=> mem safe i hn' _ _ _ hh' hi; have <- // : to_uint i = q by move: hn'; rewrite ltv ?e_q; smt(W64.to_uint_cmp).
  wp; exists* Glob.mem, v_i; elim* => m1 i.
  call (compress_h (u_frame (u_sub _sp (W64.of_int 576)) 24) (u_lea8 _d (u_mul (W64.of_int 128) i)) (u_sub _sp (W64.of_int 576)) m1).
  auto => /> &hr hs fr hk0 hh hnb hi hlt; have h0 := W64.to_uint_cmp i.
  have hi': to_uint i < q by move: hlt; rewrite ltv; smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  have [l3 [l4 l5]] := lea_bytes _d i 128 q _ _ _; 1..3: smt().
  rewrite l4 l5 eS e_n ei; split; first by smt().
  move=> _ _ _ _ mem safe hh2 fr2 _; split; first by move=> x hx1 hx2; rewrite fr2 ?fr //; smt().
  split; first by apply (ktab_ext _ _ _ hk0) => x hx; apply fr2; move: d1; rewrite /disjN /S /#.
  split; last by smt().
  move: hh hh2; rewrite /hvis => -> ->; rewrite hblocksS 1:/#; apply compress_ext.
  by apply mblk_msg; [smt() | smt() | move=> j hj; rewrite (_ : to_uint _d + 128 * to_uint i + j = to_uint _d + (128 * to_uint i + j)) 1:#ring eM //; smt()].
(* the message bytes, the bit 1 and the zero bytes *)
seq 11 : (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L q) /\
          to_uint v_bitlen_lo = 8 * _n /\ to_uint v_bitlen_hi = 0 /\ to_uint v_total_pad_len = 128 * npad r /\
          forall j, 0 <= j < 128 * npad r - 16 => Glob.mem.[B + j] = pbuf L j).
+ seq 3 : (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L q) /\ to_uint v_rem = r /\
           forall j, 0 <= j < r => Glob.mem.[B + j] = pbuf L j).
  + while (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L q) /\ to_uint v_rem = r /\
           to_uint v_nblocks = q /\ to_uint v_j <= r /\
           forall j, 0 <= j < to_uint v_j => Glob.mem.[B + j] = pbuf L j).
    + auto => /> &hr hs fr hk0 hh hrm hnb hj hm hlt; have h0 := W64.to_uint_cmp v_j{hr}.
      have hj': to_uint v_j{hr} < r by move: hlt; rewrite ltv; smt().
      have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
      have e8: to_uint (u_mul (W64.of_int 128) v_nblocks{hr}) = 128 * q by rewrite mulc ?hnb //; smt().
      have ea: to_uint (u_add (u_mul (W64.of_int 128) v_nblocks{hr}) v_j{hr}) = 128 * q + to_uint v_j{hr}.
      + by rewrite uaddv e8 //; smt().
      rewrite ej !addr8 ?ea ?eB 1,2:/# e_n trunc_zext8 /loadW8 (eM _ fr) 1:/#.
      split; first by smt().
      split; first by move=> x hx1 hx2; rewrite storeW8E get_setE ifF 1:/# fr.
      split; first by apply (ktab_ext _ _ _ hk0) => x hx; rewrite storeW8E get_setE ifF //; move: d1; rewrite /disjN /B /#.
      split; first by move: hh; rewrite /hvis => <-; apply hv_ext => x hx; rewrite storeW8E get_setE ifF /#.
      split; first by rewrite -ltzE.
      move=> j hj0 hj1; rewrite storeW8E get_setE; case: (j = to_uint v_j{hr}) => [-> | hne].
      + by rewrite /= /pbuf /= hL -/q -/r hj'.
      by rewrite ifF 1:/# hm /#.
    auto => /> &hr hs fr hk0 hh hnb.
    have e8: to_uint (u_mul (W64.of_int 128) v_nblocks{hr}) = 128 * q by rewrite mulc ?hnb //; smt().
    have er: to_uint (u_sub (W64.of_int _n) (u_mul (W64.of_int 128) v_nblocks{hr})) = r by rewrite usubv e_n e8 /#.
    rewrite er /=; split; first by smt().
    move=> mem safe i hn' _ _ _ _ hi hm j hj0 hj; apply hm; split => // _.
    by have -> // : to_uint i = r by move: hn'; rewrite ltv ?er; smt(W64.to_uint_cmp).
  while (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L q) /\
         to_uint v_bitlen_lo = 8 * _n /\ to_uint v_bitlen_hi = 0 /\ to_uint v_total_pad_len = 128 * npad r /\
         r + 1 <= to_uint v_j <= 128 * npad r - 16 /\
         forall j, 0 <= j < to_uint v_j => Glob.mem.[B + j] = pbuf L j).
  + auto => /> &hr hs fr hk0 hh l1 l2 ht hj0 hj hm hlt; have h0 := W64.to_uint_cmp v_j{hr}.
    have es: to_uint (u_sub v_total_pad_len{hr} (W64.of_int 16)) = 128 * npad r - 16 by rewrite subc /#.
    have hj': to_uint v_j{hr} < 128 * npad r - 16 by move: hlt; rewrite ltv ?es /#.
    have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
    rewrite ej !addr8 ?eB 1:/# trunc8_of.
    have [#] w1 w2 w3 := hW _ _ (fW Glob.mem{hr} (B + to_uint v_j{hr}) (W8.of_int 0) _) fr hk0 hh; first by smt().
    rewrite w1 w2 w3 /=; split; first by smt().
    split; first by smt().
    move=> j hj1 hj2; rewrite storeW8E get_setE; case: (j = to_uint v_j{hr}) => [-> | hne]; last by rewrite ifF 1:/# hm /#.
    by rewrite /= /pbuf /= hL -/q -/r ifF 1:/# ifF 1:/#.
  auto => /> &hr hs fr hk0 hh hrm hm; have h0 := W64.to_uint_cmp v_rem{hr}.
  have e1: to_uint (u_add v_rem{hr} W64.one) = r + 1 by rewrite uaddc //; smt().
  have l1: to_uint (u_shl (W64.of_int _n) (W64.of_int 3)) = 8 * _n by have [-> _] := len_words _n _; smt().
  rewrite addr8 eB hrm 1:/# trunc8_of e1 l1 gec 1,2:/# ltc 1,2:/# hrm.
  have [#] w1 w2 w3 := hW _ _ (fW Glob.mem{hr} (B + r) (W8.of_int 128) _) fr hk0 hh; first by smt().
  have hm': forall j, 0 <= j < r + 1 => (storeW8 Glob.mem{hr} (B + r) (W8.of_int 128)).[B + j] = pbuf L j.
  + move=> j hj; rewrite storeW8E get_setE; case: (j = r) => [-> | hne]; last by rewrite ifF 1:/# hm /#.
    by rewrite /= /pbuf /= hL -/q -/r.
  rewrite w1 w2 w3 /=.
  split => hc; split => hc2; 1,4: smt().
  + have en: npad r = 1 by rewrite /npad hc.
    rewrite en /=; split; first by split; [smt() | split; [smt() | move=> j hj1 hj2; apply hm']].
    by move=> mem safe j0 hn' _ _ _ _ _ hj hm2 j hj1 hj2; apply hm2; rewrite (ex _ _ _ hn') ?e3 en.
  have en: npad r = 2 by rewrite /npad hc.
  rewrite en /=; split; first by split; [smt() | split; [smt() | move=> j hj1 hj2; apply hm']].
  by move=> mem safe j0 hn' _ _ _ _ _ hj hm2 j hj1 hj2; apply hm2; rewrite (ex _ _ _ hn') ?e2 en.
(* the length *)
seq 4 : (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks L q) /\ to_uint v_total_pad_len = 128 * npad r /\
         forall j, 0 <= j < 128 * npad r => Glob.mem.[B + j] = nth W8.zero (pad L) (128 * q + j)).
+ exists* Glob.mem, v_total_pad_len, v_bitlen_lo, v_bitlen_hi; elim* => m0 T lo hi.
  case @[ambient]: (to_uint T = 128 * npad r /\ to_uint lo = 8 * _n /\ to_uint hi = 0) => hT; last by exfalso => /#.
  move: hT => [hT [l1 l2]].
  have b1: to_uint (u_sub T (W64.of_int 16)) = 128 * npad r - 16 by rewrite subc /#.
  have b2: to_uint (u_sub T (W64.of_int 8)) = 128 * npad r - 8 by rewrite subc /#.
  have c1: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 576)) 264) (u_sub T (W64.of_int 16))) = B + 128 * npad r - 16.
  + by have := hB (128 * npad r - 16) _; [smt() | rewrite -b1 W64.to_uintK b1 => ->; ring].
  have c2: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 576)) 264) (u_sub T (W64.of_int 8))) = B + 128 * npad r - 8.
  + by have := hB (128 * npad r - 8) _; [smt() | rewrite -b2 W64.to_uintK b2 => ->; ring].
  seq 2 : (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ v_total_pad_len = T /\ v_bitlen_lo = lo /\
           put m0 Glob.mem (B + 128 * npad r - 16) (be_bytes 8 (to_uint hi)) /\
           fr2 _m m0 pK 648 (to_uint _sp - 576) 576 /\ ktab m0 /\ hvis m0 S (hblocks L q) /\
           (forall j, 0 <= j < 128 * npad r - 16 => m0.[B + j] = pbuf L j)).
  + call (store64_be_h (u_lea8 (u_frame (u_sub _sp (W64.of_int 576)) 264) (u_sub T (W64.of_int 16))) hi m0).
    auto => /> &hr hs fr hk0 hh _ _ _ hm; rewrite b1 c1; split; first by smt().
    by move=> _ _ _ mem safe hp _.
  exists* Glob.mem; elim* => m1.
  call (store64_be_h (u_lea8 (u_frame (u_sub _sp (W64.of_int 576)) 264) (u_sub T (W64.of_int 8))) lo m1).
  auto => /> &hr hs hp fr hk0 hh hm; rewrite b2 c2; split; first by smt().
  move=> _ _ _ mem safe hp2 _.
  have hf: frameN m0 mem B 256 by move=> x hx; rewrite hp2 hp !size_be // !ifF 1,2:/#.
  have [#] w1 w2 w3 := hW _ _ hf fr hk0 hh; rewrite w1 w2 w3 /=.
  move=> j hj0 hj; have /= := nth_pad L j; rewrite hL -/q -/r hj0 hj /= => eP.
  case: (j < 128 * npad r - 16) => hj1.
  + have -> : nth W8.zero (pad L) (128 * q + j) = pbuf L j by rewrite eP /pbuf /= hL -/q -/r hj1.
    by rewrite hp2 hp !size_be // !ifF 1,2:/# hm /#.
  have {eP} -> : nth W8.zero (pad L) (128 * q + j) = nth W8.zero (be_bytes 16 (8 * _n)) (j - (128 * npad r - 16)).
  + by rewrite eP ifF 1:/# ifF 1:/# ifF.
  have h8: 0 <= 8 * _n < 18446744073709551616 * 18446744073709551616 by rewrite /=; smt().
  rewrite (be16 _ _ h8) 1:/# hp2 hp !size_be // l1 l2 pmod_small 1:/# divz_small 1:/#; case: (j < 128 * npad r - 8) => hj2.
  + by rewrite ifF 1:/# ifT 1:/# ifT 1:/#; congr; ring.
  by rewrite ifT 1:/# ifF 1:/#; congr; ring.
(* the last blocks *)
have hz := size_pad L; have hp : size (pad L) = 128 * (q + npad r) by rewrite hz hL.
seq 2 : (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ hvis Glob.mem S (hblocks (pad L) (q + npad r))).
+ while (v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\ fr2 _m Glob.mem pK 648 (to_uint _sp - 576) 576 /\ ktab Glob.mem /\ hvis Glob.mem S (hblocks (pad L) (q + to_uint v_i)) /\
         to_uint v_total_pad_len = 128 * npad r /\ to_uint v_i <= npad r /\
         forall j, 0 <= j < 128 * npad r => Glob.mem.[B + j] = nth W8.zero (pad L) (128 * q + j)); last first.
  + auto => /> &hr hs fr hk0 hh ht hP.
    have et: to_uint (u_div v_total_pad_len{hr} (W64.of_int 128)) = npad r.
    + by rewrite /u_div ht (to_uint_small 128) // mulKz // to_uint_small /#.
    split; first by split; [move: hh; have := pad_hblocks L; rewrite hL -/q => <- | smt()].
    move=> mem safe i hn' _ _ _ hh' hi _; have <- // : to_uint i = npad r.
    by move: hn'; rewrite ltv ?et; smt(W64.to_uint_cmp).
  wp; exists* Glob.mem, v_i; elim* => m1 i.
  call (compress_h (u_frame (u_sub _sp (W64.of_int 576)) 24)
          (u_lea8 (u_frame (u_sub _sp (W64.of_int 576)) 264) (u_mul (W64.of_int 128) i)) (u_sub _sp (W64.of_int 576)) m1).
  auto => /> &hr hs fr hk0 hh ht hi hP hlt; have h0 := W64.to_uint_cmp i.
  have et: to_uint (u_div v_total_pad_len{hr} (W64.of_int 128)) = npad r.
  + by rewrite /u_div ht (to_uint_small 128) // mulKz // to_uint_small /#.
  have hi': to_uint i < npad r by move: hlt; rewrite ltv ?et; smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  have l4: to_uint (u_mul (W64.of_int 128) i) = 128 * to_uint i by rewrite mulc //; smt().
  have l5: to_uint (u_lea8 (u_frame (u_sub _sp (W64.of_int 576)) 264) (u_mul (W64.of_int 128) i)) = B + 128 * to_uint i.
  + by have := hB (128 * to_uint i) _; [smt() | rewrite -l4 W64.to_uintK l4].
  rewrite l4 l5 eS ei; split; first by smt().
  move=> _ _ _ _ mem safe hh2 fr2 _; split; first by move=> x hx1 hx2; rewrite fr2 ?fr //; smt().
  split; first by apply (ktab_ext _ _ _ hk0) => x hx; apply fr2; move: d1; rewrite /disjN /S /#.
  split.
  + move: hh hh2; rewrite /hvis => -> ->; rewrite addzA hblocksS 1:/#; apply compress_ext.
    apply mblk_msg; [smt() | smt() | move=> j hj].
    rewrite (_ : B + 128 * to_uint i + j = B + (128 * to_uint i + j)) 1:#ring hP 1:/#; congr; ring.
  split; first by smt().
  by move=> j hj0 hj; rewrite fr2 1:/# hP.
(* the output *)
exists* Glob.mem; elim* => m3; pose H := hblocks (pad L) (q + npad r).
wp; while (v_out = _o /\ v_fp = u_sub _sp (W64.of_int 576) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
           to_uint v_i <= 8 /\ hvis m3 S H /\
           (forall x, Glob.mem.[x] = if to_uint _o <= x < to_uint _o + 8 * to_uint v_i
                                     then nth W8.zero (hv_bytes H) (x - to_uint _o) else m3.[x])).
+ wp; exists* Glob.mem, v_i; elim* => m4 i.
  call (store64_be_h (u_lea8 _o (u_mul (W64.of_int 8) i)) (hvn H (to_uint i)) m4).
  auto => /> &hr hs hi hh hm hlt; have h0 := W64.to_uint_cmp i.
  have hi': to_uint i < 8 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add i W64.one) = to_uint i + 1 by rewrite uaddc //; smt().
  have [l3 [l4 l5]] := lea_bytes _o i 8 8 _ _ _; 1..3: smt().
  rewrite l4 l5 ei; split.
  + split; last by smt().
    have -> : u_addr64 (u_frame (u_sub _sp (W64.of_int 576)) 24) i = S + 8 * to_uint i.
    + by rewrite -{1}(W64.to_uintK i) addr64i ?eS 1,2:/#.
    move: hh; rewrite /hvis => <-; rewrite -hvn_at 1:/#; apply loadW64_ext => x hx.
    by rewrite hm ifF //; move: d3; rewrite /disjN /S /#.
  move=> _ _ _ _ _ _ mem safe hp2 _; split; first by smt().
  move=> x; rewrite hp2 size_be // hm.
  case: (to_uint _o + 8 * to_uint i <= x < to_uint _o + 8 * to_uint i + 8) => hx.
  + by rewrite ifT 1:/# -(nth_hvb _ _ _ _) 1,2:/#; congr; ring.
  by smt().
auto => /> &hr hs fr hh; split; first by smt().
move=> mem safe i hn' _ hi _ hm; have e8: to_uint i = 8 by move: hn'; rewrite ltc //; smt().
split.
+ have -> : SHA512 L = hv_bytes H by rewrite /SHA512 /= hp mulKz.
  apply (eq_from_nth W8.zero); first by rewrite size_mkseq size_hvb.
  by move=> j; rewrite size_mkseq => hj; rewrite nth_mkseq 1:/# /bat /loadW8 hm e8 ifT 1:/#; congr; ring.
split; last by rewrite /u_add /u_sub; ring.
by move=> x hx1 hx2 hx3; rewrite hm e8 ifF 1:/# fr //; smt().
qed.

lemma sha512_ll (_n : int) :
  0 <= _n < 2305843009213693952 => phoare [ USha512.f_sha512 : v_mlen = W64.of_int _n ==> true ] = 1%r.
proof.
move=> hn; have e_n: to_uint (W64.of_int _n) = _n by rewrite to_uint_small /#.
have sv: forall (t n : W64.t), to_uint n < 9223372036854775807 => to_uint t < 9223372036854775807 => u_lt t n =>
           to_uint (u_add t W64.one) <= to_uint n /\ to_uint n - to_uint (u_add t W64.one) < to_uint n - to_uint t.
+ move=> t n h1 h2; rewrite ltv 1,2:/# => hlt; have h0 := W64.to_uint_cmp t.
  by rewrite uaddc // /#.
have en: forall (t n : W64.t), to_uint n < 9223372036854775807 => to_uint t < 9223372036854775807 =>
           to_uint n - to_uint t <= 0 => ! u_lt t n.
+ by move=> t n h1 h2 h; rewrite ltv; smt().
proc; wp; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ move=> z; wp; call store64_be_ll; auto => /> &hr hi hlt; have := sv v_i{hr} (W64.of_int 8) _ _ hlt; rewrite ?to_uint_small; smt().
wp; while (to_uint v_i < 9223372036854775807 /\ to_uint (u_div v_total_pad_len (W64.of_int 128)) < 9223372036854775807)
      (to_uint (u_div v_total_pad_len (W64.of_int 128)) - to_uint v_i).
+ by move=> z; wp; call compress_ll; auto => /> &hr h1 h2 hlt; have := sv _ _ h2 h1 hlt; smt().
wp; call store64_be_ll; wp; call store64_be_ll; wp.
while (128 <= to_uint v_total_pad_len <= 256 /\ to_uint v_j < 4294967297)
      (to_uint (u_sub v_total_pad_len (W64.of_int 16)) - to_uint v_j).
+ move=> z; auto => /> &hr h1 h2 h3 hlt.
  have e : to_uint (u_sub v_total_pad_len{hr} (W64.of_int 16)) = to_uint v_total_pad_len{hr} - 16 by rewrite subc /#.
  by have := sv _ _ _ _ hlt; rewrite ?e; smt().
wp; while (to_uint v_j < 4294967296 /\ to_uint v_rem < 4294967296) (to_uint v_rem - to_uint v_j).
+ by move=> z; auto => /> &hr h1 h2 hlt; have := sv _ _ _ _ hlt; smt().
wp; while (to_uint v_i < 9223372036854775807 /\ to_uint v_nblocks < 9223372036854775807) (to_uint v_nblocks - to_uint v_i).
+ by move=> z; wp; call compress_ll; auto => /> &hr h1 h2 hlt; have := sv _ _ h2 h1 hlt; smt().
wp; call init_ll; auto => />.
have e1: to_uint (u_div (W64.of_int _n) (W64.of_int 128)) = _n %/ 128 by rewrite /u_div e_n !to_uint_small //; smt().
have e2: to_uint (u_mul (W64.of_int 128) (u_div (W64.of_int _n) (W64.of_int 128))) = 128 * (_n %/ 128) by rewrite mulc ?e1 //; smt().
have e3: to_uint (u_sub (W64.of_int _n) (u_mul (W64.of_int 128) (u_div (W64.of_int _n) (W64.of_int 128)))) = _n %% 128.
+ by rewrite usubv e_n e2 /#.
have tl: forall T, to_uint T = 128 \/ to_uint T = 256 => forall (j : W64.t),
  (to_uint j < 4294967297 => to_uint (u_sub T (W64.of_int 16)) - to_uint j <= 0 => ! u_lt j (u_sub T (W64.of_int 16))) /\
  (! u_lt j (u_sub T (W64.of_int 16)) => to_uint j < 4294967297 => forall (i : W64.t),
     (to_uint i < 9223372036854775807 => to_uint (u_div T (W64.of_int 128)) < 9223372036854775807 =>
      to_uint (u_div T (W64.of_int 128)) - to_uint i <= 0 => ! u_lt i (u_div T (W64.of_int 128))) /\
     (! u_lt i (u_div T (W64.of_int 128)) => to_uint i < 9223372036854775807 =>
      to_uint (u_div T (W64.of_int 128)) < 9223372036854775807 =>
      forall (k : W64.t), to_uint k <= 8 => 8 - to_uint k <= 0 => ! u_lt k (W64.of_int 8))).
+ move=> T hT j; have et: to_uint (u_sub T (W64.of_int 16)) = to_uint T - 16 by rewrite subc /#.
  split; first by move=> h1 h2; apply en => //; smt().
  move=> _ _ i; split; first by move=> h1 h2 h3; apply en.
  by move=> _ _ _ k h1 h2; apply en; rewrite ?to_uint_small; smt().
move: e1 e3; pose Q := u_div _ _; pose R := u_sub _ _; move=> e1 e3.
have e4: to_uint (u_add R W64.one) = _n %% 128 + 1 by rewrite uaddc //; smt().
rewrite e1 e3 e4; split; first by smt().
move=> i; split; first by move=> h1 h2 h3; apply en; rewrite ?e1; smt().
move=> _ _ _; split; first by smt().
move=> j; split; first by move=> h1 h2 h3; apply en; rewrite ?e3; smt().
move=> _ _ _; rewrite ltc ?e3 1,2:/# gec ?e3 1,2:/#; split => hc.
+ split; first by smt().
  by move=> _; split; [smt() | apply tl; left; rewrite to_uint_small].
split; first by smt().
by move=> _; split; [smt() | apply tl; right; rewrite to_uint_small].
qed.

phoare sha512_ph (_o _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ USha512.f_sha512 :
    v_out = _o /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\
    ogeo (to_uint _o) (to_uint _d) (to_uint _sp) _n 576
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA512 (mbytes _m (to_uint _d) _n) /\
    fr3 _m Glob.mem pK 648 (to_uint _o) 64 (to_uint _sp - 576) 576 /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
case @[ambient]: (ogeo (to_uint _o) (to_uint _d) (to_uint _sp) _n 576) => h; last by exfalso => /#.
have hn : 0 <= _n < 2305843009213693952 by move: h; rewrite /ogeo.
by conseq (sha512_ll _n hn) (sha512_h0 _o _d _sp _n _m h).
qed.

phoare sha512_oneshot_ph (_o _d _sp : W64.t) (_n : int) (_m : global_mem_t) :
  [ USha512.f_sha512_oneshot :
    v_msg = _d /\ v_mlen = W64.of_int _n /\ v_out = _o /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\
    ogeo (to_uint _o) (to_uint _d) (to_uint _sp) _n 624
    ==>
    mbytes Glob.mem (to_uint _o) 64 = SHA512 (mbytes _m (to_uint _d) _n) /\
    fr3 _m Glob.mem pK 648 (to_uint _o) 64 (to_uint _sp - 624) 624 /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof.
proc; wp; call (sha512_ph _o _d (u_sub _sp (W64.of_int 48)) _n _m); auto => /> &hr hs; rewrite /ogeo => [# *].
have e: to_uint (u_sub _sp (W64.of_int 48)) = to_uint _sp - 48 by rewrite subc /#.
rewrite e /disjN; split; first by smt().
move=> *; split; last by rewrite /u_add /u_sub; ring.
by move=> x hx1 hx2 hx3; smt().
qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ Sha512Digest_UAGL_Proof.ec ◇
║  kapsam ─ 45525 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  44e7ac9a0940eadace2b75c91c8f548196e1722bb3ea24d5abd67d8475be1f3879a5a4efe50c97cf875b838ad75f152e1aee33fb4e09a0823ac42bc95401ec07
║
║  4840b35e536189293414e5af31428c7f9e8353fb0a9784a255750c01a18bcb59e22f962139c139bb00de28e64a43a2a0fc43e5f099541393c64343bdb6a3b433
║  3a4ba461e6478c3029e66982985778553cb7e974ef068a73025c8b7574ae67ab0a34f8dd45c8b9e1b02bbd77e85aaccde7787e60ac447c0a20120fcdf0333c64
║  ea4289b86c9c8a82228f5a5b2f55a9b11b4e65aec416503625ab9111e3402db4165a2c849922a43678f530a3e2daa61b4cb6af3e0b888e18b59a068e3f4a6d9e
║  4e8ecea0b65a2b06eacc69eb05b329255a9157fb955c1e08ba557c791fc1aba13df9456025b9e585ae6a7090d06af305b8b7e5b22a1aef0e1c3cee35c17b200c
║  8a4e86b59709ec6a9761c181410078e85bf98da197665e7385664ddc3510e1836d52476edc33f02e16c25cb92017ae98e0cc024a70492605e3790f2701b4c902
║  54fd10021007502795058ab9aae457479fa62af07bedc64b97a7acada938603356e3a8b6cebceb083b49d826b54e859b3762a43b86af1a0aa8ff60e44eafd824
║  a484f12ba683f315ab1148c24c1c2cf9f33520119094004f5ca25a658f504c58d7400d57d3335cccabcbc4d6ed31f7f42621fb25624937ef0ecd8b84baf5a70a
║  3c082beddfbd73f9cf2f511fb48d8103061db37f8216321dbbdca111791e8b9a0f01576b04186c34eca7971123425d537a5ad2a12d7e4a2a2b9308f18601e0b2
║  7a19678a5d04e8bd3abea8730791d5237aa59ba0a99736797eb7a2ead633c24f13f9bf1ee48b91ed5752de193cc25c0f15abacb90c32fb762b2bddcfce76b04b
║  0a7aea4424ecd11275fbf6d300c91f829c8eaef099549313b55a32b7436b97ac26b12b1766cefa11734055b933b9f57e0c965ff4aebd8e8d96ad56dfc8130fff
║  69e1f9eb247d520a436a96612ddeb707d4b20f33d0eac5f6e04e998581ae43c676020d34b586b2b714ed9d5c62511a2182e9ba7c6977e091fe42e48710a97f9f
║  cb7b5df270cb82adab888894f621aeb833f4dd0f1993b50f55f76ae103257131124320d366b6ab6bdac024095a3cf418dabf6836fb05501c4a38ff3ea2cabae3
║  57de8575723a0fa41eee0274c93cb154cc4264ba8ca6f44f2df85e37d33cfa06729580acbb7f5e7bee7381bb0bad52f8dde6e7d81571496be8000b014c375b1e
║  6bb9a601ac7b3bf8fc9dc1ce14921aeabece640ce81fb452b5741208b30fd15bf7b758e3e3eb3099da85b529662a1194bed36457a60056d23bf8fa82319afd97
║  cc382918ee0ed043997f6e13a565d6069ea89be963374e35b7bb0724dc002085fe247c4423f02c00a81576d0397452ad698d8be0eb2ed9d195068911b9a2598e
║  9b2e8c62e2c790aa92160d3b5aae34ed775e55c565fe9939a7589da1545861944e8854e2b8ea553d74e5016afdece9f2f9cf6a2e91d1d4e59931e3e101cc866c
║  8fcd93f00774eec1bb3da91bc6cf2be834a779282d07577b8ff0e8b41a7030cf380e6fe2b63eed992c2f619ca5c29c458167f65ad7e7e08fbfb44d5f1da9eae0
║  38a2b61f2ce4b1e8a9415d4565719f1bd139dd5d072076ff35d80ffbf01d00b65a3531bc6284d41eaba1c055546dcf7cb5b09e1ed12877624e4692247c65bfc8
║  fdce881512de32c35c8d676e1a0a6689056cb614b287f96f262eb1c3cb5d53726964a0bb090fa91d8f214498c2e78bd175cc2eb8ab39d851de0aed9418a8afa1
║  6b771c0ce21b0541b4f95b88a44888d8eef25da2f175ea488e08d2b9227da9736fe3086cbc5b69b140049add32a1f84135d4d5404b90daa1ab377ea0927493d5
║  7d8b5ca5cfc998b9be93951d155cd40966a3181484436d5a9fdebb41683a5759452763bb14ed81de001ddef68f208677dbd2f0ae64c95717856f25a2c291be38
║  4f65c11c19f18607283819174081cf09e9b68f50d5adb545202f3ccb495cd02058faf7cd89f712b5433396047b9f1282e9550e5e70a68fb2a4411c8fdd822d6c
║  134e2892ed4fefb4b1ce9cc0be5f9be5db404b765bc6a8b10f183f93dcab4d8a7613332ea478bc0407d7a1602b6f72d2c6771f1cb32f8d259401c754a922b3ed
║  2d933ed7093d3ccef374cedfd10ad6be5030abd6151b1e1a84d0ea101b6b6dd2e05c66a9bcbf72057c20312d6fb840d2207a04d81a338b49f754ef7d4e48fe6c
║  6297ede4bcb8f8473d7df51e9875685c0e9129909892b51cda8d1ca9cc197b66f68ec5cc74541699d02a1ef8c2028097136a4bb01d916ae7d250551143df8461
║  e179237af17c6b6598ecc1f22b69d7ecde888752fb3165c2c5caa36e5e2da0252db9bbe127c73ec1ac378995fdde69919666d474a900b01803d4d3182ca18430
║  78d2ce2259f75a62aa4aaf52d3fbee1b28a3a35de1c5aeaf21e5fe9fa05d4b5ddd1349c9168c8a7a4bff887fbebadce76d43124b4c3c1408bdc45e532f1d661f
║  7e2c0e23b393dc9d7f3984b3e38ba8049852cfa3df4445081af1df2275a2b2feb0c4576c7e33c5a6e0cbc42ca1b7609153ff0c39fd6c49ef4654ce91e363b3e5
║  35a16bc0c5147c72e7e7a61e28d931052b1099be661f43c73b64cda34294abc97fc82bc031c6b003a076ca001ee32ed9bd0ec2e7753b4806a18e812e0da4a887
║  1800fda19f06731b56a61d8bc4b8de5bf9b23d1999244d021921402f4e0a671b007b0740b1abc3232e2e1895a0ecbf9c1cca458c4b16a5584af08bbc35d6df65
║  c6accd65e02f36a03937d76a0d2733d5e23ce6ba32e0c5ad147d5ad68df2369ec67ae29d0c4bc580490bf909cac0a69cdb55516825c397416ad455fbd621e493
║  de99150592c016f2799762f23a343ab95c4976b508416c83fbfe253dad065a5ebbf4a6cb88186d304d47b33df44c4003150b94ba032315612014f3cb5e149190
║  9ee3f47269a78542177ea54a373f845961d09afa4c2ae7c4c87641229f49d3322d4b9bf76daff257c9489cc629084c30d9f68d993c7d3d381f4f212a0cdd9735
║  ce08702f60ee5ef4b12c3968595f314776ea9bb020dd584d098c1d83c2458bd86ee0221bbb63016bcd11eb32dc91184b2b712783e5af608751508e55c338988b
║  68bc6010bb82c1d4d0bdea109a116b167d3551ccfe3fb0140cd9f69498b1e4704e67a1e2f0429ae1f4c5c4e1a35b1be4569320bc2815a5c73d67137ad65afb2d
║  4dc114297788997f32a0bf17d231e5202cc492974da3655fcecdbe68e79eef46fbda9cce460439cbdd4fa808c8fe52824621c3183f30679fca1eed2cff7809d3
║  cd32f94d063943a49abf60515c79838386899ce31764e9dc0136b17656fde3606d09ad197565d11512d925fda1f8cd87982260213a95c5e2f092ee5ff45970db
║  a37f66b2851600290be2fe938e5c70972a1caf2120e070e0c0f075865f4cd051a16c933073bd0b923efae72e9d8f9a5a795808e37379b97b9078d4bbf8155a18
║  652149d8c4a7fc245ab92264aa1969ec2802fd648bd829f612aabfafda80d2d254ec64fe9ad8293ee8f04a55e068e1992b2836e28de2477ad2acca851f27d0fc
║  d303773a568156845cab8213c602b27c86e6868ba39422f389e5dbcb4403453ceacad040724e321c8239833146a454be8659a4df5173755371124c971850a1b5
║  bec76da2ebca0c3f5b7d8e8f8cce554af519145bdfad223c6d2d6b0a840f7f12ce2bfdecae40a8ac2ca8ae5d84026d0daddd968fc4861417601b80b307cd8b77
║  f26ecf58d237b5d80467e530d2139276f79ffdba8d1fb4bfb013f0812ef022befdee9903c9de809301ec5f07159fa33752de29e23a452586ebbd06d024228e33
║  bafb67c2fdb260d89758ca3330b9488b84b398d29c31b428991fc5e5170ba07c9155ed56dbc0afc0da0df2867341a2c5e586bd627bd9f154737d4dce764f608b
║  8b4b78ce41e739f5d1ef06d5adc0cd9648175ffc423765fce01ff56b08add764200be8953de50d5b1d0d33cc9974956c3fa598bfe0a404d53fceb08091f7a946
║  9f2380853345f42ef7043283f4c2a38540a286ce22ab714d965385584844b8f95000bb6d19aaa4ca6ea3bdc949cfa723fa8832faeb9ceabb323eefc6b32e95c6
║  211359120a7e8e204e01480b5f71fb58aae9c4385cbdf781469c8773cbc3bd9c07267f30b69447223df94fd1f6dcd3b6859938aaa9ae20b66ed7d4d0b1470abb
║  9c653311ba2e24245110e611309e2064b131bc855cdf6cd6301a45a7f010dad288cd3d59dcf5233624323eeed3f235374bdb366499d889757ecf98d5717567ec
║  f8d825952e32d1cc83729fc2a95b4a76c0008fa5fbff62cee0e7288c4dafe87c58db6fea5f9cd3ca26964a67c41cb5d1fcf158d96e9e05b17c3765dcd176837b
║  ecf72c7a838805a034ce5c2d6b36d0cf956700858ab97bbe718f1c51f704d8d882dc8e275f503f1abbf200a039a1efe1065373e0e739b0e162ff1479e3aaa01c
║  7fd98b4a447e9939eacfb6becc34a9132726758a3aae4f683b76b49aa21f1bef50434e67b47e4ef2018e0c585a01adb5d1680fa4e50d493833d6cd364372e73b
║  150c0c954eb32d78ef4992263c0794c3e0ce9a6d972e283ab5d11103476a26ecd8b6c68200beda5896280d238756d110d1733cc4c1acc5de9f14eda3b7393809
║  a74538d43372ab17e2eaaaf6d604baba17373b8a4d2a27b7209fc6d3b7bd1c707fc653741b755522d02bbf7abc8eb7268f5dd2b7fe2675363ba804a1469778a0
║  d130f6724a7e2627aa2e330a84633080629d768fd0df39c7843ba2d4efb02553effffb134a29a46e540713cbdd4b67dc5f311bda82f7a06042015db23ac0819f
║  36d0d81892a37e3e3051deab0ff38ba16d2064d4ed7410ef16d0fac570726680ebf0b74a25006e14b48fc9cc00e078364cbf5937d6bdc070068842927e35d882
║  5fcb4a0313fa835cbc4c945b9b48036992a3e462875923dc0fac1f1320bc52a212a490c2a73349a065fe5e643f065b239551b620c7d0340f518262d751d3700b
║  8f029c9bb8181c279cc1fc4c7a5b378db84d9abf588d65d06abe5b6f7d482d9455ba68abf6601a9088655d37860c127768c5dd0aae4f383d1d843ebda627d0a7
║  36696397ce64f31bf98ebe4bca66657f6062827cc41603fe10fe5592298c6683470e44e169a5e6bee0c9951fbd630c6a21f28d83683546fb22764ae0a8089f8d
║  4a8861ad468241b795f9b9f29a0823f1bfa311e17066c7f7863ed1b6eefab60037652ae75e61a5d110f8c540dda0738fa23c746664ff8019bb100ff41aa270e2
║  faa39b3ec28556df16ce0ee71e0c80b590683641026b053678d952875bcb514b061d170659547abcaf5db6ef6d186bf7f19e6e2f50e6cc1ef9e041283df840cc
║  5689498122bb73bbf301f8a6bdefbb8d78a51d47d3964ddd522e86c559f462c1755d265ff892d61496fbf784d79383d542e54971babe9628674c9d8d882d185d
║  f1e89fc2d3df46936cba707ad90a3877962c72f92a14a315d644916d2b778c6e119f331d17f5a74975b8d826dc4c7407db979476eab0eb749b767bcfc40b20c3
║  37d65fed8bf640cfafa869bac6c5b9cfa4ef65f8c5562888ff579fd95c8fef01fe5b8b698da5eca528e52447f02d964dd2319c85263fc5017bcff6f1a2d5dde6
║  3e2446e8b4632bf52b456857c2e01e9eebc5ab4544e431fe10fd2c8195341a605740ceb62246b99654b8e086bb53bf239a4d1c2300bc08269fd9670130b5047b
║  0962d9679c7df55359b0f8bc98c619f23e613337f606f6b41dc2559551c91c3f9bc83707631e2acddc6a9e2ced4298bc8be619e8e7d605a804181d3214a84854
║  13c96df5726223300b4ba247a416255ba2d59d5d8c07154386760050fac86a688e326b6e75f9238b56d790e21c80e22ad57cce34508600b7c45a752455954c11
║  7ab284fc072ee6c09605c6a3d23e57f779e0f6ba676acf8e9d66104cb21f88dd2d22f199b708f8e4c160b48fd35d27a65aa0b997a85ee55d24020fdc35fa0bed
║  911442812951a21ba3efc144035911bec91d322ce58c6a74d0107f38ce72fb518a1de43bf3c56bac555773ac64c8c45bd62bf3c2477546a8d62943e335df1089
║  9b1d2b96b5766555fb9daecf2064967ca78a9d3da45666a06b6da2de205bc00117f4236adfb56525249b0624fa2c0c46884d0f1c1a6b4f783c52536b4b5934c8
║  150f63aca40029e5a39d0c3fce3396338b7a5ea6d46c2395314373975996f3f9e7b522fc30da7afa47cdc16899b280bb36054f782b07f3b27d73f210ecac69d6
║  0d30bce34f6dfc60d69e264bcb145d28083d83cd567d4924c065f0d0a773de5b070a86c84578828507dc08ce27291d7dd488219bfc24faf6fdfd288d35e056f4
║  a5fa4b562e4ed84431178152b008703016615c8ef6b3c62d2fbdbfe26b2d32cf7eeb5e5b7e91653476dbc406f1397fca9fee3ebd30640b6ec47679fd061301eb
║  6b8ec3dfe4e901131837395585960f2251d6ea38838a8e9caed1d5e6f81c5a5f7995a9c5d5dbee030e2c2d428093adb1b2d34447ab527e9ca5d2dce6f3000000
║  0000000000000000000000060e131d2732353d
╚═══ 1 ═══╝
*)
