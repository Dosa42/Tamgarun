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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5e592a39556a4638ce87459b5c9248c36905220a3fa45317d2d4d92c7b02db918e1fd5b757a5a56f843af6b9145711975c5ff0332d6c690a0ebdc77f8b840503
║
║  e37f51b4ac0780f0847c65c42a71b85af15968fcfb60c942165e0b5815e3b2213a9d1fc3ac7a583cd91097a7fb655888588540650eab3e27c75ebb91ebff313f
║  f39a710949ea597d795ca1686163f00c6b22959a4491b500af1f6176f5fd9e43f83703526d719e5254d5e3353c644ae1c21e6128b02c1ee07d3c0f722fb910ee
║  b0d3b8e468b913e8383f67f908d89ccdbe67aa14ee434eabfa90c323435070376e8f62816ee1f1a0294525ca764021b52a714f2401710ec27091890e4c54ce07
║  aa0a71056a9794961dc783ab1e1eba8917dc7a574cf6b9d1b41250e8bcdfb6dbbc9fffc2697f4a7cd4daeedd310b9960194772e5e7d45c39359c32ca183be0bc
║  81cb6d957ace2cf23091963578d0af0d170cd52397e7f03e2f8bd53b717dd1d8cf99f29c7db1f652856a2207814a4a40594864c2a63cf75c84ac52f6e9af5939
║  fb7d73112e2993a6d3b41fa4fd57ad7b14c0d92c6d445eda6d1da4a4d26f4cccf7a051324af70baf0762c70ce54d193ce516f4b4ff9463def82270327c5d6b08
║  912fb156a942adba34ca7c5354e3bea6fbe21f168ff444d1112c6d3399b3443ea28925dc6b095c509df5bc8d6f723a1234377159c82887425776a3ff9446793b
║  bdf1a32db2c8bc947fda92506f8eedd779aa269cf14498096c73cd1ca39e7931cb055301ec3f378310badb2976e62bd74374c849659869941adc8a89cab5176f
║  4966ca9d40adafa9b623a585849fea76968a567bb4462482b9624e94a18d650f1e8a6f1faf12c4f6942d32e2abf2bbcf7ac878c1f4663ef43371d658576c6077
║  485b844ad4a3dab972695e90d999cd02e5825eaa43a5b3b06fa62bf108dd6d5349cf3ce0ddf02e8125701ddf01fd131c8982820b4689490884df305f3640d92d
║  d993f7cc046e90c77c96f70389ce6d978e0443e3ddb5cf0fb3e4d8a08768ad3ffb1ca132887781da524c1b7a6edc21dbefe00c890f91d4d7b1d95ce846251cff
║  3bad5259b6265e4c3e02f974bad181852ef368b637d3792970c5f916b3eb1dc269a2e5a05589e2cbebe1b0232370bded0678b1c467d4407abefb10f9a81057a1
║  52d3e2e2eb65531b6c3cb5855a24d183d1c925a2057cbaa2ce84f2f193093d0f63f0feacfc308ec6942dae88e65eb776dddb26e8834da47bc7e5baeeaccc1215
║  aa4f35c71e0b4fa7664635e4fc34535ec1fbbd8e353b974d38c76b44ca02240c33d5c221ed8e553f1ff6375d25a9a5f8c45f0901e22f8ee61b84112eb372a707
║  b223f7848129d4736f861eedd3ff47599619431026bafb8b0e3e07b18698cd150e03f6078241d3bed0bc50d22a1093730b3d51f4d4b7c05d697d73e37a5c36cb
║  eaf920ccf05a8afda54d9bb14d9a6f13b203a2ce143a6ae9a394f1f8f89567d5f8664479d072b2a40742788bfa4b031135718657d16ebb82beb7b45cc13a2084
║  55addea20f7f729adf86ba218deeaffa1d89585b784e0e3d2a97b1e40d6bc87316195e3b6fe0c33abba7e5904fad82d0e66dd300ddcf6fd29e5f6e72260110ad
║  fc7c56e253811a6339a9a51323779bf0ad4c1a378238bbc75891f748c4f7cc240db4bf1c048c29f2d0ec66f1e7c4030c597ea97520cbd9947302f2cfa148fc88
║  922c37b8bb8ddb8be4c7b30f1d6799a2687ef15c67a3ae3e77441a8077bcfd8dc75631e57a480028503fdc10cd17d0944965f9841ae6169d1e3dc890501e85b4
║  b7020295c8d59e015fa8c662d4e1a6f0940304381569e31382b2956629e078c16d5b6152d7a02e8c70b9cd9951668aefe6a66d29b608d9b854ccc4b37569969e
║  268e907e0bd1b39fe685ce0daaa20ee97e94b9f40796f50081e3ffe8ed5c4ff7ff3dbb3baab64880d3b82f6d794f2499c24b0117b0a7d8040d982024f30d56cf
║  28ac2d5e50867d0655fdba579c87b4813d834ace26386e6b1a0a57d0f1c863b19b4fbbb0c1b324dc3c4f00af3b074bcdb54632f5031afbfe56559cd9bf0d708f
║  9b9854531e25266fe1b159a82f5aa3c92e877c2dc9e6f1e5172e4edd417d41a34dfd0e633c685e2207b0712ac54ec376716dbe6dd7edd9eb195f1c0f157986ed
║  3feb4ad27fb3cad9871b4ae81d428d366845c210a3cef11e2981faab202e3a6fa424508f4d8394a010247f559a77e615c9da8de428df02be19724667ab4381c3
║  fb90fb035ca63fcc19b234b26751351a58cfe1b9cad4844c52e4685ebe22c63e56429ba3a51dce023df9224a006d2e25aef108fddb5a144c99de1cf007f7f318
║  c041226137351f0877679cece6fbcc9fb11088f19e7bd105fd2d97365aca157819409597a9804f6661cef51c887e4427c24d657709770d87aa7fbad4ad4e4559
║  df31310d66fdd9c5ac7213a53bcba695a628c183b355cf862fd231cf15ce30995a3642361d5d5b3a1b7a6b3cb607014a4bd8a9e860f2694f75f1d2e88f8fbbc4
║  64411cb25dcc4824d2ca23cec0ebc9df411bc334e15e514a0e01f0997bbc3e095ae3c8197dc241271fc5f596b5d1a4b4b07f96c86ad3d22070b6b38655cd5032
║  99986685ff4d9ac0dec6834235b5b0af24dc3991a84ed09fb8b992b93c3d3f3bee04a184cfb69d579015786c88ee0c65da083fce3daccc2a83dfdd61f54e76ed
║  7163f1d0cff405ef9baf156750a108fea00ba93a7b7625237d8dad37841aaffa4807751cb0434168765d990345cfea7f94339ccf60aa38d846605a9488511aa8
║  370ea95792f673386b00c953829234a57717eadab94e73391265e5ae4eacac0a6d644e72f1a7596b324707e70d0b42cbce90bec1c928be6ca11fea142d843ead
║  53003b3ad4afb43d03cafffc4b033daab61ab70f5351f3bdc8479e770994cd35e9155743f6f1a616e19d919b34617a32d3d425645f5c215a746ba7a9f8ea53f6
║  1ebf0f9e84a09c290a3952ae5056658c563fbd850cd343c0025b0bc2c4ba8382bb1e78dcb3cd20ae5cbfbc0a6bb8dea63b41458321995f65c8772c06ca9f5eac
║  43c9ddad389d8a1c3bf69f8ba158bc5de1a2b5ebdd1c1f79f6f60dfc0df39a93f617fd93fe83bdfe437ceef40276c350bff3a632cb10b8c958f247e40e3e0462
║  39e6722b96b0c61af81e2bf018136185a7ce2d4be3e541b18c1bbeba0e9f959fd173a9de2ccefbf22a7cf4f033f475b3df3e6d2296a227b68381dd9b3b02523d
║  2b409863aa38637a862242bcee2fd0b58768043ae8086f62260d1a309bf8ac9cd1824e19c22bf5721b59f6fb7a92ceaa1a0be1963171f041322c77216673fbd8
║  79bd550a1406cf586dd5f1c7334ea508429cb8aae7ade237aca89872d43900d3367fcfa8fa77bdd96d2cfff5a336cbb9794c84596d87d4be70e1242a1c32f3dd
║  4f51222a47de1ecd1f01a515fd8f9fdb42a0ebbabcbcb79ad8685aac05169b2c7f14a2319915fc4be24a52aa5357c50634cd64e4d43dff151582fdf8fa8d6d7a
║  ae702b572d9a354e75b276fb36be7fec756ec4ab9c0f309fdf285f295ef1d637794376b9b33611a7ab4a984543510c003f04448fbcc151e50e43efe0787a2cdc
║  16f4e5ab6c41bb94a23ce71414a897ab748ce95f779cb1075710060535089615831ab3ea767ca8899261a27e1508859cc8db5ac12e9ae2ce771b8adaefc5de74
║  f1bb7821f7f5c73a775df239eb4a2232bb68dad7cb0ce4373f5e229616b157ca2cb7098f81406633ff5f13bbc068767d54ee4f683e3b6180919779a5cdaf246c
║  650eb022af017e74e695ced5ddd893c1fb154aa628d722c8e18a43358253d506b16dab54eb32509a8a9357ea0dfbcdf926b5452eeb295f2a171fe1123c951b77
║  b5642ceb9e5192c9d615db64600141c082b163b5416e0fc15fee965b9e2cd2a9e25498ba04c19f9bee8297a06f948e6340f04498e2dc7ac6f811f19ae3a82e3c
║  454c05812bf206f3e8726f5ba41e133521581a5a0ade0844dc06677d9dcff892137f41cf9f4a09fa2883342a21b1136d7802f1235012b7dc08757eab3128b2d8
║  77cebe9b307608e54e909b20fadc08d5ad1a53daeec485057dc73946f0b776d1d6edf591def06d874c032be4976a5471e39e848b4b06239680504c843f220c80
║  90eb44afd1cc2eb59cf517c808c1aa8f8568b5cab36b01d02412cb42eba59b1c5cc03372df8293e146f1032c1cfe2eb33f2c2ad686b0fa3623a64dc070ac5edd
║  bf9443aba999ecab077afd1eb7619d454d128c91a0c00274515e5a1d1003a5bbe1713d80595860e98766f1f59e94f2c1c47b956eb569432c69ce6d0104abb841
║  81d05568b7c3c79480c3e617b1d430199cb9b6473c1deb47535a613ade3de9321e09fe10a49b2e1e11ee69363d35bc64cc8af493e1e1b4fb31b92e74ff1149c7
║  66162c3b13e63013c551283706f907f64a5e8e76d84d1752249fdac9b989a0bb9874e33ef4b31ce37f50defbc0f8e9514072ecbfaf16010e4b67603785769452
║  e6b25350b6e62d3267c110c5708643a0a24e77c6c68f81e822266b762d1492e5e437bd5bfaf9b0f651b62c100ecb6996f6d9d44a9454655976e1c2393d024398
║  6d0881b1363c6122a965dfa62c5c00895bd42b6eae68d9b72412c2b915c2fbe2e9066b225d25d9010904a6e855f707444d8f2edc8ca1686190bd3d816b54471e
║  6ace30f4670afc57ba69d4eb19e9877aa537dbf607433f7ceb0a250427857744e9f3748f540c1388177d1b7d4195e18397d9887384121ccc11420d4d48fa82ac
║  e81c9a39d1148b0f1669d10d24c5a46f0b77a12d75750fe3e9a0f0310ea4d6b53a2a9542535c137bbc151dde397b1e4c1605ff5edca1a8191f131d3f92bc7216
║  3c5f6f1443a2c06facb601fffcdf7b215bf0918819f1b52c1f2f9ddd0ab8f148fa6d8c97e8946626a81225457f7716bdbf4f4b3c26cb8c739fe04daf3e574937
║  f4de1d86d5e25ec51ad1fe8c6bb4ed626a9a1ec4499a5327767b1e31ffcf41a7784a855a02aadd86cbe1bd640afd783b095762865c3ec57baf96396dc1c51104
║  1c75ddf9a4cf4096472266470b4e5ed5438e989cee1e6c907682ec4923788047e0f79d92159f41b2daa57f0ea1640fa08de877c0742718f912b4c35d2eeb4624
║  7a9ae29779f91c24c44733d3be333412f48970ad621c8e7666831667a040c57f20d03f21d088d620dd9c0416aab033cd9a10fab1a5101782e5269160ceae0a03
║  f228ab700459f8d3b0f3fe929464d6c9559f0bc6af1fd77ebfda7743941da69e0eead9a9e38f0bfba37800efe6279a086feb2ebe1e9f8be160a80eb824bba3d6
║  b1923ed685ed5df25bd484e4d3e5375a2619b1d07269fb0fc0ea29c78729326683cd71071ec65d22443a15330589a8c514015e65eb55260f52b532b815193b29
║  efb53f1b099df1cc6caa9fb6e3503e7c53e8e55384fee7dfa393b24cbfd794ba88effa8d77f08653f7a60e996c9a610a2156e9fd71b54809c707ffb1fab1616f
║  a41f8360a58c7d84acc24cc3c1abae73f80e5ce4cf6d96a6eec8b267122d1a297182af3ef875b4b6b380e480058f4b55374082af272052a5ca702dd1055612f7
║  d00a78459113fb50c3b36dedf3cdf486f663eed5ff5643946cca1b1e834b145e52254420376593aa06cc6728b78c60c5dd43d08d69a11aa6a4bf90f3b35a9a6a
║  85fc2ca14a3f3d459a77ee84869ee9fa7bdcacbfb0ed953e64633a467270a9c196547a889181ccd13d6d9352927d6d3295094cc48352fc4e4a64ac3105b17c7d
║  a621f478712af19c19c0288c105cd03f78d408b625da47b6d7465dada75e3fa94b22b0cc49f6be5efdb709c3b816c0fd586babb0f7cf9225863cc4162565b048
║  db69846f32aee1d3f6e42ea95c966d5b3af1af8f5918e42aaef103b1edad642b8d6e639eec39e1a472f1e95de758e2c77a2f3698383532e0cbd37a148b57405d
║  518f2f9028d018bc9683458962f9946b4f50bc6dfe7c27da1131a9ff069a65edfe1f61c17a05d455e5b4f5c2b77664ec96e4e08748cbaffdfc339a47e5ab65e8
║  6884372def0ab3a46c2249ef6202d4305e180e157e99bc2021c4d87795a93a5cd24e9d145293a3ba1c0fe58069541a5b5b9846f42c150074005b9313f7eac8e2
║  802c2ee1f42db2eddf97a397cd238ca0cfe823873d0d0ef57acb1b1339d5657bb2955a90b271372ffc79b204e3eb15564528b6d8cfc8bb64e3d21fdd975744c7
║  b34da0e861e1aa5daca6a298e41f2422345e5082b5515e20da08d358ed66dd6b7c06b389c7d31843473e630c58af39be7b18b29bc64702c0f7c50f1e92932ec5
║  020796167f1030f36436976cc85b79643a8d5d00fe0a3f28c6eb030c5b11644103a78da9555226471cc85715a5c5524512fda58e0bdef2536fd253ea06b6f0d9
║  7dfff13c1b5cb5d3c705c1ca81a1a6ed3573540b72917d5dea1e1f899bee004f06fdc3c58ad92d6f2b53a4638f95b48b5878756c44327526a3d55f2acca3ad04
║  bdbfc3c7f0fb1145656b70757cabd6f742507f8da5badf00869dc6282931a4badaf21f333693aeafef073d575ea1acb8becad1024783ab000000000000000000
║  00000000000000000000000610171b22293337
╚═══ 1 ═══╝
*)
