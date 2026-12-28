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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  6191a2731e557963eeec8688ba97af02f2cd1ad721c42b8c7dbba1fbdb5bd687909d2aad8ffd0ac1e60204be32e0b86a89d4ede6911a1911f7f2a54f2f40ad0b
║
║  49688cebaa2c2058719f1fa761700fc5f2203a1185ed5932162533c1c6d435c3c5fc47d1a6b47dfdb0d14ed4cb98d3721b00c2e2ff20454a800d9606d02d14c2
║  42fe0534d977b9866e175040db3ab703aa78dea882a2af16c28c3c5acaf1d25136bfc08b7f4ebc8ee42a65ab72ea32c04e5fba7bb2764aba09895dd3a30e49c3
║  d0220bdd45f8764114938becef1a8f4e7ccb1c171692a994a9fa1e80cb0865c686e7f61a815ee87ac3a4720fb620beca71d59b575492858cb86b2c436481a40c
║  9efbea767f3810730a540a816ab670d5655c96f668e2160d0f8c18f777f2670a0b3079a6a5a8d7e8bef81763efe2b942ffa7c94b6d5f5225516c41df17f56bde
║  98edc309599b182e58360ab3f032f5ca664e7c60c4c73d3f04d4bca47d79efcd0f9c5d9593d0dfe5be7b41b61ac38efbfc99d0a53ef3601383a0cbea4a1b0a60
║  e7a7d66850fec5dc1cb3fd852ddf12d73f6dbe1e8e291836706309af2e7c0582ba07c185f6daf636079477e8f0310474dd8d083b5d7e5d1f5bdaeacebf44dbbc
║  fb430f28813aa9f4f5c256501a9da4cf521cc10e8d71346b9d31adac38b80eb7ddd4d0720a97f30a84e9a54a348844c9667b3f383806e7749f377c21d835c5be
║  e3715c991d1ac3c282b0a26dbdd91eebb1bf0cb0c6abc00bc5780dc1beb3da749a40ddb30761c93531be2012026a661e55ddf9361fca7e875034061b0d59e499
║  886da7a6b8bec1117ca21d10469c37a5d506ab157582eda0686390bc13249c4f9f3b68a39f469a851efc5566d2652e8648155a103295a7b522f83df9df62b22b
║  6da40826e66b986741d35a24f580b198087243e1b4dc7b183da915a4b63bc8b82c53e685e4b20235e16a7246b860194a179f267e1451164e8cff2b7fbb6fc3bd
║  e0b8096f45f62a1451047c3146e8f74d41984adc03aec8c586b910fab63449dbc2edfcd745a01eb66205e4d155a6d7641364455723e7f85017fe97a863d056e8
║  a048e8d09299bd1efb0e9d9eaa94339ab85e4d36c60f734754684eb2fbd6d8b1e7ed37a0f045f6d9ee60074d90f76319165fa696a15871587c3e26f5c91736ce
║  20e0bb82a8ed61c9751734c759f0243097ffaaadf31e595fa16c90119790c7819167a456eef3607c271890db5169bb76f7264dc755e198ec20b5b1a4f576466d
║  391372c4f9046303b326d50fa2e2f3820ba67f4f92df535f99e24a98f4c74be8383410e0d531a34147dca0dfda43dc72a17ef9b4ad6f35cd76373274845d471b
║  a1ac1b6ab035a3ac8f0bedf6b1a53d582e7ae45aabdff4ca4a116559300d53e9ad09faa1fc7b0e85319940a566027e9ff9b6c6baec82d6f92a47e678956a92b5
║  d8874cd1b50e6ac9dab6e77b2475dcbe087c26f256fe6d097f0024d4092d0c9f43a91a630a761630c6e042b81e004bd0f8e207f4e1fed830a8fb8aed99ff397e
║  544347fc52e018d0e143d0bf13ce21a099f9b65dcc6990538837309678988a879c9fd361f3489fd65e15bd2ad25626acc9dfc03b9f74c0bab60ec37f4be96e59
║  149937b2acee3e70f8153b247a834640f4359ff602f8a4e71d4051336450571ad5148d650b769e0f2035f325da49a6088409c6b12774069bc73d5b5533fad713
║  8e77efd764fa619ac240d880f86c421a665cca55d86c429cce751f6a201d8e1aa2e2b8900871fd9987bc6ea154c633a02ffaf52a2575710f96290be7e1fc0916
║  780179e993baf192d49000f5132a926581e9827036fd76dc114a6f390cdabe09b4db910919835ab5274257aae4452417f643976df94a1e49e3315d7d3b1b476c
║  243380a31230b815027b53312aef47bc357b4824d3417e23806ee3dd96e333188afa95b071a330472cf9bd5ee652df40b3bdce6d4a7857ed8810031d2006afaa
║  a70fc7774d0065a59c15249ab8150c06f90ba10d0d9aba5bc2ac1aa820ba33244982f1bd02949fbcac8092d6bf43a6af50429216d389bff39c7ad5ca823fdec3
║  7d1939a125cac22aefa16b23fca51bbb561d3da5403037b6aa38712c67aaf6a78dafa9e737b947f15415bb88de2c2c57d2a299567666c361cfdaf44fd0af473c
║  2b39e6c2c672a3c8a915938e9522872afd19a7f774a056831ecff3b65d8c02c7aa323101b41f9b76e62fa3e44a587e6692d5fd2d3c5ca6e197c015a18c159858
║  a548fcfa8efc57f48c385ccedb9b33fc6769ed6d842b96764b69777171d4cc9aa09ed813cc307e064b6a61b7e11b1a624c2df2d5e256b601a40164a455bf4425
║  26f07ed9135972e43f1f9bf0f82d46254ecf6832ee37cd1237071dcfc436740dadf2a54f99c9049039bb2e9e604f22e7408e696c7b59f5d5c108f00063c5a7b0
║  a37a2f3625602f68b2b5a535f65362985a1f69b2ccb082ae985f7716265f84c5657a4ad343174b817598a3f2c84460473903327a028a52cf62fc5402e48da4b9
║  6a4d482ec34e1120d39c4c774ee33f42f7444ff46f473eafe93cb2ff257ffce97985a7210ea50a7a569f023909a29b0e79b71c14caa416910b054078c035b612
║  0cfd8238a99c988c0659dbfe6480837d99ffd5aa6f19c2e47fe9441cf05ef2f7abbb718cd71a1dfa2ec30c37be497adfad4edad1360a4382e4ad1fb375bb1e32
║  f57cbef4e6e94f303d8f0e7e47e921d3650e59cf9d2aeaf5794d96524f04e3fe78fbb90a05be58f8c7f28c6379b8540e6ac2057ee4f6150aed2db2c122837fef
║  99a9007f5ad7c05a462ec8d1735d54999d7c5db9418ca45eb7f7ee762b48b805d9c9d6976e38ab05e71f0ca6eb7339abd87b3ca90f5f390642a73c52fda0208c
║  e313b0076e742c183d13ea2cec62a5455b3d0170d96f56e82ced9f6c07d8603d41cd6d30f0eac44dac8bea6c0f1086082547098e4175bb3f6961330c6aae6aab
║  04b8b4fa055d93867547be719c7c8686c81c7d9027b2cefab77094212e1415d7d9d232df6de2dc1c6230e68af6d3ed7f9c2ccb1f51430d2bc309a23e36ff370e
║  1c7d18f156a5225b1249817dc378056cdb2aa263bb4cf4fbe7adf595d783574475b3852ff11a7c152f86c4ab39978ca7fc43d7381c65c4ad45537f2e19fa7578
║  243fda9116184f9a7f4be127ec8815173328c0533e2b75405335a0dfa21b5ca4e9a26246f90eacad6cd8e68dbcc34a803df6bfaf123ee897d175678db6df6223
║  067fb6edc6d9e99112c08286772cde39eb696adebd686040bb4da25be86d48777afad350c9a740bbaa3f66e7cce9ffa35fc0f23e74eb56d09d95d234ff75f50c
║  ce5cceefa208830b0a6f5fb34e70a57fc4945894578262fddc30c824a8ccbe919b871acae4ce9df11105dfd19b6520db598f0de08ddb8766388679e84e3b9962
║  3cd91bca6be2c5eb3e5eb0cdddfcbab15d67c4761bb1a0888f742e8531860ff75617e3e8a685df4fc67661df0290a803c7403d05717381e1d64afd829661f3a7
║  3def8fcba506264fc5f4d8acdddeb4d31474efdf56eae509e6a80c07552805a6c961cababdc0bb781d387470964f10162e7969ebdecdbebed53eb6f26ed54c55
║  e1ab2dd57ee0e2a072e9d39d2fd9c7b418cc0d4a64bb3dfd3b0f3d4c5435b12d4f4634932b9dee695ff49ee386d8918cf6fc28d1d31b0f1366258ba7972ecf4b
║  3e953244bb26e809f63ea6b224beef7850cdf80b56021c2ea0887a9f2dea264f6e71949a6a9a44556956fe706ca09bbc80b73a19cddca5297b82e4035927b8c4
║  d019930a33cce36b2c9a5196d3231555eea23e95a0cf11725ee1d764d026810d34b0b091b4e08ddcc5d60550925539a8206d1b3a2cafccddeddb411024e909fd
║  a8573583d2b84571b1d131798f7b569472746da876755d391b057526229b5c7f4b41407726a880dabc1cd31d91cb20d630ec4fa9812c9685734a197f99f81af8
║  73268c992c822c334da778b327242eb735a573ea35bab882c5af2196ddf4abe0a9d9fa7c17344dd2b804a65494731806eaf7c44462c321e868467779690e47de
║  78df4561fdc437b4a23c758fbd4eec3fd9d874c080ba481270a5cdef132cfc5f22c2b89696c34f6f8ee80d8370b6726daff39998379b201889b1411751b4e481
║  b8501f7774d8114447e64a0e5f30a83c2bb345ec8efe836ea6aac2cc15b7b1b13048afa7aee54622704b9e212714a9f6a7918661ae6ccd12316b9427b93a3564
║  4c8ee984f5e2eb87b84eca58165e3ae4cc521a7a7f93b30b74d371beb24458052c68618116dbafe2c0229731c2b45c8cba6921119b87c629a76c34efdfd0f4ce
║  f6ce9d05ae0dc646d3e12c8962dc1968ed64570ab3d1b4d0914925eb916d459eae399c07b19fa177372a79b1085bf9047a17a8d6324f7f1ae22c5fa914240efe
║  1ba6c20a20e0541eca5eec6b2ec528023847397f91c78100a526499360fe65c61f220bdbcb6fe74bd41386a3ebb4e4a1b335a29251f1b56fd28cda06fc81ea53
║  4015f4e8e86eb59f59fe6133ff56d7e9e32115a1dc9e475cbf41f6a8854d320cba38a31c581a6be39dbba078c078065be903ecc08f57ffc7c12dc391f19defa7
║  420c8b3fe8355da6a3b5ae67b9550e6d33ae5d4c99e2c0c40bc10cf0ca4b849ae53e19494a24bedb5b2d12fa78e13ccee71068ad167b14cd3768549b56ebacd1
║  5f393013c5ad0d23ff2e72e82147701074acdc27b5df1229203af7fbec28b532746284e515e73239d8248dd1034d7ca3dcaea2ed053b39ff0662459fd33335d6
║  9934b837a470624d21352094c86defdc7f3d126907252027158d51fa4fda828cfb9010fafddd192c75c13cce2a160411f19a1f3399cb6541cfbd389203024b0e
║  f42b8a4ffd62b75937b4331f763f7024df0150f44494af41b13b033a3e58ffe92ca50e934f02366e07c4eac9a8ba6428572ff1487e3be3345c30f1bcfec0d93b
║  3ca9d53f81af0d88f0d38432202ef5c1cd0fa7cdf370db113c3342f7a6ed0b0f10241fe873898642eb494b2a3557c3846e32c7151f5a22c19ef2d1c7050bcd87
║  255fcd52b3fd5fce888863882d34b1e451f99232306117f9b90f016ff5213f9a4cb019e882b07f931b90c45ffd119386237d966f64866eb2bf329bb47347d8e2
║  724931e516b08e14b352ca5e67f54a4977eda8f7fa35687d9697db2b173c52f722b7eb946a6350adefda53b058658f34412567b577567defe6aff04d14e8a13a
║  70d02b436fff9c1565fcaea353f461b590947d029f9e76bd4dc737a56c8b9986bf4b2b268095e4993b32c80d0f87aa080e2fec5eb0d934a5902f5d7c2e580f7e
║  ce88d4e847863a90223841a754e962680307373568dd7968514ad8400979eeb42e99b56a13e8a6b05acf328bb84357819e6cc79fb79ae2d46b22b6a5ed734b2d
║  d0a2f88dc5de420cb7dbc2012152a5822750105d19352e1dc5953bbfa623c6c59057ed688ab7953aef2fcc9e7df7b39409b40ed2fe9bfeb63646043ae20fab3b
║  7698c0488b697ffcf743d1eb52fbe9ea7ae01053ce74604fdf72257c840dc52f2f2853af817b0245cdcd7a91804a663bda3fac19dc580de87dde80d3af16bbf6
║  7e5e009a1ace4ffa48586e930d24f158e5c4ce180441db5cc85dfe05478faf2de2c24922a2ff844cbb114afc91b6bd94668006a3f5d3040ddf84eb605aa8915b
║  eef2a60120ff4e612dcb7d5a657a0988116800faa04adf639733fdbdeb94e50ee1acd70e32b4af0a2fd4f70b718060a3d6a58f9d00eaec3cbe0deb73f501cd77
║  a9936bec793e06225d53d491cf181a7c2955482bd93979e07fa10cb28542b9334e6dcc65181d4516574dca93b422a6dca213b53c81d5654bb2afbba29cfbef09
║  740d3ed41e5d222940062ca5b882a10fa1e5cef400de9854b008effc6ca47565d2ecf034c5fbb7c29914b06266fb8b861c22523bd87397adca480aed6cfb9d0e
║  ddd575c4d4fd10cc3d6f98c131bb901e845184fb155022270e0766b120b73de186330ae1ff4994e6d1dc17334f8c9b5fc5e14d581b67337a8d44a3c2eadb992b
║  878684d5df74ad2eeb0feafa36e42c0ee9c8114d668c9e2d95c7bfb369834a1d979917ddb232a751d43c67d228362ff724385dbca01258bf1c0764565cbe01ee
║  4f2206e15fde35561c3abfb3b250a6f817d3dda0871bbfd8d0a0e7c5a47ac0692ba726bae36375ef308767101226fb2cd1a5d2726225d811f5064c3a3ff7ad33
║  3044ed239edfdfa04776a844aa24098ed69813cc8352e6dcb30a93c39657ad6eefacda81b734d4e24764e4874d410d2d313592a2d52e51b0de04744b972272f4
║  1f6255fde674072d753c9cd3a86f556e9c13a6180ad22f7dc2933f929158796229619097686701736247dfb9b8cb741fa271482e8272f2350e51051554a29783
║  4ae281aa62c1d87cef2b6a31fd3802460b1ac21b83ad5ff4a5d635370f19d79d505c54347c864630255522a606f0b48d465acad88fcaa94db0d5eeb1d9481c44
║  050b27535b7e8b9eb00124252a525667f614266673a0a8b0d414164c4efcfe08307fbaf2022d42676d8699b7c8d1d4e0f86487a0aab5d8a00000000000000000
║  00000000000000000000000911191f24313738
╚═══ 1 ═══╝
*)
