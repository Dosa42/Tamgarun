(*
UAGL ─ Sha512_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* SHA-512 (model USha512) against FIPS 180-4 (theories/SHA512_Spec.ec): the
   words of a block, the compression function, sha512_init and sha512_update. *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
require import Array80.
require import UAGL_Sem UAGL_Lib SHA512_Spec Sha512_UAGL.

(* ------------------------------------------------------------------------- *)
(* Most significant byte first                                                *)

op bev (l : W8.t list) : int = foldl (fun a b => 256 * a + W8.to_uint b) 0 l.

lemma bev_nil : bev [] = 0.
proof. by []. qed.

lemma bev_rcons l b : bev (rcons l b) = 256 * bev l + W8.to_uint b.
proof. by rewrite /bev foldl_rcons. qed.

lemma bev_bnd l : 0 <= bev l < 256 ^ size l.
proof.
elim/last_ind: l => [| l b ih]; first by rewrite bev_nil.
have /= hb := W8.to_uint_cmp b; rewrite bev_rcons size_rcons exprS 1:size_ge0.
by move: ih; pose k := 256 ^ size l; smt().
qed.

lemma be_wordE l : be_word l = W64.of_int (bev l).
proof. by []. qed.

lemma mbytesS m p n : 0 <= n => mbytes m p (n + 1) = rcons (mbytes m p n) (bat m p n).
proof. by move=> h; rewrite mkseqS. qed.

lemma or8 (r : W64.t) (b : W8.t) :
  to_uint r < 72057594037927936 =>
  to_uint (u_or (u_shl r (W64.of_int 8)) (u_zext8 b)) = 256 * to_uint r + W8.to_uint b.
proof.
move=> hr; have /= h0 := W64.to_uint_cmp r; have /= h1 := W8.to_uint_cmp b.
have ->: u_or (u_shl r (W64.of_int 8)) (u_zext8 b)
         = u_or (W64.of_int (W8.to_uint b)) (W64.of_int (to_uint r * 2 ^ 8)).
+ by rewrite /u_or W64.orwC /u_zext8 -{1}(W64.to_uintK r) shl_of.
by rewrite (or_of _ _ 8) //= to_uint_small /#.
qed.

hoare load64_be_h (_p : W64.t) (_m : global_mem_t) :
  USha512.f_load64_be :
    v_src = _p /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= W64.modulus
    ==>
    res = be_word (mbytes _m (to_uint _p) 8) /\ Glob.mem = _m /\ UGhost.safe.
proof.
proc; wp.
while (v_src = _p /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= 18446744073709551616 /\
       to_uint v_i <= 8 /\ to_uint v_r = bev (mbytes _m (to_uint _p) (to_uint v_i))); last first.
+ auto => /> &hr hs hp; split; first by rewrite mkseq0.
  move=> safe i r hn _ hi h; have e: to_uint i = 8 by move: hn; rewrite ltc //; smt().
  by rewrite be_wordE -e -h W64.to_uintK.
auto => /> &hr hs hp hi h hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}.
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
have hr: to_uint v_r{hr} < 72057594037927936.
+ rewrite h; have hb := bev_bnd (mbytes _m (to_uint _p) (to_uint v_i{hr})).
  have hz: 256 ^ size (mbytes _m (to_uint _p) (to_uint v_i{hr})) <= 256 ^ 7.
  + by apply ler_weexpn2l => //; rewrite size_mkseq /#.
  by move: hz => /= /#.
rewrite ei addr8 1:/# or8 1:// mbytesS 1:/# bev_rcons h /bat; smt().
qed.

lemma load64_be_ll : islossless USha512.f_load64_be.
proof.
proc; wp; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

(* m is m0 with the bytes l at p                                             *)
op put (m0 m : global_mem_t) (p : int) (l : W8.t list) =
  forall x, m.[x] = if p <= x < p + size l then nth W8.zero l (x - p) else m0.[x].

lemma size_be n x : 0 <= n => size (be_bytes n x) = n.
proof. by move=> h; rewrite size_mkseq /#. qed.

lemma be_byte (u : W64.t) (i : int) (J : W64.t) :
  0 <= i < 8 => to_uint J = 56 - 8 * i =>
  u_trunc8 (u_and (u_shr u J) (W64.of_int 255)) = nth W8.zero (be_bytes 8 (to_uint u)) i.
proof.
move=> hi hJ; have /= h0 := W64.to_uint_cmp u; rewrite nth_mkseq //= -{1}(W64.to_uintK u) -(W64.to_uintK J) hJ.
rewrite shr_of 1:/# 1:/#.
have ->: 2 ^ (56 - 8 * i) = 256 ^ (7 - i) by rewrite (_ : 256 = 2 ^ 8) // -exprM; congr; ring.
have h1: 0 <= to_uint u %/ 256 ^ (7 - i) < 18446744073709551616.
+ split => [| _]; first by apply divz_ge0; [apply expr_gt0 | smt()].
  by apply (ler_lt_trans (to_uint u)); [apply leq_div; [smt() | apply expr_ge0] | smt()].
by rewrite trunc8_and.
qed.

hoare store64_be_h (_p _u : W64.t) (_m : global_mem_t) :
  USha512.f_store64_be :
    v_dst = _p /\ v_u = _u /\ Glob.mem = _m /\ UGhost.safe /\ to_uint _p + 8 <= W64.modulus
    ==>
    put _m Glob.mem (to_uint _p) (be_bytes 8 (to_uint _u)) /\ UGhost.safe.
proof.
proc.
while (v_dst = _p /\ v_u = _u /\ UGhost.safe /\ to_uint _p + 8 <= 18446744073709551616 /\
       to_uint v_i <= 8 /\
       (forall x, Glob.mem.[x] = if to_uint _p <= x < to_uint _p + to_uint v_i
                                 then nth W8.zero (be_bytes 8 (to_uint _u)) (x - to_uint _p) else _m.[x])); last first.
+ auto => /> &hr hs hp; split; first by smt().
  move=> mem safe i hn _ hi h; have e: to_uint i = 8 by move: hn; rewrite ltc //; smt().
  by move=> x; rewrite h e size_be.
auto => /> &hr hs hp hi h hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
have h0 := W64.to_uint_cmp v_i{hr}; have h1 := W64.to_uint_cmp _p.
have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
have em: to_uint (u_sub (W64.of_int 56) (u_mul (W64.of_int 8) v_i{hr})) = 56 - 8 * to_uint v_i{hr}.
+ have e8: to_uint (u_mul (W64.of_int 8) v_i{hr}) = 8 * to_uint v_i{hr} by rewrite mulc //; smt().
  by rewrite usubv e8 to_uint_small //; smt().
rewrite ei addr8 1:/# (be_byte _ _ _ _ em) 1:/#.
split; first by smt().
split; first by smt().
by move=> x; rewrite storeW8E get_setE h; smt().
qed.

lemma store64_be_ll : islossless USha512.f_store64_be.
proof.
proc; while (to_uint v_i <= 8) (8 - to_uint v_i).
+ move=> z; auto => /> &hr hi hlt; have hi': to_uint v_i{hr} < 8 by move: hlt; rewrite ltc //; smt().
  by rewrite uaddc //; smt().
by auto => /> i h1 h2; rewrite ltc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Rotations, the message schedule and the rounds                             *)

lemma rotrE (x : W64.t) (n : int) :
  0 < n < 64 => u_or (u_shr x (W64.of_int n)) (u_shl x (u_sub (W64.of_int 64) (W64.of_int n))) = ROTR n x.
proof.
move=> hn; have e1 := to_uint_small n _; 1: smt().
have e2: to_uint (u_sub (W64.of_int 64) (W64.of_int n)) = 64 - n.
+ by rewrite usubv e1 (to_uint_small 64) //#.
by rewrite /u_or /u_shr /u_shl /ROTR e2 e1 !pmod_small 1,2:/#.
qed.

lemma shrE (x : W64.t) (n : int) : 0 <= n < 64 => u_shr x (W64.of_int n) = SHR n x.
proof. by move=> hn; rewrite /u_shr /SHR to_uint_small 1:/# pmod_small. qed.

phoare rotr_ph (_x : W64.t) (_n : int) :
  [ USha512.f_sha512_rotr :
    v_x = _x /\ v_n = W64.of_int _n /\ 0 < _n < 64 ==> res = ROTR _n _x ] = 1%r.
proof. by proc; auto => /> h0 h1; rewrite rotrE. qed.

lemma sched0 M : sched M 0 = [].
proof. by rewrite /sched iteri0. qed.

lemma schedS M n :
  0 <= n =>
  sched M (n + 1) = rcons (sched M n)
    (if n < 16 then M n
     else sigma1 (nth W64.zero (sched M n) (n - 2)) + nth W64.zero (sched M n) (n - 7)
          + sigma0 (nth W64.zero (sched M n) (n - 15)) + nth W64.zero (sched M n) (n - 16)).
proof. by move=> hn; rewrite /sched iteriS. qed.

lemma size_sched M n : 0 <= n => size (sched M n) = n.
proof.
elim: n => [| n hn ih]; first by rewrite sched0.
by rewrite schedS // size_rcons ih.
qed.

(* the first words of w are the list l                                       *)
op warr (w : W64.t Array80.t) (l : W64.t list) = forall j, 0 <= j < size l => w.[j] = nth W64.zero l j.

lemma warrS w l v : size l < 80 => warr w l => warr (w.[size l <- v]) (rcons l v).
proof.
move=> h hw j; rewrite size_rcons => hj; rewrite Array80.get_setE 1:/# nth_rcons.
by case: (j = size l) => hjs /=; [rewrite ifF 1:/# | rewrite ifT 1:/# hw /#].
qed.

lemma warr_schedS M w n v :
  0 <= n < 80 => warr w (sched M n) =>
  v = (if n < 16 then M n
       else sigma1 (nth W64.zero (sched M n) (n - 2)) + nth W64.zero (sched M n) (n - 7)
            + sigma0 (nth W64.zero (sched M n) (n - 15)) + nth W64.zero (sched M n) (n - 16)) =>
  warr (w.[n <- v]) (sched M (n + 1)).
proof.
move=> hn hw ->; rewrite schedS 1:/#; have e := size_sched M n _; 1: smt().
by rewrite -{1}e; apply warrS => //; rewrite e /#.
qed.

(* the eight words at p                                                      *)
op hv_at (m : global_mem_t) (p : int) : hv =
  (loadW64 m p, loadW64 m (p + 8), loadW64 m (p + 16), loadW64 m (p + 24),
   loadW64 m (p + 32), loadW64 m (p + 40), loadW64 m (p + 48), loadW64 m (p + 56)).

op [opaque] hvis (m : global_mem_t) (p : int) (H : hv) = hv_at m p = H.

lemma hv_ext m m' p :
  (forall x, p <= x < p + 64 => m'.[x] = m.[x]) => hv_at m' p = hv_at m p.
proof.
move=> h; have e: forall k, 0 <= k <= 56 => loadW64 m' (p + k) = loadW64 m (p + k).
+ by move=> k hk; apply loadW64_ext => x hx; apply h => /#.
rewrite /hv_at; have /= -> := e 0 _; first by done.
by rewrite !e.
qed.

lemma addr64i (p : W64.t) (i : int) :
  0 <= i => to_uint p + 8 * i < 18446744073709551616 => u_addr64 p (W64.of_int i) = to_uint p + 8 * i.
proof.
move=> hi h; have /= h0 := W64.to_uint_cmp p.
have e: to_uint (W64.of_int i `<<<` 3) = 8 * i.
+ by rewrite W64.to_uint_shl //= to_uint_small 1:/# pmod_small /#.
by rewrite /u_addr64 W64.to_uintD_small e //= /#.
qed.

(* the table of the constants, filled by sha512_k_init                        *)
abbrev pK = to_uint a_sha512_K.
op [opaque] kc (t : int) : W64.t = W64.of_int (nth 0 K512 t).
op [opaque] ktab (m : global_mem_t) =
  pK + 640 <= 18446744073709551616 /\ forall t, 0 <= t < 80 => loadW64 m (pK + 8 * t) = kc t.

lemma ktab_ext m m' : (forall x, pK <= x < pK + 640 => m'.[x] = m.[x]) => ktab m => ktab m'.
proof.
rewrite /ktab => h [hp hk]; split => // t ht.
by rewrite -(hk _ ht); apply loadW64_ext => x hx; apply h => /#.
qed.

lemma ktabP m t :
  ktab m => 0 <= to_uint t < 80 =>
  loadW64 m (u_addr64 a_sha512_K t) = kc (to_uint t).
proof. by rewrite /ktab => [#] hp hk ht; rewrite -(W64.to_uintK t) addr64i 1,2:/# W64.to_uintK hk. qed.

(* the words of the block at b                                               *)
op mblk (m : global_mem_t) (b : int) (t : int) : W64.t = be_word (mbytes m (b + 8 * t) 8).

op rounds (M : int -> W64.t) (H : hv) (n : int) : hv = iteri n (round (sched M 80)) H.

lemma rounds0 M H : rounds M H 0 = H.
proof. by rewrite /rounds iteri0. qed.

lemma roundsS M H n : 0 <= n => rounds M H (n + 1) = round (sched M 80) n (rounds M H n).
proof. by move=> hn; rewrite /rounds iteriS. qed.


(* eight additions in place                                                  *)
op [opaque] addst (m : global_mem_t) (p i : int) (v : W64.t) : global_mem_t =
  storeW64 m (p + i) (loadW64 m (p + i) + v).

lemma addstE m p i v : storeW64 m (p + i) (u_add (loadW64 m (p + i)) v) = addst m p i v.
proof. by rewrite /addst. qed.

lemma addst_eq m p i v : loadW64 (addst m p i v) (p + i) = v + loadW64 m (p + i).
proof. by rewrite /addst store_load64_eq W64.WRingA.addrC. qed.

lemma addst_neq m p i j v :
  i + 8 <= j \/ j + 8 <= i => loadW64 (addst m p i v) (p + j) = loadW64 m (p + j).
proof. by move=> h; rewrite /addst; apply loadW64_ext => x hx; rewrite get_sto64 ifF 1:/#. qed.

lemma addst_fr m0 m p i v : 0 <= i <= 56 => frameN m0 m p 64 => frameN m0 (addst m p i v) p 64.
proof. by move=> hi h x hx; rewrite /addst get_sto64 ifF 1:/# h. qed.

lemma hv_at0 m p : hv_at m p =
  (loadW64 m (p + 0), loadW64 m (p + 8), loadW64 m (p + 16), loadW64 m (p + 24),
   loadW64 m (p + 32), loadW64 m (p + 40), loadW64 m (p + 48), loadW64 m (p + 56)).
proof. by []. qed.

lemma addst_hv m p a b c d e f g h :
  let m' = addst (addst (addst (addst (addst (addst (addst (addst m p 0 a) p 8 b) p 16 c) p 24 d) p 32 e) p 40 f)
             p 48 g) p 56 h in
  hv_at m' p = addhv (a, b, c, d, e, f, g, h) (hv_at m p) /\ frameN m m' p 64.
proof.
move=> m'; split; last by rewrite /m'; do 8! (apply addst_fr => //).
by rewrite !hv_at0 /m' !(addst_eq, addst_neq).
qed.

(* one round in the operations of the program                                *)
op pT1 (e f g h k w : W64.t) : W64.t =
  u_add (u_add (u_add (u_add h (u_xor (u_xor (ROTR 14 e) (ROTR 18 e)) (ROTR 41 e)))
                      (u_xor (u_and e f) (u_and (u_not e) g))) k) w.
op pT2 (a b c : W64.t) : W64.t =
  u_add (u_xor (u_xor (ROTR 28 a) (ROTR 34 a)) (ROTR 39 a)) (u_xor (u_xor (u_and a b) (u_and a c)) (u_and b c)).

lemma roundE w t a b c d e f g h :
  round w t (a, b, c, d, e, f, g, h)
  = (u_add (pT1 e f g h (kc t) (nth W64.zero w t)) (pT2 a b c), a, b, c,
     u_add d (pT1 e f g h (kc t) (nth W64.zero w t)), e, f, g).
proof.
rewrite /round /kc /=; move: (nth 0 K512 t) => k.
by rewrite /pT1 /pT2 /Sigma0 /Sigma1 /Ch /Maj /u_add /u_xor /u_and /u_not.
qed.

hoare compress_h (_s _b _sp : W64.t) (_m : global_mem_t) :
  USha512.f_sha512_compress :
    v_st = _s /\ v_block = _b /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\ ktab _m /\
    to_uint _s + 64 <= W64.modulus /\ to_uint _b + 128 <= W64.modulus
    ==>
    hvis Glob.mem (to_uint _s) (compress (hv_at _m (to_uint _s)) (mblk _m (to_uint _b))) /\
    frameN _m Glob.mem (to_uint _s) 64 /\ UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
pose M := mblk _m (to_uint _b); pose H := hv_at _m (to_uint _s).
seq 22 : (v_st = _s /\ v_block = _b /\ Glob.mem = _m /\ v_fp = u_sub _sp (W64.of_int 816) /\ UGhost.safe /\ ktab _m /\
          to_uint _s + 64 <= 18446744073709551616 /\ warr v_w (sched M 16)).
+ while (v_st = _s /\ v_block = _b /\ Glob.mem = _m /\ v_fp = u_sub _sp (W64.of_int 816) /\ UGhost.safe /\ ktab _m /\
         to_uint _s + 64 <= 18446744073709551616 /\ to_uint _b + 128 <= 18446744073709551616 /\
         to_uint v_t <= 16 /\ warr v_w (sched M (to_uint v_t))); last first.
  + auto => /> &hr hs hk hsb hbb; split; first by rewrite sched0 => j /= /#.
    move=> safe t w hn _ hi hw; have e: to_uint t = 16 by move: hn; rewrite ltc //; smt().
    by move: hw; rewrite e.
  wp; ecall (load64_be_h (u_lea8 _b (u_mul (W64.of_int 8) v_t)) _m).
  auto => /> &hr hs hk hsb hbb ht hw hlt; have ht': to_uint v_t{hr} < 16 by move: hlt; rewrite ltc //; smt().
  have [h1 [h2 h3]] := lea_bytes _b v_t{hr} 8 16 _ _ _; 1..3: smt(W64.to_uint_cmp).
  have h0 := W64.to_uint_cmp v_t{hr}.
  have ei: to_uint (u_add v_t{hr} W64.one) = to_uint v_t{hr} + 1 by rewrite uaddc //; smt().
  rewrite h2 h3 ei /=; split; first by smt().
  move=> _ _ _ safe _; split; first by smt().
  split; first by smt().
  by apply (warr_schedS M _ _ _ _ hw); [smt() | rewrite ifT].
seq 2 : (v_st = _s /\ v_block = _b /\ Glob.mem = _m /\ v_fp = u_sub _sp (W64.of_int 816) /\ UGhost.safe /\ ktab _m /\
         to_uint _s + 64 <= 18446744073709551616 /\ warr v_w (sched M 80)).
+ while (v_st = _s /\ v_block = _b /\ Glob.mem = _m /\ v_fp = u_sub _sp (W64.of_int 816) /\ UGhost.safe /\ ktab _m /\
         to_uint _s + 64 <= 18446744073709551616 /\
         16 <= to_uint v_t <= 80 /\ warr v_w (sched M (to_uint v_t))); last first.
  + auto => /> &hr hs hk hsb hw safe t w hn _ hi0 hi hw'; have e: to_uint t = 80 by move: hn; rewrite ltc //; smt().
    by move: hw'; rewrite e.
  inline *; auto => /> &hr hs hk hsb ht0 ht hw hlt.
  have ht': to_uint v_t{hr} < 80 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_t{hr} W64.one) = to_uint v_t{hr} + 1 by rewrite uaddc //; smt().
  have es: forall c, 0 <= c <= 16 => to_uint (u_sub v_t{hr} (W64.of_int c)) = to_uint v_t{hr} - c by smt(subc).
  rewrite !es // ei !rotrE // !shrE //; split; first by smt().
  split; first by smt().
  apply (warr_schedS M _ _ _ _ hw); 1: smt().
  have el: forall c, 1 <= c <= 16 =>
             v_w{hr}.[to_uint v_t{hr} - c] = nth W64.zero (sched M (to_uint v_t{hr})) (to_uint v_t{hr} - c).
  + by move=> c hc; apply hw; rewrite size_sched /#.
  by rewrite ifF 1:/# !el // /sigma1 /sigma0 /u_add /u_xor.
seq 18 : (v_st = _s /\ Glob.mem = _m /\ v_fp = u_sub _sp (W64.of_int 816) /\ UGhost.safe /\
          to_uint _s + 64 <= 18446744073709551616 /\ (v_a, v_b, v_c, v_d, v_e, v_f, v_g, v_h) = rounds M H 80).
+ while (v_st = _s /\ Glob.mem = _m /\ v_fp = u_sub _sp (W64.of_int 816) /\ UGhost.safe /\ ktab _m /\
         to_uint _s + 64 <= 18446744073709551616 /\ warr v_w (sched M 80) /\
         to_uint v_t <= 80 /\ (v_a, v_b, v_c, v_d, v_e, v_f, v_g, v_h) = rounds M H (to_uint v_t)); last first.
  + auto => /> &hr hs hk hsb hw; rewrite rounds0 !addr64i 1..16:/# /H /hv_at /=.
    move=> safe a b c d e f g h t hn _ hi; have ->: to_uint t = 80 by move: hn; rewrite ltc //; smt().
    by [].
  inline *; auto => /> &hr hs hk hsb hw ht hr hlt.
  have ht': to_uint v_t{hr} < 80 by move: hlt; rewrite ltc //; smt().
  have h0 := W64.to_uint_cmp v_t{hr}.
  have ei: to_uint (u_add v_t{hr} W64.one) = to_uint v_t{hr} + 1 by rewrite uaddc //; smt().
  rewrite ei ktabP 1:// 1:/# !rotrE // hw ?size_sched 1..2:/# roundsS 1:/# -hr roundE /=.
  by rewrite /pT1 /pT2 /=; smt().
auto => /> &hr hs hsb hr.
rewrite !addr64i 1..16:/# !addstE /=.
rewrite /hvis; have [-> hf] := addst_hv _m (to_uint _s) v_a{hr} v_b{hr} v_c{hr} v_d{hr} v_e{hr} v_f{hr} v_g{hr} v_h{hr}.
split; first by rewrite hr.
by split; [apply hf | rewrite /u_add /u_sub; ring].
qed.

lemma compress_ll : islossless USha512.f_sha512_compress.
proof.
have st: forall (t : W64.t) (n : int), 0 <= n < 9223372036854775807 => to_uint t <= n => u_lt t (W64.of_int n) =>
           to_uint (u_add t W64.one) <= n /\ n - to_uint (u_add t W64.one) < n - to_uint t.
+ by move=> t n hn ht hlt; have := step_ok t n hn _ hlt; smt(W64.to_uint_cmp).
have en: forall (t : W64.t) (n : int), 0 <= n < 9223372036854775807 => to_uint t <= n => n - to_uint t <= 0 => ! u_lt t (W64.of_int n).
+ by move=> t n hn ht h; rewrite ltc; smt().
proc; seq 22 : true => //; last first.
+ seq 2 : true => //; last first.
  + seq 18 : true => //; last by auto.
    while (to_uint v_t <= 80) (80 - to_uint v_t); last by auto => /> t ht h; apply en.
    by move=> z; inline *; auto => /> &hr ht hlt; apply st.
  while (to_uint v_t <= 80) (80 - to_uint v_t); last by auto => /> t ht h; apply en.
  by move=> z; inline *; auto => /> &hr ht hlt; apply st.
+ while (to_uint v_t <= 16) (16 - to_uint v_t); last by auto => /> t ht h; apply en.
  by move=> z; wp; call load64_be_ll; auto => /> &hr ht hlt; apply st.
qed.

phoare compress_ph (_s _b _sp : W64.t) (_m : global_mem_t) :
  [ USha512.f_sha512_compress :
    v_st = _s /\ v_block = _b /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\ ktab _m /\
    to_uint _s + 64 <= W64.modulus /\ to_uint _b + 128 <= W64.modulus
    ==>
    hvis Glob.mem (to_uint _s) (compress (hv_at _m (to_uint _s)) (mblk _m (to_uint _b))) /\
    frameN _m Glob.mem (to_uint _s) 64 /\ UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq compress_ll (compress_h _s _b _sp _m). qed.

(* ------------------------------------------------------------------------- *)
(* Blocks of a byte string                                                    *)

lemma sched_ext M M' n :
  0 <= n => (forall t, 0 <= t < 16 => M t = M' t) => sched M n = sched M' n.
proof.
move=> hn h; elim: n hn => [| n hn ih]; first by rewrite !sched0.
rewrite !schedS // ih; congr; case: (n < 16) => // hlt; by apply h.
qed.

lemma compress_ext H M M' : (forall t, 0 <= t < 16 => M t = M' t) => compress H M = compress H M'.
proof. by move=> h; rewrite /compress (sched_ext M M'). qed.

lemma hblocks0 p : hblocks p 0 = hv_of (map W64.of_int H512).
proof. by rewrite /hblocks iteri0. qed.

lemma hblocksS p n : 0 <= n => hblocks p (n + 1) = compress (hblocks p n) (msgw p n).
proof. by move=> hn; rewrite /hblocks iteriS. qed.

lemma nth_msg (p : W8.t list) o j : 0 <= o => 0 <= j < 8 => nth W8.zero (take 8 (drop o p)) j = nth W8.zero p (o + j).
proof. by move=> ho hj; rewrite nth_take // 1:/# nth_drop // /#. qed.

lemma size_msg (p : W8.t list) o : 0 <= o => o + 8 <= size p => size (take 8 (drop o p)) = 8.
proof. by move=> ho hs; rewrite size_take // size_drop //; smt(). qed.

lemma msgw_ext p p' i :
  0 <= i => 128 * i + 128 <= size p => 128 * i + 128 <= size p' =>
  (forall j, 0 <= j < 128 => nth W8.zero p (128 * i + j) = nth W8.zero p' (128 * i + j)) =>
  forall t, 0 <= t < 16 => msgw p i t = msgw p' i t.
proof.
move=> hi hs hs' h t ht; rewrite /msgw; congr; apply (eq_from_nth W8.zero).
+ by rewrite !size_msg /#.
move=> j; rewrite size_msg 1,2:/# => hj; rewrite !nth_msg 1..4:/#.
by have := h (8 * t + j) _; smt().
qed.

lemma hblocks_ext p p' n :
  0 <= n => 128 * n <= size p => 128 * n <= size p' =>
  (forall j, 0 <= j < 128 * n => nth W8.zero p j = nth W8.zero p' j) =>
  hblocks p n = hblocks p' n.
proof.
elim: n => [| n hn ih] hs hs' h; first by rewrite !hblocks0.
rewrite !hblocksS // ih 1,2:/#; first by move=> j hj; apply h => /#.
by apply compress_ext; apply msgw_ext => //; [smt() | smt() | move=> j hj; apply h => /#].
qed.

(* the block at b holds block i of p                                         *)
lemma mblk_msg m b p i :
  0 <= i => 128 * i + 128 <= size p =>
  (forall j, 0 <= j < 128 => m.[b + j] = nth W8.zero p (128 * i + j)) =>
  forall t, 0 <= t < 16 => mblk m b t = msgw p i t.
proof.
move=> hi hs h t ht; rewrite /mblk /msgw; congr; apply (eq_from_nth W8.zero).
+ by rewrite size_mkseq size_msg /#.
move=> j; rewrite size_mkseq => hj; rewrite nth_mkseq 1:/# nth_msg 1,2:/# /= /bat /loadW8.
by have := h (8 * t + j) _; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* The state after the bytes L: the hash value of the full blocks, the rest  *)

op [opaque] sst (m : global_mem_t) (s : int) (L : W8.t list) =
  hv_at m s = hblocks L (size L %/ 128) /\
  forall j, 0 <= j < size L %% 128 => m.[s + 64 + j] = nth W8.zero L (128 * (size L %/ 128) + j).

lemma sst0 m s : hv_at m s = hv_of (map W64.of_int H512) => sst m s [].
proof. by move=> h; rewrite /sst /= hblocks0 h /= => j hj; smt(). qed.

lemma sst_ext m m' s L :
  (forall x, s <= x < s + 192 => m'.[x] = m.[x]) => sst m s L => sst m' s L.
proof.
rewrite /sst => h [h1 h2]; split; first by rewrite -h1; apply hv_ext => x hx; apply h => /#.
by move=> j hj; rewrite -(h2 j hj) h /#.
qed.

lemma hv_sto8 m s x v : s + 64 <= x => hv_at (storeW8 m x v) s = hv_at m s.
proof. by move=> h; apply hv_ext => y hy; rewrite storeW8E get_setE ifF 1:/#. qed.

lemma sst_push m s L b :
  sst m s L => size L %% 128 < 127 => sst (storeW8 m (s + 64 + size L %% 128) b) s (rcons L b).
proof.
rewrite /sst size_rcons => [[h1 h2]] hr; have h0 := size_ge0 L.
have eq: (size L + 1) %/ 128 = size L %/ 128 by smt().
have er: (size L + 1) %% 128 = size L %% 128 + 1 by smt().
rewrite eq er hv_sto8 1:/# h1; split.
+ by apply hblocks_ext; rewrite ?size_rcons; [smt() | smt() | smt() | move=> j hj; rewrite nth_rcons ifT /#].
move=> j hj; rewrite storeW8E get_setE nth_rcons.
case: (j = size L %% 128) => hjr; first by rewrite ifT 1:/# ifF 1:/# ifT /#.
by rewrite ifF 1:/# ifT 1:/# h2 /#.
qed.

lemma sst_block m m' s L b :
  sst m s L => size L %% 128 = 127 =>
  hvis m' s (compress (hv_at (storeW8 m (s + 64 + size L %% 128) b) s)
                 (mblk (storeW8 m (s + 64 + size L %% 128) b) (s + 64))) =>
  sst m' s (rcons L b).
proof.
rewrite /sst /hvis size_rcons => [[h1 h2]] hr ->; have h0 := size_ge0 L.
have eq: (size L + 1) %/ 128 = size L %/ 128 + 1 by smt().
have er: (size L + 1) %% 128 = 0 by smt().
rewrite eq er; split; last by smt().
rewrite hv_sto8 1:/# h1 hblocksS 1:/#.
rewrite (hblocks_ext (rcons L b) L) ?size_rcons 1..3:/#; first by move=> j hj; rewrite nth_rcons ifT /#.
apply compress_ext; apply mblk_msg; first 2 by rewrite ?size_rcons /#.
move=> j hj; rewrite storeW8E get_setE nth_rcons.
case: (j = 127) => hjr; first by rewrite ifT 1:/# ifF 1:/# ifT /#.
by rewrite ifF 1:/# ifT 1:/# h2 /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Padding                                                                    *)

op npad (r : int) : int = if r < 112 then 1 else 2.

lemma size_pad M : size (pad M) = 128 * (size M %/ 128 + npad (size M %% 128)).
proof.
have h0 := size_ge0 M; rewrite /pad !size_cat /= size_nseq size_be // /npad; smt().
qed.

(* byte 128 q + j of the padded message, q = |M| / 128                       *)
lemma nth_pad M j :
  let q = size M %/ 128 in let r = size M %% 128 in
  0 <= j < 128 * npad r =>
  nth W8.zero (pad M) (128 * q + j)
  = if j < r then nth W8.zero M (128 * q + j)
    else if j = r then W8.of_int 128
    else if j < 128 * npad r - 16 then W8.zero
    else nth W8.zero (be_bytes 16 (8 * size M)) (j - (128 * npad r - 16)).
proof.
move=> q r hj; have h0 := size_ge0 M; have e: size M = 128 * q + r by smt().
have ek: max 0 ((111 - size M) %% 128) = 128 * npad r - 17 - r by rewrite /npad; smt().
have es: size (M ++ W8.of_int 128 :: nseq ((111 - size M) %% 128) W8.zero) = 128 * q + 128 * npad r - 16.
+ by rewrite size_cat /= size_nseq ek /#.
rewrite /pad nth_cat es; case: (j < r) => h1; first by rewrite ifT 1:/# nth_cat ifT /#.
case: (j = r) => h2; first by rewrite ifT 1:/# nth_cat ifF 1:/# /= ifT /#.
case: (j < 128 * npad r - 16) => h3; last by rewrite ifF 1:/#; congr; smt().
by rewrite ifT 1:/# nth_cat ifF 1:/# /= ifF 1:/# nth_nseq /#.
qed.

(* the length: two words, most significant first                             *)
lemma be16 x j :
  0 <= x < 18446744073709551616 * 18446744073709551616 => 0 <= j < 16 =>
  nth W8.zero (be_bytes 16 x) j
  = if j < 8 then nth W8.zero (be_bytes 8 (x %/ 18446744073709551616)) j
    else nth W8.zero (be_bytes 8 (x %% 18446744073709551616)) (j - 8).
proof.
move=> hx hj; rewrite nth_mkseq //=; case: (j < 8) => h; rewrite nth_mkseq 1:/# /=.
+ have ->: 256 ^ (15 - j) = 18446744073709551616 * 256 ^ (7 - j).
  + by rewrite (_ : 18446744073709551616 = 256 ^ 8) // -exprD_nneg 1,2:/#; congr; ring.
  by rewrite divzMr //; apply expr_ge0.
have ->: 7 - (j - 8) = 15 - j by ring.
rewrite -W8.of_int_mod -(W8.of_int_mod (_ %% _ %/ _)); congr => /=.
have h1: 0 < 256 ^ (15 - j) by apply expr_gt0.
have e: 18446744073709551616 = 256 ^ (j - 7) * 256 ^ (15 - j).
+ by rewrite (_ : 18446744073709551616 = 256 ^ 8) // -exprD_nneg 1,2:/#; congr; ring.
have d: 256 ^ (j - 7) = 256 * 256 ^ (j - 8) by rewrite -exprS 1:/#; congr; ring.
have ex: x = x %/ 18446744073709551616 * 256 ^ (j - 7) * 256 ^ (15 - j) + x %% 18446744073709551616.
+ by rewrite -mulrA -e -divz_eq.
rewrite {1}ex divzMDl 1:/#.
rewrite d (_ : x %/ 18446744073709551616 * (256 * 256 ^ (j - 8)) = x %/ 18446744073709551616 * 256 ^ (j - 8) * 256) 1:#ring.
by rewrite modzMDl.
qed.

(* the digest of M, when P holds the last npad (|M| mod 128) blocks           *)
lemma pad_blocks M (P : int -> W8.t) (H1 H2 : hv) :
  let q = size M %/ 128 in let r = size M %% 128 in
  (forall j, 0 <= j < 128 * npad r => P j = nth W8.zero (pad M) (128 * q + j)) =>
  H1 = compress (hblocks M q) (fun t => be_word (mkseq (fun k => P (8 * t + k)) 8)) =>
  H2 = (if npad r = 1 then H1 else compress H1 (fun t => be_word (mkseq (fun k => P (128 + 8 * t + k)) 8))) =>
  SHA512 M = hv_bytes H2.
proof.
move=> q r hP e1 e2; have h0 := size_ge0 M; have hz := size_pad M.
have hq: 0 <= q by smt().
have hw: forall i, 0 <= i < npad r => forall t, 0 <= t < 16 =>
           be_word (mkseq (fun k => P (128 * i + 8 * t + k)) 8) = msgw (pad M) (q + i) t.
+ move=> i hi t ht; rewrite /msgw; congr; apply (eq_from_nth W8.zero).
  + by rewrite size_mkseq size_msg /#.
  move=> j; rewrite size_mkseq => hj; rewrite nth_mkseq 1:/# nth_msg 1,2:/# /= hP 1:/#.
  by congr; smt().
have eq: hblocks (pad M) q = hblocks M q.
+ apply hblocks_ext; [smt() | smt() | smt() | move=> j hj].
  by rewrite /pad -catA nth_cat ifT /#.
have e1': H1 = hblocks (pad M) (q + 1).
+ by rewrite e1 hblocksS // eq; apply compress_ext => t ht /=; have /= := hw 0 _ t ht; [smt() | done].
rewrite /SHA512 /= hz mulKz // -/q -/r; congr; rewrite e2.
case: (npad r = 1) => hn; first by rewrite hn e1'.
have ->: npad r = 1 + 1 by smt().
rewrite addzA hblocksS 1:/# -e1'; apply compress_ext => t ht /=.
by have /= -> := hw 1 _ t ht; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* sha512_k_init, sha512_init                                                 *)

op [opaque] ktn (m0 m : global_mem_t) (n : int) =
  (forall t, 0 <= t < n => loadW64 m (pK + 8 * t) = kc t) /\ frameN m0 m pK 648.

lemma ktn0 m : ktn m m 0.
proof. by rewrite /ktn; split => [t ht | x hx //]; smt(). qed.

lemma ktnS m0 m n v :
  pK + 648 <= 18446744073709551616 => 0 <= n < 80 => v = kc n =>
  ktn m0 m n => ktn m0 (storeW64 m (u_addr64 a_sha512_K (W64.of_int n)) v) (n + 1).
proof.
move=> hp hn ->; rewrite /ktn addr64i 1,2:/# => [[h1 h2]]; split => [t ht | x hx].
+ case: (t = n) => [-> | hne]; first by rewrite store_load64_eq.
  by rewrite store_load64_neq 1:/# h1 /#.
by rewrite get_sto64 ifF 1:/# h2.
qed.

hoare k_init_h (_m : global_mem_t) :
  USha512.f_sha512_k_init :
    Glob.mem = _m /\ UGhost.safe /\ pK + 648 <= W64.modulus
    ==> ktab Glob.mem /\ frameN _m Glob.mem pK 648 /\ UGhost.safe.
proof.
proc; wp; skip => |> &hr hs hp.
have e: to_uint a_sha512_K_ready = pK + 640.
+ by rewrite /a_sha512_K_ready W64.to_uintD_small to_uint_small //=; smt(W64.to_uint_cmp).
have hz: forall m, ktn _m m 80 =>
           ktab (storeW64 m (to_uint a_sha512_K_ready) W64.one) /\
           frameN _m (storeW64 m (to_uint a_sha512_K_ready) W64.one) pK 648.
+ move=> m; rewrite /ktn /ktab e => [[h1 h2]]; split; last by move=> x hx; rewrite get_sto64 ifF 1:/# h2.
  split; first by apply (lez_trans (pK + 648)); [rewrite lez_add2l | apply hp].
  by move=> t ht; rewrite store_load64_neq 1:/# h1.
apply hz.
apply (ktnS _ _ 79) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 78) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 77) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 76) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 75) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 74) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 73) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 72) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 71) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 70) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 69) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 68) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 67) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 66) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 65) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 64) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 63) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 62) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 61) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 60) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 59) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 58) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 57) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 56) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 55) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 54) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 53) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 52) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 51) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 50) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 49) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 48) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 47) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 46) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 45) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 44) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 43) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 42) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 41) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 40) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 39) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 38) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 37) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 36) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 35) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 34) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 33) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 32) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 31) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 30) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 29) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 28) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 27) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 26) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 25) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 24) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 23) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 22) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 21) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 20) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 19) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 18) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 17) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 16) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 15) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 14) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 13) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 12) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 11) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 10) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 9) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 8) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 7) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 6) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 5) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 4) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 3) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 2) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 1) => //; first by rewrite /kc /K512.
apply (ktnS _ _ 0) => //; first by rewrite /kc /K512.
by apply ktn0.
qed.

(* ------------------------------------------------------------------------- *)
(* The state after the bytes L, with the counters                            *)

lemma ld32_ext (m m' : global_mem_t) (p : int) :
  (forall x, p <= x < p + 4 => m.[x] = m'.[x]) => loadW32 m p = loadW32 m' p.
proof. by move=> h; rewrite /loadW32; congr; apply W4u8.Pack.init_ext => i hi /=; apply h => /#. qed.

(* loads and stores at constant offsets                                      *)
lemma ld_eq64 m p i w : loadW64 (storeW64 m (p + i) w) (p + i) = w.
proof. by apply store_load64_eq. qed.

lemma ld_eq32 m p i w : loadW32 (storeW32 m (p + i) w) (p + i) = w.
proof. by apply store_load32_eq. qed.

lemma ld64_s64 m p i j w :
  i + 8 <= j \/ j + 8 <= i => loadW64 (storeW64 m (p + i) w) (p + j) = loadW64 m (p + j).
proof. by move=> h; apply loadW64_ext => x hx; rewrite get_sto64 ifF 1:/#. qed.

lemma ld64_s32 m p i j w :
  i + 4 <= j \/ j + 8 <= i => loadW64 (storeW32 m (p + i) w) (p + j) = loadW64 m (p + j).
proof. by move=> h; apply loadW64_ext => x hx; rewrite get_storeW32E ifF 1:/#. qed.

lemma ld32_s64 m p i j w :
  i + 8 <= j \/ j + 4 <= i => loadW32 (storeW64 m (p + i) w) (p + j) = loadW32 m (p + j).
proof. by move=> h; apply ld32_ext => x hx; rewrite get_sto64 ifF 1:/#. qed.

lemma frs64 m0 m p n x v : p <= x => x + 8 <= p + n => frameN m0 m p n => frameN m0 (storeW64 m x v) p n.
proof. by move=> h1 h2 h y hy; rewrite get_sto64 ifF 1:/# h. qed.

lemma frs32 m0 m p n x v : p <= x => x + 4 <= p + n => frameN m0 m p n => frameN m0 (storeW32 m x v) p n.
proof. by move=> h1 h2 h y hy; rewrite get_storeW32E ifF 1:/# h. qed.

op [opaque] sha_st (m : global_mem_t) (s : int) (L : W8.t list) =
  ktab m /\ sst m s L /\ loadW32 m (s + 192) = W32.of_int (size L %% 128) /\
  loadW64 m (s + 200) = W64.of_int (size L) /\ loadW64 m (s + 208) = W64.zero.

lemma sha_st_ext m m' s L :
  (forall x, s <= x < s + 216 => m'.[x] = m.[x]) => (forall x, pK <= x < pK + 640 => m'.[x] = m.[x]) =>
  sha_st m s L => sha_st m' s L.
proof.
rewrite /sha_st => h h' [# k st e1 e2 e3]; split; first by apply (ktab_ext m).
split; first by apply (sst_ext m) => // x hx; apply h => /#.
rewrite -e1 -e2 -e3; split; first by apply ld32_ext => x hx; apply h => /#.
by split; apply loadW64_ext => x hx; apply h => /#.
qed.

lemma fldo (p : W64.t) (o : int) :
  0 <= o => to_uint p + o < 18446744073709551616 => to_uint (u_fld p o) = to_uint p + o.
proof.
move=> h0 h; have /= h1 := W64.to_uint_cmp p; have e := to_uint_small o _; 1: smt().
by rewrite /u_fld W64.to_uintD_small e.
qed.

hoare init_h (_s : W64.t) (_m : global_mem_t) :
  USha512.f_sha512_init :
    v_st = _s /\ Glob.mem = _m /\ UGhost.safe /\ pK + 648 <= W64.modulus /\ to_uint _s + 216 <= W64.modulus /\
    disjN pK 648 (to_uint _s) 216
    ==> sha_st Glob.mem (to_uint _s) [] /\ fr2 _m Glob.mem pK 648 (to_uint _s) 216 /\ UGhost.safe.
proof.
proc; wp; call (k_init_h _m); auto => |> &hr hs hp hsb hd mem safe hk hf _.
rewrite !addr64i 1..16:/# !fldo 1..6:/# /=.
pose m' := storeW64 _ (to_uint _s + 208) _; have fr: frameN mem m' (to_uint _s) 216.
+ by rewrite /m'; do 2! (apply frs64; 1,2: smt()); apply frs32; 1,2: smt(); do 8! (apply frs64; 1,2: smt()).
split; last first.
+ by move=> x hx hx'; rewrite fr // hf.
rewrite /sha_st; split; first by apply (ktab_ext mem) => // x hx; apply fr; move: hd; rewrite /disjN /#.
have e0: forall w v, storeW64 w (to_uint _s) v = storeW64 w (to_uint _s + 0) v by done.
split; first by apply sst0; rewrite hv_at0 /m' e0 !(ld_eq64, ld64_s64, ld64_s32) // /hv_of /H512.
by rewrite /m' e0 !(ld_eq64, ld_eq32, ld64_s64, ld64_s32, ld32_s64) //= trunc_of.
qed.

lemma init_ll : islossless USha512.f_sha512_init.
proof. by proc; wp; call (_: true ==> true) => //; proc; auto. qed.

phoare init_ph (_s : W64.t) (_m : global_mem_t) :
  [ USha512.f_sha512_init :
    v_st = _s /\ Glob.mem = _m /\ UGhost.safe /\ pK + 648 <= W64.modulus /\ to_uint _s + 216 <= W64.modulus /\
    disjN pK 648 (to_uint _s) 216
    ==> sha_st Glob.mem (to_uint _s) [] /\ fr2 _m Glob.mem pK 648 (to_uint _s) 216 /\ UGhost.safe ] = 1%r.
proof. by conseq init_ll (init_h _s _m). qed.

(* ------------------------------------------------------------------------- *)
(* sha512_update                                                              *)

lemma bit63 (w : W64.t) : w.[63] <=> 9223372036854775808 <= to_uint w.
proof. by have /= h := W64.to_uint_cmp w; rewrite W64.get_to_uint /=; smt(). qed.

lemma carry0 (a b : W64.t) :
  to_uint a + to_uint b < 18446744073709551616 =>
  u_shr (u_or (u_and a b) (u_and (u_or a b) (u_not (u_add a b)))) (W64.of_int 63) = W64.zero.
proof.
move=> h; have ha := W64.to_uint_cmp a; have hb := W64.to_uint_cmp b.
rewrite shrE //; apply W64.wordP => k hk; rewrite /SHR W64.shrwE hk W64.zerowE /=.
case: (k = 0) => [-> /= | hk0]; last by rewrite W64.get_out /#.
rewrite /u_or /u_and /u_not W64.orwE !W64.andwE W64.orwE W64.invwE /= !bit63 uaddv //; smt().
qed.

hoare update_h (_s _d _sp : W64.t) (_n : int) (_L : W8.t list) (_m : global_mem_t) :
  USha512.f_sha512_update :
    v_st = _s /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\
    0 <= _n < 9223372036854775808 /\ size _L + _n < W64.modulus /\ sha_st _m (to_uint _s) _L /\
    to_uint _s + 216 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 216 (to_uint _d) _n /\ disjN pK 640 (to_uint _s) 216
    ==>
    sha_st Glob.mem (to_uint _s) (_L ++ mbytes _m (to_uint _d) _n) /\ frameN _m Glob.mem (to_uint _s) 216 /\
    UStack.v_sp = _sp /\ UGhost.safe.
proof.
proc.
seq 12 : (v_st = _s /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 96) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
          0 <= _n < 9223372036854775808 /\ to_uint _s + 216 <= 18446744073709551616 /\
          disjN pK 640 (to_uint _s) 216 /\
          to_uint v_fill = size (_L ++ mbytes _m (to_uint _d) _n) %% 128 /\
          ktab Glob.mem /\ sst Glob.mem (to_uint _s) (_L ++ mbytes _m (to_uint _d) _n) /\
          loadW64 Glob.mem (to_uint _s + 200) = W64.of_int (size _L + _n) /\
          loadW64 Glob.mem (to_uint _s + 208) = W64.zero /\ frameN _m Glob.mem (to_uint _s) 216); last first.
+ auto => /> &hr hs hn0 hn hsb hd hf hk hst h1 h2 fr; rewrite fldo 1,2:/#.
  have hu: u_trunc32 v_fill{hr} = W32.of_int (size (_L ++ mbytes _m (to_uint _d) _n) %% 128) by rewrite /u_trunc32 hf.
  split; last first.
  + split; last by rewrite /u_add /u_sub; ring.
    by apply frs32; 1,2: smt().
  rewrite /sha_st; split; first by apply (ktab_ext Glob.mem{hr}) => // x hx; rewrite get_storeW32E ifF //; smt().
  split; first by apply (sst_ext Glob.mem{hr}) => // x hx; rewrite get_storeW32E ifF /#.
  rewrite ld_eq32 !ld64_s32 // h1 h2 hu; split => //; split => //.
  by rewrite size_cat size_mkseq /#.
while (v_st = _s /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 96) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
       0 <= _n < 9223372036854775808 /\ to_uint _s + 216 <= 18446744073709551616 /\
       disjN pK 640 (to_uint _s) 216 /\ to_uint _d + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 216 (to_uint _d) _n /\
       to_uint v_block = to_uint _s + 64 /\ to_uint v_i <= _n /\
       to_uint v_fill = size (_L ++ mbytes _m (to_uint _d) (to_uint v_i)) %% 128 /\
       ktab Glob.mem /\ sst Glob.mem (to_uint _s) (_L ++ mbytes _m (to_uint _d) (to_uint v_i)) /\
       loadW64 Glob.mem (to_uint _s + 200) = W64.of_int (size _L + _n) /\
       loadW64 Glob.mem (to_uint _s + 208) = W64.zero /\ frameN _m Glob.mem (to_uint _s) 216); last first.
+ auto => /> &hr hs hn0 hn hL hst hsb hdb hd1 hd2.
  move: hst; rewrite /sha_st => [# hk hst e1 e2 e3]; have h0 := size_ge0 _L.
  have a1 := fldo _s 64 _ _; 1,2: smt(). have a2 := fldo _s 192 _ _; 1,2: smt().
  have a3 := fldo _s 200 _ _; 1,2: smt(). have a4 := fldo _s 208 _ _; 1,2: smt().
  rewrite lea80 a1 a2 a3 a4 e1 e2 e3 carry0; first by rewrite !to_uint_small /#.
  have ea: u_add (W64.of_int (size _L)) (W64.of_int _n) = W64.of_int (size _L + _n) by rewrite /u_add W64.of_intD.
  rewrite ea ld_eq64 ld64_s64 // ld_eq64 mkseq0 cats0 /=.
  pose m1 := storeW64 _ (to_uint _s + 208) _; have fr: frameN _m m1 (to_uint _s) 216.
  + by rewrite /m1; do 2! (apply frs64; 1,2: smt()).
  have fr': forall x, x < to_uint _s + 200 => m1.[x] = _m.[x] by move=> x hx; rewrite /m1 !get_sto64 !ifF /#.
  split.
  + split; first by rewrite /u_zext32 to_uint_small W32.of_uintK /=; smt().
    split; first by apply (ktab_ext _m) => // x hx; apply fr; smt().
    split; first by apply (sst_ext _m) => // x hx; apply fr' => /#.
    split => //; by rewrite /u_add.
  move=> mem safe f t hn' _ ht hf hk' hst' _ _ _; have <- : to_uint t = _n; last by split.
  by move: hn'; rewrite ltv ?to_uint_small; smt(W64.to_uint_cmp).
seq 5 : (v_st = _s /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ v_fp = u_sub _sp (W64.of_int 96) /\ UStack.v_sp = v_fp /\ UGhost.safe /\
       0 <= _n < 9223372036854775808 /\ to_uint _s + 216 <= 18446744073709551616 /\
       disjN pK 640 (to_uint _s) 216 /\ to_uint _d + _n <= 18446744073709551616 /\
       disjN (to_uint _s) 216 (to_uint _d) _n /\
       to_uint v_block = to_uint _s + 64 /\ 1 <= to_uint v_i <= _n /\
       (exists m1 M b, _L ++ mbytes _m (to_uint _d) (to_uint v_i) = rcons M b /\
          to_uint v_fill = size M %% 128 + 1 /\ sst m1 (to_uint _s) M /\
          Glob.mem = storeW8 m1 (to_uint _s + 64 + size M %% 128) b) /\
       ktab Glob.mem /\
       loadW64 Glob.mem (to_uint _s + 200) = W64.of_int (size _L + _n) /\
       loadW64 Glob.mem (to_uint _s + 208) = W64.zero /\ frameN _m Glob.mem (to_uint _s) 216).
+ auto => /> &hr hs hn0 hn hsb hd2 hdb hd1 hb hi hf hk hst e2 e3 fr hlt.
  have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < _n by move: hlt; rewrite ltv ?to_uint_small; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  pose M := _L ++ mbytes _m (to_uint _d) (to_uint v_i{hr}).
  have hr: 0 <= size M %% 128 < 128 by smt().
  have ef: to_uint (u_add v_fill{hr} W64.one) = size M %% 128 + 1 by rewrite uaddc //; smt().
  rewrite ei ef !addr8 1,2:/# hb hf trunc_zext8 to_uint_small 1:/# /=.
  have eb: loadW8 Glob.mem{hr} (to_uint _d + to_uint v_i{hr}) = bat _m (to_uint _d) (to_uint v_i{hr}).
  + by rewrite /bat /loadW8 fr //; move: hd1; rewrite /disjN /#.
  rewrite eb; split; first by smt().
  split; first by smt().
  split; first by exists Glob.mem{hr} M (bat _m (to_uint _d) (to_uint v_i{hr})); rewrite mbytesS 1:/# -cats1 catA cats1.
  pose x0 := to_uint _s + 64 + size M %% 128.
  have hx: forall x, x <> x0 => (storeW8 Glob.mem{hr} x0 (bat _m (to_uint _d) (to_uint v_i{hr}))).[x] = Glob.mem{hr}.[x].
  + by move=> x hx; rewrite storeW8E get_setE ifF.
  split; first by apply (ktab_ext Glob.mem{hr}) => // x hx1; apply hx; move: hd2; rewrite /x0 /disjN /#.
  split; first by rewrite -e2; apply loadW64_ext => x hx1; apply hx; rewrite /x0 /#.
  split; first by rewrite -e3; apply loadW64_ext => x hx1; apply hx; rewrite /x0 /#.
  by move=> x hx1; rewrite hx ?fr //; rewrite /x0 /#.
if; last first.
+ auto => /> &hr hs hn0 hn hsb hd2 hdb hd1 hb hi0 hi m1 M b eM hf hst hk e2 e3 fr hge.
  have hr: size M %% 128 < 127 by move: hge; rewrite gec // /#.
  rewrite eM size_rcons hf; split; first by smt().
  by apply sst_push.
exists* Glob.mem, v_block; elim* => m2 b2 m1 M b; wp; call (compress_h _s b2 (u_sub _sp (W64.of_int 96)) m2).
auto => /> &hr hs hn0 hn hsb hd2 hdb hd1 hb hi0 hi eM hf hst hk e2 e3 fr hge.
have hr: size M %% 128 = 127 by move: hge; rewrite gec // /#.
split; first by smt().
move=> _ _ mem safe hh fr2 _; rewrite eM size_rcons.
split; first by smt().
split; first by apply (ktab_ext _ _ _ hk) => x hx; apply fr2; move: hd2; rewrite /disjN /#.
split; first by apply (sst_block m1 _ _ _ _ hst hr); move: hh; rewrite hb.
split; first by rewrite -e2; apply loadW64_ext => x hx; apply fr2 => /#.
split; first by rewrite -e3; apply loadW64_ext => x hx; apply fr2 => /#.
by move=> x hx; rewrite fr2 ?fr /#.
qed.

phoare update_ll (_n : int) :
  [ USha512.f_sha512_update : v_mlen = W64.of_int _n /\ 0 <= _n < 9223372036854775808 ==> true ] = 1%r.
proof.
proc; wp; while (v_mlen = W64.of_int _n /\ 0 <= _n < 9223372036854775808 /\ to_uint v_i <= _n) (_n - to_uint v_i).
+ move=> z; wp; seq 5 : (v_mlen = W64.of_int _n /\ 0 <= _n < 9223372036854775808 /\ to_uint v_i <= _n /\
                         _n - to_uint v_i < z) => //.
  + auto => /> &hr hn0 hn hi hlt; have h0 := W64.to_uint_cmp v_i{hr}.
    have hi': to_uint v_i{hr} < _n by move: hlt; rewrite ltv ?to_uint_small; smt().
    by rewrite uaddc //; smt().
  + by if => //; wp; call compress_ll; auto.
  hoare; auto => /> &hr hn0 hn hi hlt; have h0 := W64.to_uint_cmp v_i{hr}.
  have hi': to_uint v_i{hr} < _n by move: hlt; rewrite ltv ?to_uint_small; smt().
  by rewrite uaddc //; smt().
by auto => /> hn0 hn i h1 h2; rewrite ltv ?to_uint_small; smt(W64.to_uint_cmp).
qed.

phoare update_ph (_s _d _sp : W64.t) (_n : int) (_L : W8.t list) (_m : global_mem_t) :
  [ USha512.f_sha512_update :
    v_st = _s /\ v_msg = _d /\ v_mlen = W64.of_int _n /\ Glob.mem = _m /\ UStack.v_sp = _sp /\ UGhost.safe /\
    0 <= _n < 9223372036854775808 /\ size _L + _n < W64.modulus /\ sha_st _m (to_uint _s) _L /\
    to_uint _s + 216 <= W64.modulus /\ to_uint _d + _n <= W64.modulus /\
    disjN (to_uint _s) 216 (to_uint _d) _n /\ disjN pK 640 (to_uint _s) 216
    ==>
    sha_st Glob.mem (to_uint _s) (_L ++ mbytes _m (to_uint _d) _n) /\ frameN _m Glob.mem (to_uint _s) 216 /\
    UStack.v_sp = _sp /\ UGhost.safe ] = 1%r.
proof. by conseq (update_ll _n) (update_h _s _d _sp _n _L _m). qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ Sha512_UAGL_Proof.ec ◇
║  kapsam ─ 47883 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1b0560c5678d9ebff14e158eec9b0834adaf41cb04b826bacadad7f5d4f98e4f49c455210c3f501a527f3d8756004159a0f0b49168567ef8d70b02c119fe8a04
║
║  bd1d72ec634257cea5d06ffd7d470372aa556d89d1e2ccf1b2986c928b256b79e7c5d33c2f15bdf26b68986ed591fa3c964bc1b6c2d1aac85cfc1696b5a1e5e1
║  5db336673df76b7302d384512eb0be65e2f582f2d4514bc55e642cc9cd6472fa90eea5029c545616ce9f648185e1f653f75a95ec64835cf78e13fbc870dff37d
║  32ed8761379e3247dfccb5d078a7baab5eb6cf1cac08e3ca44bf1299d5690f83e980e046a80de9867312eaaf791312ee883aa28049defa8f0b330476a05c6aab
║  5719002023c2499999b2313e192184ea00b89539ba6b77962dcca86bd7c61833fbe707219a46e11ea449f7ac4b4db85e5cee9f921343edf763221beba1ba7314
║  eca1e0d7121e4b2df5bbb1a141f899c7ee6a8765e34f7a4ffa5f3cf95d0718edc276e3e8c9d59d0c94ff966f6cff056ad87687f360f54df50988c539276c77f0
║  148de55f4d572e1eb50a40f2ff3d04a8c25200104b64b93ba7c7900f4c8999902fef3e810db998386e6791332fc5ecaea94c2258bb402e89077f93c08bc41f52
║  5c3302dfe633f8256b26b268320926722aafc73325deb8a557ce3a4f74ad1cf7aa6a1dcb16490eb3980abb894605ff965681f05c7157814f33deee672cc664f6
║  286b9d329ebb7faac3ea90750428f9b4644046f2dc5789f2be3942a83c0c60b3df51cb093427edaf4b0df7cbd2aa27adbf8a607743e6e9a5110a812dd406f669
║  6398e9ba32d4023579646acc4983ba2f9d727e8f04530fb5e7b367fd945a449eee0e9fc4159688870430080b4c2aab92285265c3733b8af74a4b8f867c657d89
║  1227e0f54d7a79a26827fa738446d1d29f78571ddda72f8ff5a9c36019391bf81f15b6fcad5db5ec18e048474bcfdcdc524406810ca529953014beae2dd87279
║  94a9d6cd1337aeb2262916615b55a2db27214c2e7fa73f8641b6ec60205781e4d9c48816107eee5b930a9d800e2e8ccffcf7c1bd2d9ae248086a8bcf3934e3eb
║  59a75c0648cdc32b1ef13f433db0c0b88e826bc49533539c24ae3908b2bc0d2493f9ed12bee737fab1e934b9bf1025fb897cce378b31f4c8646bccc54e9c0ef4
║  b1e3a393db905de8e5c80eb57471f51edc32f41683076f1d433f7f9bcfd862bcb0648401fbc595d44ab02939d33b7ca18d6c8a6e2f378a6f97225ecf123e297a
║  658c6a8a9c85086768000a80dabdd5237ab146f6f66f1aa553989d18a31ed293e5b309956731192758c0cb07340d53b54c5f9a52fb1ba91d85bb22ea69499617
║  8c7c1020d940a4ed5cbc1639ac50ca0286e652a8de9b47ac0d05a165d90d7c5dec235f82ff7d4fa403af9332ef7fdf874718d711cc1e87ada0545f394bae7fe9
║  b07774f94c952978ca537a5b5eb6c24109414fce43646dfdd061fc497663c8bb537415662c76bc0a23327017c960250cd2a53d483af82596cd198065160765f4
║  456e22b78d6798c00e0b41ab59b77fbbc67419f717dab54ab71b8930d5c73e43bdebc657bfb70e1e4eef7a53f05c18a98c7bdd5a057f01598cfcd2ce2c3a06c9
║  7cece6c093f250e05dbf85281eeb54cb5e0295159bc1a75b5a62ef2724ccb3eb9fcb73436dab24d964d5a8e6a84a3990dbdf68d8568e4c538845bb8d6eedc8db
║  c91118f9cc95f946837cd29a59ecbda0539faf4d07aa4c9ac014ce600fd2e73bcf4703aecdb3772570f1fa90c7160dfdce3d17113fd61fd11adfc51c3a994ede
║  d3b423e007be5dceb9772a1595b4ee543d4a7eaa51ccadfaaf5ec3d23d7be566f6715415b77b6d0f9756267fabbb8d7dd907884c5ab017f1754208e776e2ec1c
║  66efaad8ab567fb769ae3b8fd513908c08919e59bbdf9cfccaf300e0259ff3b2dfc20ae5a6bd74cb2f91dd2452268ec76d68d81674fec0661dd8eea2140d438f
║  5e53f0e30c5d0d8eafeef218fdc8e9ad2cabadacad5b605e66d15317f4e6ad3725093dbec52c730c04da30e68a0dbd4e7bd9eadb24f18402448d0d2a8ca50cb0
║  a7e3a0ec48fc34c29a563a4bffbcc1d7098f997e7b8ed2b1c155e6d77acb43c1b758b94441d777dc0201168c1aadaccce6f76b963ade37c2f07ae9618e250100
║  d71b871bb59a346bb4829dc36fa23fbc88633c56b2015a766b8e968430f7197eefccb4af31aad41d297533d1b5c73692bba7183bcb3e64119fecf122d95fc112
║  93dcf70c17af448b26f5c781e3e6b213e48299c63214ca7547a8ebe60f95ed1ed7b7274399a5d514c8c2ad20b09a3a72dd8ff4b2cbecc76ca3367d2513ec2b0a
║  fa7d5936da80409cd30caa5a2ba40a4ef50fa833d8e9f6e7c9eaa110486c0f94af9dc1dacfa0e407a39f18fe26c8085cbea85cd62b1b645619aa478deee258d5
║  7607677712fc23910dc2c99afd682424db50635e431f8cd1cb41fdf29b905a5edfe96ba6e1c0954cd12db8fd8efd793a7790fb758c7d844a495a548fde52ed2d
║  8d5ec31af6629319e8a28815a91a7cee9e1374eaa1a76124fd48f82a194d1bb1ff29a9e1776917a7a97cc82c9fab9da6213dc2290be609b805b7d69540207c1f
║  98d42175d67bffb55244337787a6b737a7b8300da6a91b794e3d84dea5512fbe66fc2309ea09f9f7426b3f0b68e631d410fcfaab30a784094942fe6638cd264f
║  db9cf7ea8b522031f94d0cf0ae725048012786770701f0556933d77fc5122c329dc80b328bcfcad742ddf64e85927f6d32aa22711e274bd0c37ce2b8247ecb53
║  1c07b71d97598a508a455aae8b0b45b3497d5a22a12344640be33a9068546d04b527f9b2725652174f803bd770d5d5baf2bf83ff19d151c4e4fa5488c5f45d10
║  1d832e558ba9c467c854b3d52fd56d9edc6adc2ecad523340c7458e57ed487b3399205736f360c07936ae492e1f3992585b8b3c9e1f5146e54177052d9926587
║  793fa0f26e637164b28aa2064a9de6df39d06ab5bf8d66011796b54e6a9b62f2827dc9f1a3dbd41aa661ffc0707258a1a698ec5a81ab88dd92d6133dc87fa564
║  e86b5ce1f03d835dd429936af9c8dc6a610c03af669c2aaf1bb02f80d009e012ae7faa9016ef5b49f3486839c02a988ed834f02c5d7ed6c00fc1670c971ccdfa
║  266b8aac7b3b2a6ac9dfc3679849db712f6d2558bf72b05b58b40d2edf224da5dc5d3a0c7d3a484b52da3b074b3c0c05e4741115cc6ffbb1eef9d8c85181ccc5
║  891d8596389585984e74f2433a6390c6cd72090dd9c932e470aabdd6aaff618e3484f2772f5152a755931715cd535a81a9a4d0a087d7bc5563cfc3a5704fc755
║  b15198add5d2e1c66a96eb1d75566762ad90b57ff10369afd932d743a1d2d879af78837eea4465f966c6380eb602b403a590c1f9f1e32f081372158bdb9cd92a
║  04fa8d7a03415cbdded4602d64952a6506365146b20cb262a85d26b7cf991be6629a5670e86ba0957923ef4e6aac4b93dc5a1ad200cd7baaae60cfb106139ecf
║  81e4a0e1877e352a564f79a7182bef0646f05b39b2b0b18afc088d98db53c0ba7a52ec8b18d0f2e107ed00886565393349d7bce885723edd5ecfd61dd8ccc7b3
║  126d8faf0e5770ee26dcdeffa133dd4bd9cb2d4be78683f30adb72c0f88ee48d2a19dfb6b42bf48d988fad39d1c74c09f5d65e42812f52d6b2e65ad2c7936fb3
║  5a1fff68758ca691a6440169b487414540d414297381b44f6d230ae85bd0608484bfdd3214c2e85030b911195837007574407c0791b5f6354406b0a18807c7ac
║  7fe421ae7e84ecee131e4657c0e95336d5be98e5e14721585c5a24e57c34952de301ab9029853dd399374b805c5e34398b690d568d1a1c6412020ded748d2642
║  ae22e942d8c89f59f4700c079876d613d8d63e68aa7faee217dbe6340041266a9d29d16e19f8195a2cf0159ffee9c6cc28f7de0eb98b3916d3388ff27916d899
║  f8e01b0f13eeed56064cf468475b3612b2d58b0fd8dbd2d9c3441185040fa07254b021f0ae0a20f2b35e73bb80eab4e304aaf4b726e4a68678194755ed2acfac
║  0761a6cd227abad2ed15bede2034743e672b423ea2a99aac954707136620a2de8a63a9e1d43a475f86640fca6a9dcb3e361312bdb6d40bdb3858c7b22398a2c1
║  05d1b01d2aa568cd8e6133fd58b1a9e8ee0302781eb0b2d8004340e0c8f7e3b65bbc0a7a5dd848fa8f938dd5fc113b23ff826707f35872c8050f5b34f22a10fe
║  49dae228a7a1ac336109396fa7868afe5ba27db6022a4fb9cc3e5cc13e66532e904c411757ebb4245097b09a2b94be301b60f8b2da7c81da73b92af2b17b2069
║  92333d6397b2818986839c6a93400ac22c411ac22ecb7a7fdeffb7c65f4935f96422d2917f402420600d8e55e135b84e02c5f8e1433a94e0842db1c92690c600
║  598a4463620023aa06eb4683580ab5254e70feb066b07af0ab0ffc6a731225b4869298d7ba877fe23e0949fcffe2b032f0a1389745016fcf739560f4a9fc77ec
║  6b17ea3456d9b6791067a78bd2eb4cf5ecf5544788b803839e069ce8aa7b52d3e9a0790a8b07b721def762f89164ead3662aeb1160feaaa9b37dac7c9345bf68
║  56e411bf6f3b24c628723e9ed6fb56fff100aa8cfc0e87df1bd1da38c025dc251ffe8cc6bc91b7e570a0f47c03dbda8126efc9df999f932b92ed0cde53981b8a
║  4f103d9874c41c7c3a7ef7800bbaf4f4cdf5bb0505602cb5031922507c4f30aa6e93ff9e587a879f40337e6b79d55137b9c5afaf8af80eb724173fcbc8c3dd10
║  d8dbdd6a9bc02ab0b061ef06de70e06222f3eb6eda25002ae15f5783adc1aa03034aa6b7f52d145e8b4f8c71b22a51b16f92d2f8bc34b62bf8da51bc6c5838ab
║  32f4b644e404d4c930bcd8fce4e32cc591ee7a8fb5d51b543845c6c99eea4bcfa2e859728304a508a53f534f7332f41c43f6224a6aea2e81cfe2034a268eb4d7
║  ea19f16563627e3b664c0fc18a958bc8c7011eb1fe4baa7539396caad39e984ee1afb76ae8c4f084c3c59b1d2284f6c7604655ac3277a661869c90821812cb47
║  e933ec217944336fa9de8889fa1ff23da2657629ee9fb4c060cf24ba44c6896461f5949afedc073740585845194f39229df94f62ded9b1d50898ea46370e1522
║  69d20791c63ac8279aa1aa7c00194e97677b56851a12b9efae2ab1218d37b35b114bbb59a49c77035b3501127da410b0bd41af96f9bcba685991a2bb236d8866
║  eb3ca9df85e27758cf8ea0a18f0949f853a0f113618a4768fcf8fb5de1dd78f9325dc3d34db79fdb55e8185ab667902bf22be00cf05295a76f39762996b194f0
║  4b83f4cf9f4a3b70bf57f07d6547b6c6ea7957a69e85ab58e1645a831064b2ac389546d97ca7ba741bd04b42c55e7e4e450dedc2e9e0ce8c6385ab6027546304
║  78a01dfba48aa51673ae81945eee1198cb33ea632a922e200d3c0ea2ae3316126af80fff1b15ceb9466372894d79d0bc390b850dae23672a3338b30523994d5f
║  ac809a48e4aa26460aea84bfe960a1fa6d93dde96ed855647509a27af079dced784dd9db7bcd8c69c260162b40ee3dc78b02fa6eb9c90260cb6f07a7deadaa05
║  d00bb179f2642f1b7101013aae570722d375f64d5f2993c080cbd968116a729e04e6924e04ab9bed5c960c1c50d2d2abe42947337cb4890a825c03364de32b74
║  080787c7bdef89c9bedac3688f26ce9abe78e1a4c0330e36599e77df370503e864638e7ac225d00c7f14b5df950e7214b32d5bace4c26dddfe82587eb734b246
║  26b19db7076da5cbf483335ad65ab0b3f615c3af8d3a06310a175bd31a5bfcad745408e91b673fa1c7d4a963a1f55e0dc17d10c2017e5b30530b583483a42777
║  d8c4e636a296f25d1463b656a9030ace64ebe85bd2de7846d600e85cfb0234aa2d0c52b275e4ebc66189596c27bc84785fc22aa3adadfadcaaa4443032575a1b
║  9b56f9045c8ba5c334bfddc2c5d31d0ef08e7f0115d1a61d1b7b94f2bf7f4ca3d69b648a76936a601dc593f0d0b627b480b6f5919e0251f0d83113b6360823ee
║  1a012ff3a3416d2cb713e2ba3d09e7ebd8465c2e3fedf953bcdcac842a9c26a3924e44483fe965f6abb1be77d8a300508a9afa59cf91444d357bfd729d175eea
║  d7814e781ee12247cabf8ba83d6d275d5c6d02486b0626cf352279148e477e85e09786e766571f5b3f1b5d193cb8d49dc1a3dc952d804332ec4843fdc21435d5
║  044d89024a23f54643dd1a20cc6fc591e0142ddc483174fb275065aab54342522e850bbfa2f394460aeece1ae5014d5c4d205989d7013064b6c77dcf0e80cdf4
║  ab910a8a278e681f436b02492c189bc319a5d026c283aff406a8c63fdf9812530f2d5ba115a529412a124eeca2fd5a760a8db049529ddf9681216cb099787412
║  ab1cef31fe0bb2d7efb3f1844224bb3f07ed94d60ead17827fa370615fb74a1d042573caeafe3da05ba5583e4b78c1d6fc1b55ee080508fb12c1747e9c41401c
║  181d293c63646a7e899fa7cdfe5a92c8e4010349505d91a9d7e5e7e8eb0d2b2f527d99d6fe4e8c9c20717b80839cd6171d2e8cc8c9e0f108123d50879badd3d8
║  00000000000000000000000d111d25282f3740
╚═══ 1 ═══╝
*)
