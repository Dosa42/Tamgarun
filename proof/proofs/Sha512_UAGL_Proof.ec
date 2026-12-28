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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  41438a913de0b7c578ddd5333d6605be4e77b13a7edb39973ab4100b332bc08b5c1b204ac2cb6bdcfc6462796cfc6be49fbc02532d373dd293a68804e52b410c
║
║  b6a82a1d8b68b6862aaf7e7507811d5c5546443c7ae3fa6e9b7ad6b109ad59ca1cf4f721cd94aceefe96333010da0e2be80ef14cd84019eccbea44083419b123
║  5d2487051f073c5752a6211a309ca8ed31d8b76dff04648d59e9cf6dcad29e16fc67c9281a98927506afa0466f55c6b83237ef50e0a1677828e5f49d4620a1bd
║  ac562f6335dd205822bef2abfe8ba1e48e3ad9a9501b43170ea902ff2a13fbc1413bbd72166382412b7815894e4efc5534af993c975d40e9ee6361cd85cbb49a
║  6b943073f24550a08fe043a6d9a8cce072f3072dbdbee870f18bad06900cbfba2c095bd476fa3d729d0eee6454db94be2fc733fb0c009471c8526e023f01ffd2
║  b3479d48b0d6ba70f5bbfbd495572504ec0e105987d971635c29a8ee7269a0fe80f00e91e88649a6edb9216a1627be3ca8b63fba543856242f0a341b19038c07
║  aa546e926e58dba4ec96ed46639f8ac04a9c41842f2b22a465bdc7ccc5204943c5dac06ef247f0f2b439977d02a2852ddc6b2fada0c9fa42763f7e6cc4a98a83
║  8c0a310c95ea4d33b42c878db1473cea4045a2b87d4530727cb3913d2afcefc2e790a61dfcb9dad5ec6599d01545943d2433dcea920434184034dc34be907c3d
║  d5d7e49a20a05ca527f9c9a4c9134e4027f14c0b2a68f90aa6f9515cedf950816048e8dacd36b610fa23051cdf098346f70a92cc9c66c8cace3b24dc275acc3d
║  e6da64cb6d17364b3901cb5e7691d7c14446307965093150ea440863ca6fc07d0e4f4a769b56a80c11dde7d68cdabaa20ea04e68c6fa6ed7b45afa2544b77ff5
║  36de207bcb373898ed2c6890d5d4a08e6624850b8be8c5cbc7eae82c56e0c8979ef0f561f492dc48189d80488e6a75090a1118ed4ba27cad22519d45392bc08c
║  e2fff85f37cc2db47890e6cd6c150a23f03a4d002e1e064f3400e78fe2abc257a2f0e6d46b7f05c6a377a26f3534b67654e694cb74030c1dea3a165472cd244b
║  ececa4354735087bd565ad1695cc628f9dabf85757bf9030c29d99dc82727ecaa65401ff2b07ce2cf928839aa2a7abd73b1cbef6da788e573d4384bbf91a56b4
║  5f61a76c257ca224d736cbd828c9b09373e927a587760bba39467ffa484d88fdf98df5f21df759a4ab9b0a8484231d899b9cebe87c67947784b491af0796bb39
║  edffb2e7f54bf3c59b475aa8287d1e78fde24ca4483b57e0d4879394242bcbcdfc92c837584e310b45c3454bf4567f9b0507489b528ae8f38d97cf806173acdc
║  768a2e4981d2bf2539dd584339c7da6519f6d6daf51f3ccfaf014d86cedee6ef134dabd5b6ab8e947dd91c542bfa8f18626cd53de86c6db41430a87c772c77a4
║  7a2b5e42bf026f8afa8f42172b351e3e80650efdf1257566ba0fae89b8c7aa3d82db97788043340f4525ce690869a2d82a970251a353d35f6c247534986572d5
║  376a881533be62cc2890ce57037e7e0731a9d53a71cef4a5d5b4ff4d3b9b7ce39330e80cd7550560078b1b71eceebb89e8b9c779c23eff5e2b63ec251cb3c338
║  2172c5827c622e547cc816f57cde91106616846943f535da02a49c1c830878d43abc8bd431b0981b472afc6e72c14270f10781ff842860120e213a2e519ad48e
║  87a17f220f19a8ed5802e606f893698ddadd32e05b752665ee484cc315056ffee1351039ab811ac794e2b5d2eb9d86305e94c276235e2ce7c8d05b96f059f850
║  f790b8710f8bc7a81001234978f7d24289b49969f7263e0d505acbf4292768cc8d71dff949bcaae307f18907e697eddfa8035caecf7a241f9d12d34ccabf0868
║  de65a9cf75aff58c1760113ad9a2f255e691e285e616e87fef08409b5603bf8b444e15679a54b5cee3bf5a0bfa601df68762890bb881171cb473cb487153de1b
║  36dcd507872d31febe68909696f8fc92e4404dd3265d8eb03a325afcb2c12667d9604e2639731db351b54ae02070d06ebd368007400ce79e28fdd3f6d7646e2d
║  3f60d3d88e03d858b1e6d6ffe3cf64cf2cfda11c63c87dffeaea5fae85032c91d6dfcd522caeb4e840830823a5f8159acc55e57ff202be4cd1569b3f072865ca
║  ceab91389c8cd92dcf84b60e2262b8fbc1e4f7b53f522b4033bcf0191d78c48a92d86fd94f9dfbde60a1d18ddcffe58a5513e96a7fed95f00d5a35989cffd944
║  a4e4461ed4c1a9bded76f8d0f86e8dd7898f5bdc6704fd83084991bc10e183bf097b41caf5b840ef0cf05500439448b12dcfa03df53bef1e9fa0366fadadacf1
║  bd94cfcf75478a450b00bf2d76c55933cb86b72587d7117161f71e36e847638d5d2822493f1e969d9fc3ec32320f2ff85ff23eeefb35c44729194e41f4483f43
║  6cd3de34beb5214ee6573fb051d3197479360efe3b4dd71663e6adb153dcd3adae4f7755a9156bb3ec9744bf9c7c887c9aff864f2bcf3a7bafa228cbc86f7e3b
║  f0bb8f3463c31c946361ea007c1a3c1fd6c664e07748a5be6f391cfe15f90c8239ecfc19961d8052321955dc15023afe470ca4388b7d964a44192b6fd5552fa0
║  47356cc4049fee6b0218c1a908b4a1d8e25fa1744e4efa54a5233dd1d68deaf65425abee8401b741c8f404546257aaa383fe90a8eda6d5a9b79d80b1527bc274
║  1f7305f1ae0f54b174a32cadbc9140e595ddb06f05d44304d9b2d8a31746347056f7d1982dd2d3162564765e4646951419ccf2f725423530ebca24d252b4d9f5
║  c7a0a72962e2d34cc5fe97a6f6866931a96fbf26ea0c27d8890721ad8c78a7a97f2667f8bbf19241397cb36796845f255021d904184b2847489bc8847714a056
║  e0bac437b24823678d15dfb68c17058d67f13d7c4078f79096ad89ae468ebfe5ab304f0f6e661f94f11148677ad19cdcf73625e25a756639d1bec0651211b7a1
║  09a3ce2e973176d9356a70bd00f24217d38c6c6e9e2c2d8ba6e956ff1151d41afe86c0eda17c0c34567624a6e343e95f33669ca4d5699402919a2649ff282ff8
║  2313e1cb8b70382a7a5628aaa580f4c4bed6ffe514bf7f778685e66781e4875ad2fd6de78b99bf63a646924ef9d6081e6079ed3b159f38902c0284e8fbed4709
║  b3cd7d640a9e09d282b2c4f57ab4ec2c574c037cf3954e34d9ff7e74ce8ca712f42bd95c361b1121072f22cf1fb7ea1d388b241e3e1b7149930e837116516107
║  0e5a4e766abff9185f3bbe70dfeb02db0ec195c31f587982351bb1a710b34a3eac4b2ac6b9b943f340a36016030523a0d427eec6a540710b55ca1a790a15901b
║  badc5bcbde9104a45c49f8503069eded35c0f2d9ee5783f12e26e20cab71dd4073119605e84a10271d28d52d42514d49ae20742f545c759695a0edf96a8d98d8
║  22e91b6e899207c718c241880da4785c6d63257523d3553450f1eaeb84c0edb823ee4aaa796888da08cee6555d9a3e1c6edd27572735fcde50822e9f82a8283c
║  e70716b444c37cc3dfa23a8bc1eb95cbe7773741dcc7ab6dfa39fc5e76720378082feb109c6dd4b9ef484b6cccd3ca4e149bee17b9682feb47a1c9b6251ec5dd
║  a3a4f7349b0e18d9b943326680ee008e277bf40a200933382a16a4ced6e8cb6d0fb5879f542e632c53014ee3358de7b4ab1a0484dc395109ebf616ec1c4f788e
║  94a3f95354c0dc1607e1c7397cf9785946214a9af1244c154daf0d346768ad5fd653e4acdf596cddfc88acabc8148f94f5e16ad8d4863dd5d58874c0f9e37450
║  05af0d0976e85abfcb80e24df252a270be7bcdfedada42aace3c0aeff9737eebd1ede9a7b8c26efe71b25be358bbc8dd0515971d5da9960d5510a9c4f84d433a
║  64f3b6b193a45affa8af0430e82b4cc28ec284553a41cb1b5f297d14e024a84a94cc199b5f76cfb05b2db712e3f4e915cdec32708a81ab9c18f70e0555499c35
║  ab62bc504782c28ca42520f089b73fbfb2554226648a2a075e007a1fd0ee0cf33bcba17b3e2922a5e678857ee6d19f1cbe4e29f65520c0c46913a7e906759be5
║  9ac1490788c0e332c1e34b54c8d3c3efcdc3ff073b8ff351477ceaf46fd878300e370bb2e9c8d660a2cbd606caa73b0b4107fe56a38b274555fa60ffff883a34
║  b39d54714da4a8b684b2cfacfd5bf767c49032e5abc946f47e2f555c913abd8f22cacc5f020e4df4d9b17775b9ddac28c9fdadc01222a5f9b414d290d9a560da
║  6ab6d4c5dd355e3c764c5d0bae7672ea027487f34f3512e531e615920f23fc2470f09c959e551ee1034540cabb3097c6c8f8550903935d51af63b9c9f0f5a05c
║  392e0b632067da5c7b192c8563f18598e1cb4e74576ee204dc68e3dc9236cb83f4fea7e898a1036fca35e5eb2703e668c2d0cb81d5ce5278c440f2bcb7d821e1
║  107249e737b7bfa22ce29edb9d0835896cf432554ccd8128b6480617a0d134d860232d49cd9e398aa44604f70151b7cfa8573e7b5f2c2582e8e911d67063e612
║  0362d465f2a0544684bf6d6409a729717861d1dbf19a4ce0d56ee2bb85bbd05803f24a16beea17d19e23837308bb6a75808feb5873d330f53802c71c124756ad
║  aaa6a9ca6a62242c41b47726d4e2fad2583ebd4a5ad54cecd37adc9f5f09ab25486ccba05fcafd985b9dfb4af7e35368ee83d921f04c3078d60529a3ed70a486
║  678659f769e7cf8e5e120e7cc2af1f7729ac45eb3ddbbe5b4a1ea5d2e08e0d8bc09e0698c886e5918f317929c1b9a41503ea1fb17180baa19ede5827683c5510
║  6f3f696447733654fe36f16d36ecd97f0989ab1a3bf2b869d2a43d6de61a858bfd9fa81bcdd2148d82480d0572ad974b9d9ef0265fb11ecd10d2b7b43c3eaff5
║  dd95dd70555cb0e0b0ddde2374fea3d1c2d526e0d31289eb20f4d4fc025b2d6ee4aa201d25e42a6227580151dc9a163b1997ef3aa9ceb8c6028fa7d48da60958
║  46ad7651f065b03cbfadd445270b79ea7046fffbad92c259875949e6ebca9a9ac5b518a8b59bca51f850628a64248d05439484dcce50a1ab980f181b038b9fcd
║  e310a92b96d880cd098956a6d3059122246958024d21ce83df3ca8852d21374285ee4c663bfd7a0dbe9dfb459e994836a1cbfd1796454619ff0c8b3bc4687c9d
║  0771dce6c03cb1216a417568555e8fd40e86046c446e4a4735cdd1c8e350b4e3ae4c55c2af474bf66e6de744deb525e833d7efbf4e8dc01c14e2ece22dc9f037
║  4ed20eb6619754383e40277faf3fc10b32f7495cbf0212679664b503cb55cf8fca893d1816e1318610fb9d031a2fa7bab023f229400519da00dd6b8a2a26b361
║  ad067e63890d020308801137dd4fae032ed9b0cf55ef90c0fc82197875c50a814fb3a1e9d7124224564a788628144dac80168e4470e0e630c719a85ab8e37941
║  8d579b242e709475ab176aa3ede0f6090518fb09449e8fc73d6ab53a51a3b45bca79e093eaf103bc30dac5fd8c7ef4ee5b4c42153e6bbe86eb2ab23c87f03259
║  bf2f8028d8d7d031dc640a82d2f0e76d6e52cb4711ff4a4f0630a08a1f04e6b79766cbc998bd193ec3b7b486b918f182a68763617d2deefe0512983ba8349ac7
║  9325d1817bfdef7f717f71e8a98c7e4e73193fee6dd8e6a59b3cd1eafb683cb8320e7be382dca1a1c1c9cae421f5cb94d770dbc24db401419d8a8a1dee7e8249
║  1ca79b9c030feeac648cdd40cb8050c03bb1a31312e46183be8b9bd66680b51a5d49dbe6bbaaba4931a1e408f54c1ddc080d982adf4a7fbe12b289daccfba258
║  90764be6e61a1f7eeb837bca056e791bbd327a4c70c4dd0999ece8f4769f7a2988074c1399b776f1dcb172c61a0ad99853e0de9f882d0fa185436948cd780ad3
║  8d43beee9931436a4883c5e621e29fd130e0ecacad761eb79d36339ad59df62fd4ea7ac9d1bb2fe0c1dc3d8e65b48def2906251dd159721a1d2f9704fd742585
║  304698e5f4ab7ad9b717b53334b8823772977beae01f63c17e690a8bae06b65284f3c963bbcdef419e710f0262ba9cf93299b0a316b6644645f247f6ed77c629
║  ceb8e104dda0010e6dc597ae792ebaac0a395240c641515687c4fef8b27f6416c937d71713317b370b1ed97395defa07341d2ba8cb7ef59335eb25bdf58045f2
║  8501e2c340c7c9be2ad11502bc557ab1bd1d248c2fcbb1bea06cf8e65087570829db385fd67ec79d533aa85aeac181f8e7a6ccf910482b193cd582d08e4bb003
║  66ec171d23a1adf81459bac17eb34324426d758721ea18bda37c0835dd68a6e3c9bf202cb34b90609758c7f37bcdbb24858a144f6e924e4e737c677a7258a02d
║  c8ae4ef8eb265b3493fdd5ded65c29bafaf597d81ea98d286b24eb5432d0759f1f94defe65c47e6efef666f101ab856d6b5e42a9c761d34c488e702a74579a25
║  84044323937cb1f812dfeff01fdbf7618970ce52b70bf07747a08d8f71679d12e6d4b4fefde207117925019442aa1232e593fd602e2fcd33f8f36b1d50be0b14
║  2e3be746bee8edfa3453888dbbfd106190b4b5b7ea091c2f4254a7d2fb000c292a82cad0e102232b3149657e8b0a1d3a74a8b9d8ed0000000000000000000000
║  000000000000000000000003080e151d252d35
╚═══ 1 ═══╝
*)
