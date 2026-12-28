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
