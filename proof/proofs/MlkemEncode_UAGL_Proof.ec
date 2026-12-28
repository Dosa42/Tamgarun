(*
UAGL ─ MlkemEncode_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* mlkem_poly_tobytes, _frombytes, _frommsg, _tomsg, mlkem_polyvec_tobytes,
   _frombytes against ByteEncode_d and ByteDecode_d (d = 12, 1) of
   Spec/Serialization.ec and Compress_1, Decompress_1 of Spec/GFq.ec.

   poly_tobytes_h     bytes of r = encode12 (a mod q),  -q <= a[i] < 2q
   poly_frombytes_h   r[i] = (decode12 a)[i]
   poly_frommsg_h     r = Decompress_1 (decode1 msg)
   poly_tomsg_h       msg = encode1 (Compress_1 a),  -q <= a[i] < q
   polyvec_tobytes_h, polyvec_frombytes_h
                      the polynomial result for each of the k polynomials
   recode_h           polyvec_frombytes; polyvec_tobytes

   The byte loops are related to decode12 and decode1 element by element
   (dec12_nth, dec1_nth); the encode direction follows from
   encode (decode x) = x. *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
require import BitEncoding.
(*---*) import BS2Int BitChunking.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32 Array128 Array256 Array384.
require import NttTree.
from Spec require import GFq Rq NttRing Serialization Compress EncDec.
(*---*) import Zq Serialization.
require import UAGL_Sem Mlkem_UAGL MlkemReduce_UAGL_Proof MlkemNtt_UAGL_Proof.
require import MlkemInvNtt_UAGL_Proof MlkemBasemul_UAGL_Proof MlkemMul_UAGL_Proof.
require import MlkemPolyvec_UAGL_Proof.

(* ------------------------------------------------------------------------- *)
(* Elements of ByteDecode_12 and ByteDecode_1 as functions of the bytes       *)

lemma nth_bits (l : W8.t list) (i : int) :
  0 <= i < 8 * size l => nth false (BytesToBits l) i = (nth W8.zero l (i %/ 8)).[i %% 8].
proof.
move=> hi; rewrite /BytesToBits (BitChunking.nth_flatten false 8).
+ by rewrite allP => x /mapP [w [_ ->]].
by rewrite (nth_map W8.zero) 1:/# W8.get_w2bits.
qed.

lemma dec_nth (d : int) (l : W8.t list) (i : int) :
  0 < d => 0 <= i => d * i + d <= 8 * size l =>
  nth 0 (ByteDecode d l) i
  = bs2int (mkseq (fun j => (nth W8.zero l ((d * i + j) %/ 8)).[(d * i + j) %% 8]) d).
proof.
move=> hd hi hs; rewrite /ByteDecode.
have hc: i < size (chunk d (BytesToBits l)).
+ by rewrite size_chunk // size_BytesToBits; smt(leq_div2r mulzK).
rewrite (nth_map []) 1:/#; congr.
rewrite JWordList.nth_chunk // 1:size_BytesToBits //.
apply (eq_from_nth false).
+ by rewrite size_mkseq size_take 1:/# size_drop 1:/# size_BytesToBits /#.
move=> j; rewrite size_take 1:/# size_drop 1:/# size_BytesToBits => hj.
have hj' : 0 <= j < d by smt().
rewrite nth_take 1,2:/# nth_drop 1,2:/# nth_mkseq //=.
by apply nth_bits; smt().
qed.

(* value n of ByteDecode_12, from the byte sequence f                         *)
op dc12 (f : int -> W8.t) (n : int) : int =
  if n %% 2 = 0
  then to_uint (f (3 * (n %/ 2))) + 256 * (to_uint (f (3 * (n %/ 2) + 1)) %% 16)
  else to_uint (f (3 * (n %/ 2) + 1)) %/ 16 + 16 * to_uint (f (3 * (n %/ 2) + 2)).

lemma dec12_nth (l : W8.t list) (n : int) :
  0 <= n => 12 * n + 12 <= 8 * size l => nth 0 (ByteDecode 12 l) n = dc12 (nth W8.zero l) n.
proof.
move=> hn hs; rewrite dec_nth // /dc12.
case: (n %% 2 = 0) => hp.
+ rewrite (bs_cat _ 8 4) //=.
  have ->: mkseq (fun j => (nth W8.zero l ((12 * n + j) %/ 8)).[(12 * n + j) %% 8]) 8
           = W8.bits (nth W8.zero l (3 * (n %/ 2))) 0 8.
  + rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
    by congr; [congr |]; smt().
  have ->: mkseq (fun i => (nth W8.zero l ((12 * n + (8 + i)) %/ 8)).[(12 * n + (8 + i)) %% 8]) 4
           = W8.bits (nth W8.zero l (3 * (n %/ 2) + 1)) 0 4.
  + rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
    by congr; [congr |]; smt().
  have /= h := W8.to_uint_cmp (nth W8.zero l (3 * (n %/ 2))).
  by rewrite !W8.bits_divmod //= (pmod_small _ 256).
rewrite (bs_cat _ 4 8) //=.
have ->: mkseq (fun j => (nth W8.zero l ((12 * n + j) %/ 8)).[(12 * n + j) %% 8]) 4
         = W8.bits (nth W8.zero l (3 * (n %/ 2) + 1)) 4 4.
+ rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
  by congr; [congr |]; smt().
have ->: mkseq (fun i => (nth W8.zero l ((12 * n + (4 + i)) %/ 8)).[(12 * n + (4 + i)) %% 8]) 8
         = W8.bits (nth W8.zero l (3 * (n %/ 2) + 2)) 0 8.
+ rewrite W8.bitsE; apply eq_in_mkseq => j hj /=.
  by congr; [congr |]; smt().
rewrite !W8.bits_divmod //=.
have /= h1 := W8.to_uint_cmp (nth W8.zero l (3 * (n %/ 2) + 1)).
have /= h2 := W8.to_uint_cmp (nth W8.zero l (3 * (n %/ 2) + 2)).
by rewrite (pmod_small _ 256) // (pmod_small _ 16) 1:/#.
qed.

lemma dec1_nth (l : W8.t list) (n : int) :
  0 <= n < 8 * size l =>
  nth 0 (ByteDecode 1 l) n = b2i (nth W8.zero l (n %/ 8)).[n %% 8].
proof.
move=> hn; rewrite dec_nth // 1,2:/#.
by rewrite (mkseqS _ 0) // mkseq0 /= bs2int_cons bs2int_nil.
qed.

op bytes384 (m : global_mem_t) (p : int) : W8.t Array384.t = Array384.init (bat m p).
op bytes32 (m : global_mem_t) (p : int) : W8.t Array32.t = Array32.init (bat m p).

lemma decode12E m p n : 0 <= n < 256 => (decode12 (bytes384 m p)).[n] = dc12 (bat m p) n.
proof.
move=> hn; rewrite /decode12 Array256.get_of_list // dec12_nth 1:/#.
+ by rewrite Array384.size_to_list /#.
have e: forall i, 0 <= i < 384 => nth W8.zero (Array384.to_list (bytes384 m p)) i = bat m p i.
+ by move=> i hi; rewrite /to_list nth_mkseq //= Array384.initiE.
by rewrite /dc12 !e /#.
qed.

lemma decode1E m p n :
  0 <= n < 256 => (decode1 (bytes32 m p)).[n] = b2i (bat m p (n %/ 8)).[n %% 8].
proof.
move=> hn; rewrite /decode1 Array256.get_of_list // dec1_nth.
+ by rewrite Array32.size_to_list /#.
by rewrite /to_list nth_mkseq 1:/# /= Array32.initiE 1:/#.
qed.

lemma dc12_bnd f n : 0 <= dc12 f n < 4096.
proof.
have h: forall i, 0 <= to_uint (f i) < 256 by move=> i; have /= := W8.to_uint_cmp (f i).
have h0 := h (3 * (n %/ 2)); have h1 := h (3 * (n %/ 2) + 1); have h2 := h (3 * (n %/ 2) + 2).
by rewrite /dc12 /#.
qed.

(* ------------------------------------------------------------------------- *)
(* Word operations on integers in range                                       *)

(* the two conditional corrections: the representative in [0, q)             *)
lemma canon_of (x : int) :
  -3329 <= x < 6658 =>
  let t = u_sub (u_add (W64.of_int x)
                       (u_and (u_sar (W64.of_int x) (W64.of_int 63)) (W64.of_int 3329)))
                (W64.of_int 3329) in
  u_add t (u_and (u_sar t (W64.of_int 63)) (W64.of_int 3329)) = W64.of_int (x %% 3329).
proof.
move=> hx /=; rewrite and_mask 1:/# /u_add /u_sub -W64.of_intD -W64.of_intN -W64.of_intD.
rewrite and_mask 1:/# -W64.of_intD; congr.
by smt().
qed.

lemma canon1_of (x : int) :
  -3329 <= x < 3329 =>
  u_add (W64.of_int x) (u_and (u_sar (W64.of_int x) (W64.of_int 63)) (W64.of_int 3329))
  = W64.of_int (x %% 3329).
proof. by move=> hx; rewrite and_mask 1:/# /u_add -W64.of_intD; congr; smt(). qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_tobytes = ByteEncode_12 of the representatives in [0, q)        *)

op rep (A : wpoly) (n : int) : int = W32.to_sint A.[n] %% 3329.

op tby (A : wpoly) (n : int) : W8.t =
  if n %% 3 = 0 then W8.of_int (rep A (2 * (n %/ 3)))
  else if n %% 3 = 1
  then W8.of_int (rep A (2 * (n %/ 3)) %/ 256 + rep A (2 * (n %/ 3) + 1) * 16)
  else W8.of_int (rep A (2 * (n %/ 3) + 1) %/ 16).

lemma pack12 (x y : int) :
  0 <= x < 4096 => 0 <= y < 4096 =>
     x %% 256 + 256 * ((x %/ 256 + y * 16) %% 256 %% 16) = x
  /\ (x %/ 256 + y * 16) %% 256 %/ 16 + 16 * (y %/ 16 %% 256) = y.
proof.
move=> hx hy.
have e: (x %/ 256 + y * 16) %% 256 = x %/ 256 + (y %% 16) * 16 by smt().
by rewrite e; smt().
qed.

lemma tby_dec (A : wpoly) (f : int -> W8.t) (n : int) :
  0 <= n < 256 => (forall j, 0 <= j < 384 => f j = tby A j) => dc12 f n = rep A n.
proof.
move=> hn hf; rewrite /dc12.
have hr: forall k, 0 <= rep A k < 3329 by move=> k; rewrite /rep; smt().
have h0 := hr (2 * (n %/ 2)); have h1 := hr (2 * (n %/ 2) + 1).
have e0: to_uint (f (3 * (n %/ 2))) = rep A (2 * (n %/ 2)) %% 256.
+ rewrite hf 1:/# /tby ifT 1:/# W8.of_uintK /=.
  by have ->: 3 * (n %/ 2) %/ 3 = n %/ 2 by smt().
have e1: to_uint (f (3 * (n %/ 2) + 1))
         = (rep A (2 * (n %/ 2)) %/ 256 + rep A (2 * (n %/ 2) + 1) * 16) %% 256.
+ rewrite hf 1:/# /tby ifF 1:/# ifT 1:/# W8.of_uintK /=.
  by have ->: (3 * (n %/ 2) + 1) %/ 3 = n %/ 2 by smt().
have e2: to_uint (f (3 * (n %/ 2) + 2)) = (rep A (2 * (n %/ 2) + 1) %/ 16) %% 256.
+ rewrite hf 1:/# /tby ifF 1:/# ifF 1:/# W8.of_uintK /=.
  by have ->: (3 * (n %/ 2) + 2) %/ 3 = n %/ 2 by smt().
have [p0 p1] := pack12 (rep A (2 * (n %/ 2))) (rep A (2 * (n %/ 2) + 1)) _ _; 1,2: smt().
rewrite e0 e1 e2; case: (n %% 2 = 0) => hp.
+ by rewrite p0; congr; smt().
by rewrite p1; congr; smt().
qed.

lemma toipolyE (A : wpoly) (n : int) : 0 <= n < 256 => (toipoly (liftw A)).[n] = rep A n.
proof. by move=> hn; rewrite /toipoly Array256.mapiE //= liftwE // incoeffK qE. qed.

lemma tby_enc (A : wpoly) (m : global_mem_t) (p : int) :
  (forall j, 0 <= j < 384 => bat m p j = tby A j) =>
  bytes384 m p = encode12 (toipoly (liftw A)).
proof.
move=> h; have ->: toipoly (liftw A) = decode12 (bytes384 m p); last by rewrite sem_decode12K.
apply Array256.tP => n hn; rewrite toipolyE // decode12E //.
by rewrite (tby_dec A).
qed.

op [opaque] tbinv (r a : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r 384 /\ disjN r 384 a 1024
  /\ (forall j, 0 <= j < 3 * n => bat m r j = tby (coefs_at m0 a) j).

lemma tbinv0 r a m0 : disjN r 384 a 1024 => tbinv r a m0 m0 0.
proof. by move=> hd; rewrite /tbinv /frameN hd /=; smt(). qed.

lemma tbinv_rd r a m0 m n j :
  tbinv r a m0 m n => 0 <= j < 256 => loadW32 m (a + 4 * j) = (coefs_at m0 a).[j].
proof.
by rewrite /tbinv => [#] hf hd _ hj; rewrite coefs_load // (coefs_frameN _ _ _ _ _ hf).
qed.

lemma tbinvS r a m0 m n :
  tbinv r a m0 m n => 0 <= n < 128 =>
  let A = coefs_at m0 a in
  tbinv r a m0
    (storeW8 (storeW8 (storeW8 m (r + 3 * n) (W8.of_int (rep A (2 * n))))
                      (r + (3 * n + 1)) (W8.of_int (rep A (2 * n) %/ 256 + rep A (2 * n + 1) * 16)))
             (r + (3 * n + 2)) (W8.of_int (rep A (2 * n + 1) %/ 16))) (n + 1).
proof.
rewrite /tbinv => [#] hf hd h hn /=; do! split => //.
+ by do 3! (apply frameN_store8; last by smt()).
move=> j hj; rewrite !bat_store.
case: (j = 3 * n + 2) => [->> | h2].
+ by rewrite /tby ifF 1:/# ifF 1:/#; congr; congr; congr; smt().
case: (j = 3 * n + 1) => [->> | h1].
+ rewrite /tby ifF 1:/# ifT 1:/#.
  by have ->: (3 * n + 1) %/ 3 = n by smt().
case: (j = 3 * n) => [->> | h0].
+ rewrite /tby ifT 1:/#.
  by have ->: 3 * n %/ 3 = n by smt().
by apply h; smt().
qed.

lemma tbinv_end r a m0 m :
  tbinv r a m0 m 128 =>
  bytes384 m r = encode12 (toipoly (liftw (coefs_at m0 a))) /\ frameN m0 m r 384.
proof. by rewrite /tbinv => [#] hf _ h; split => //; apply tby_enc. qed.

op rng2q (A : wpoly) = forall j, 0 <= j < 256 => -3329 <= W32.to_sint A.[j] < 6658.

hoare poly_tobytes_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_tobytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 384 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 384 (to_uint _a) 1024 /\ rng2q (coefs_at _m (to_uint _a))
    ==>
    bytes384 Glob.mem (to_uint _r) = encode12 (toipoly (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 384 /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 384 <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rng2q (coefs_at _m (to_uint _a)) /\ 0 <= to_uint v_i <= 128 /\
       tbinv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hq hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 128 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have e2: to_uint (u_mul (W64.of_int 2) v_i{hr}) = 2 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e21: to_uint (u_add (u_mul (W64.of_int 2) v_i{hr}) W64.one) = 2 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e2; smt().
  have e3: to_uint (u_mul (W64.of_int 3) v_i{hr}) = 3 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e31: to_uint (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) = 3 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e3; smt().
  have e32: to_uint (u_add (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) W64.one)
            = 3 * to_uint v_i{hr} + 2.
  + by rewrite uaddc // e31; smt().
  rewrite !addr32 ?e2 ?e21 1..4:/# !(tbinv_rd _ _ _ _ _ _ hinv) 1,2:/#.
  have q0 := hq (2 * to_uint v_i{hr}) _; 1: smt().
  have q1 := hq (2 * to_uint v_i{hr} + 1) _; 1: smt().
  rewrite /u_sext32 !canon_of //.
  rewrite sar_of //= 1:/# sar_of //= 1:/# (shl_of _ 4) //= (or_of _ _ 4) //= 1:/#.
  rewrite !trunc8_and 1..3:/# !addr8 ?e3 ?e31 ?e32 1..3:/# ei.
  split; first by smt().
  split; first by smt().
  by apply (tbinvS _ _ _ _ _ hinv); smt().
auto => /> &hr hsafe hr ha hd hq; split; first by apply tbinv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 128 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e; apply tbinv_end.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_frombytes = ByteDecode_12, without reduction modulo q           *)

op [opaque] fbinv (r a : int) (m0 m : global_mem_t) (n : int) =
     frame32 m0 m r /\ disjN r 1024 a 384
  /\ (forall j, 0 <= j < 2 * n => (coefs_at m r).[j] = W32.of_int (dc12 (bat m0 a) j)).

lemma fbinv0 r a m0 : disjN r 1024 a 384 => fbinv r a m0 m0 0.
proof. by move=> hd; rewrite /fbinv /frame32 hd /=; smt(). qed.

lemma fbinv_rd r a m0 m n j :
  fbinv r a m0 m n => 0 <= j < 384 => loadW8 m (a + j) = bat m0 a j.
proof. by rewrite /fbinv => [#] hf hd _ hj; rewrite /bat /loadW8 hf //; smt(). qed.

lemma fbinvS r a m0 m n :
  fbinv r a m0 m n => 0 <= n < 128 =>
  let x = fun i => to_uint (bat m0 a (3 * n + i)) in
  fbinv r a m0
    (storeW32 (storeW32 m (r + 4 * (2 * n)) (W32.of_int (x 0 + 256 * (x 1 %% 16))))
              (r + 4 * (2 * n + 1)) (W32.of_int (x 1 %/ 16 + 16 * x 2))) (n + 1).
proof.
rewrite /fbinv => [#] hf hd h hn /=; do! split => //.
+ by do 2! (apply frame32_store; last by smt()).
move=> j hj; rewrite !coefs_store 1,2:/# !Array256.get_setE 1,2:/#.
case: (j = 2 * n + 1) => [->> | h1].
+ rewrite /dc12 ifF 1:/#.
  by have ->: (2 * n + 1) %/ 2 = n by smt().
case: (j = 2 * n) => [->> | h0].
+ rewrite /dc12 ifT 1:/#.
  by have ->: 2 * n %/ 2 = n by smt().
by apply h; smt().
qed.

lemma fbinv_end r a m0 m :
  fbinv r a m0 m 128 =>
  coefs_at m r = Array256.map W32.of_int (decode12 (bytes384 m0 a)) /\ frame32 m0 m r.
proof.
rewrite /fbinv => [#] hf _ h; split => //; apply Array256.tP => j hj.
by rewrite Array256.mapiE //= decode12E // h.
qed.

lemma pack_lo (x0 x1 : int) :
  0 <= x0 < 256 => 0 <= x1 < 256 =>
  u_and (u_or (W64.of_int x0) (u_shl (W64.of_int x1) (W64.of_int 8))) (W64.of_int 4095)
  = W64.of_int (x0 + 256 * (x1 %% 16)).
proof.
move=> h0 h1; rewrite shl_of // or_of //.
have /= -> := and_of (x0 + x1 * 256) 12 _ _ => //; first by smt().
by congr; smt().
qed.

lemma pack_hi (x1 x2 : int) :
  0 <= x1 < 256 => 0 <= x2 < 256 =>
  u_and (u_or (u_shr (W64.of_int x1) (W64.of_int 4)) (u_shl (W64.of_int x2) (W64.of_int 4)))
        (W64.of_int 4095)
  = W64.of_int (x1 %/ 16 + 16 * x2).
proof.
move=> h1 h2; rewrite shr_of //= 1:/# shl_of //= (or_of _ _ 4) //= 1:/#.
have /= -> := and_of (x1 %/ 16 + x2 * 16) 12 _ _ => //; first by smt().
by congr; smt().
qed.

hoare poly_frombytes_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_frombytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 384 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 384
    ==>
    coefs_at Glob.mem (to_uint _r)
      = Array256.map W32.of_int (decode12 (bytes384 _m (to_uint _a))) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _a + 384 <= 18446744073709551616 /\
       0 <= to_uint v_i <= 128 /\
       fbinv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
- auto => /> &hr hsafe hr ha hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 128 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have e2: to_uint (u_mul (W64.of_int 2) v_i{hr}) = 2 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e21: to_uint (u_add (u_mul (W64.of_int 2) v_i{hr}) W64.one) = 2 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e2; smt().
  have e3: to_uint (u_mul (W64.of_int 3) v_i{hr}) = 3 * to_uint v_i{hr} by rewrite mulc //; smt().
  have e31: to_uint (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) = 3 * to_uint v_i{hr} + 1.
  + by rewrite uaddc // e3; smt().
  have e32: to_uint (u_add (u_add (u_mul (W64.of_int 3) v_i{hr}) W64.one) W64.one)
            = 3 * to_uint v_i{hr} + 2.
  + by rewrite uaddc // e31; smt().
  rewrite !addr32 ?e2 ?e21 1..4:/# !addr8 ?e3 ?e31 ?e32 1..3:/# ei.
  rewrite !(fbinv_rd _ _ _ _ _ _ hinv) 1..3:/#.
  have [z0 b0] := zext8_of (bat _m (to_uint _a) (3 * to_uint v_i{hr})).
  have [z1 b1] := zext8_of (bat _m (to_uint _a) (3 * to_uint v_i{hr} + 1)).
  have [z2 b2] := zext8_of (bat _m (to_uint _a) (3 * to_uint v_i{hr} + 2)).
  rewrite z0 z1 z2 pack_lo // pack_hi // !trunc_of.
  split; first by smt().
  split; first by smt().
  by apply (fbinvS _ _ _ _ _ hinv); smt().
auto => /> &hr hsafe hr ha hd; split; first by apply fbinv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 128 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e; apply fbinv_end.
qed.

(* the coefficients as integers and as elements of Z_q                       *)
lemma dec_coefs (C : wpoly) (b : W8.t Array384.t) :
  C = Array256.map W32.of_int (decode12 b) =>
     (forall j, 0 <= j < 256 => W32.to_sint C.[j] = (decode12 b).[j] /\ 0 <= W32.to_sint C.[j] < 4096)
  /\ liftw C = ofipoly (decode12 b).
proof.
move=> ->.
have h: forall j, 0 <= j < 256 => W32.to_sint (W32.of_int (decode12 b).[j]) = (decode12 b).[j]
                                 /\ 0 <= (decode12 b).[j] < 4096.
+ move=> j hj; have hb: 0 <= (decode12 b).[j] < 4096.
  + rewrite /decode12 Array256.get_of_list // dec12_nth 1:/#.
    + by rewrite Array384.size_to_list /#.
    by apply dc12_bnd.
  split => //; rewrite W32.of_sintK /W32.smod /=.
  by rewrite (pmod_small _ 4294967296) 1:/# ifF 1:/#.
split => [j hj | ]; first by rewrite Array256.mapiE //=; smt().
apply Array256.tP => j hj.
by rewrite liftwE // /ofipoly !Array256.mapiE //=; have [-> _] := h j hj.
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_frommsg = Decompress_1 (ByteDecode_1 msg)                       *)

op mbit (f : int -> W8.t) (n : int) : bool = (f (n %/ 8)).[n %% 8].

op [opaque] fminv (r a : int) (m0 m : global_mem_t) (n : int) =
     frame32 m0 m r /\ disjN r 1024 a 32
  /\ (forall j, 0 <= j < n =>
        (coefs_at m r).[j] = W32.of_int (if mbit (bat m0 a) j then 1665 else 0)).

lemma fminv0 r a m0 : disjN r 1024 a 32 => fminv r a m0 m0 0.
proof. by move=> hd; rewrite /fminv /frame32 hd /=; smt(). qed.

lemma fminv_rd r a m0 m n j :
  fminv r a m0 m n => 0 <= j < 32 => loadW8 m (a + j) = bat m0 a j.
proof. by rewrite /fminv => [#] hf hd _ hj; rewrite /bat /loadW8 hf //; smt(). qed.

lemma fminvS r a m0 m i j :
  fminv r a m0 m (8 * i + j) => 0 <= i < 32 => 0 <= j < 8 =>
  fminv r a m0 (storeW32 m (r + 4 * (8 * i + j))
                  (W32.of_int (if (bat m0 a i).[j] then 1665 else 0))) (8 * i + (j + 1)).
proof.
rewrite /fminv => [#] hf hd h hi hj; do! split => //.
+ by apply frame32_store; last by smt().
move=> l hl; rewrite coefs_store 1:/# Array256.get_setE 1:/#.
case: (l = 8 * i + j) => [->> | hne]; last by apply h; smt().
rewrite /mbit; have ->: (8 * i + j) %/ 8 = i by smt().
by have ->: (8 * i + j) %% 8 = j by smt().
qed.

lemma fminv_end r a m0 m :
  fminv r a m0 m 256 =>
     liftw (coefs_at m r) = decompress_poly 1 (decode1 (bytes32 m0 a))
  /\ (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at m r).[j] <= 1665)
  /\ frame32 m0 m r.
proof.
rewrite /fminv => [#] hf _ h; do! split => //; last first.
+ by move=> j hj; rewrite h //; case: (mbit (bat m0 a) j) => _; rewrite W32.of_sintK /W32.smod.
apply Array256.tP => j hj.
rewrite liftwE // h // /decompress_poly Array256.mapiE //= decode1E // -/(mbit (bat m0 a) j).
have := b_encode_sem (mbit (bat m0 a) j); rewrite /b_encode /b2i => <-.
by case: (mbit (bat m0 a) j) => _; rewrite W32.of_sintK /W32.smod //= /trueval qE.
qed.

lemma msg_mask (w : W8.t) (j : W64.t) :
  to_uint j < 8 =>
  u_trunc32 (u_and (u_sub W64.zero (u_and (u_shr (u_zext8 w) j) W64.one)) (W64.of_int 1665))
  = W32.of_int (if w.[to_uint j] then 1665 else 0).
proof.
move=> hj; have h0 := W64.to_uint_cmp j; have [-> hb] := zext8_of w.
rewrite -{1}(W64.to_uintK j) shr_of 1,2:/#.
have hr: 0 <= to_uint w %/ 2 ^ to_uint j < 18446744073709551616 by smt(expr_gt0 divz_ge0 leq_div).
have /= -> := and_of (to_uint w %/ 2 ^ to_uint j) 1 hr _ => //.
rewrite -W8.b2i_get 1:/#; case: (w.[to_uint j]) => _ //=.
+ have ->: u_sub W64.zero W64.one = W64.onew by rewrite /u_sub -W64.minus_one; ring.
  by rewrite /u_and W64.and1w trunc_of.
qed.

hoare poly_frommsg_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_frommsg :
    v_r = _r /\ v_msg = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 32
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = decompress_poly 1 (decode1 (bytes32 _m (to_uint _a))) /\
    (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j] <= 1665) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_msg = _a /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _a + 32 <= 18446744073709551616 /\
       0 <= to_uint v_i <= 32 /\
       fminv (to_uint _r) (to_uint _a) _m Glob.mem (8 * to_uint v_i)).
- wp; while (v_r = _r /\ v_msg = _a /\ UGhost.safe /\
       to_uint _r + 1024 <= 18446744073709551616 /\ to_uint _a + 32 <= 18446744073709551616 /\
       0 <= to_uint v_i < 32 /\ 0 <= to_uint v_j <= 8 /\
       v_byte = u_zext8 (bat _m (to_uint _a) (to_uint v_i)) /\
       fminv (to_uint _r) (to_uint _a) _m Glob.mem (8 * to_uint v_i + to_uint v_j)).
  + auto => /> &hr hsafe hr ha hi0 hi1 hj0 hj1 hinv hlt.
    have hj: to_uint v_j{hr} < 8 by move: hlt; rewrite ltc //; smt().
    have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
    have ex := idx8 v_i{hr} v_j{hr} hi1 hj.
    rewrite addr32 ?ex 1,2:/# ej msg_mask //.
    split; first by smt().
    split; first by smt().
    by apply (fminvS _ _ _ _ _ _ hinv); smt().
  auto => /> &hr hsafe hr ha hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 32 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  rewrite addr8 1:/# (fminv_rd _ _ _ _ _ _ hinv) 1:/#.
  split; first by smt().
  move=> mem safe j hn hsf _ hj0 hj1 _ hinv'.
  have ej: to_uint j = 8 by move: hn; rewrite ltc //; smt().
  rewrite ei; split; first by smt().
  by have ->: 8 * (to_uint v_i{hr} + 1) = 8 * to_uint v_i{hr} + to_uint j by smt().
auto => /> &hr hsafe hr ha hd; split; first by apply fminv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 32 by move: hn; rewrite ltc //; smt().
move: hinv; rewrite e /= => /fminv_end [-> [h hf]].
by split => //; split => // j h0 h1; have := h j _; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_poly_tomsg = ByteEncode_1 (Compress_1 a)                             *)

op cbit (A : wpoly) (n : int) : bool = Compress 1 (incoeff (W32.to_sint A.[n])) = 1.

lemma cbitE (A : wpoly) (n : int) : Compress 1 (incoeff (W32.to_sint A.[n])) = b2i (cbit A n).
proof.
rewrite /cbit b_decode_sem.
by case: (b_decode (incoeff (W32.to_sint A.[n]))).
qed.

op mby (A : wpoly) (n : int) : W8.t = W8.init (fun b => cbit A (8 * n + b)).

op [opaque] tminv (r a : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r 32 /\ disjN r 32 a 1024
  /\ (forall j, 0 <= j < n => bat m r j = mby (coefs_at m0 a) j).

lemma tminv0 r a m0 : disjN r 32 a 1024 => tminv r a m0 m0 0.
proof. by move=> hd; rewrite /tminv /frameN hd /=; smt(). qed.

lemma tminv_rd r a m0 m n j :
  tminv r a m0 m n => 0 <= j < 256 => loadW32 m (a + 4 * j) = (coefs_at m0 a).[j].
proof.
by rewrite /tminv => [#] hf hd _ hj; rewrite coefs_load // (coefs_frameN _ _ _ _ _ hf).
qed.

lemma tminvS r a m0 m n :
  tminv r a m0 m n => 0 <= n < 32 =>
  tminv r a m0 (storeW8 m (r + n) (mby (coefs_at m0 a) n)) (n + 1).
proof.
rewrite /tminv => [#] hf hd h hn; do! split => //.
+ by apply frameN_store8; last by smt().
by move=> j hj; rewrite bat_store; case: (j = n) => [->> // | hne]; apply h; smt().
qed.

lemma tminv_end r a m0 m :
  tminv r a m0 m 32 =>
  bytes32 m r = encode1 (compress_poly 1 (liftw (coefs_at m0 a))) /\ frameN m0 m r 32.
proof.
rewrite /tminv => [#] hf _ h; split => //.
have ->: compress_poly 1 (liftw (coefs_at m0 a)) = decode1 (bytes32 m r); last by rewrite sem_decode1K.
apply Array256.tP => n hn.
rewrite decode1E // h 1:/# /mby W8.initiE 1:/# /= /compress_poly Array256.mapiE //= liftwE // cbitE.
by congr; congr; smt().
qed.

(* the accumulator after j coefficients of byte i                            *)
op acc_ok (A : wpoly) (acc : W64.t) (i j : int) =
  forall b, acc.[b] = (0 <= b < j /\ cbit A (8 * i + b)).

lemma acc0 A i : acc_ok A W64.zero i 0.
proof. by move=> b; rewrite W64.zerowE /#. qed.

lemma accS A acc i j (J : W64.t) :
  acc_ok A acc i j => 0 <= j < 8 => to_uint J = j =>
  acc_ok A (u_or acc (u_shl (W64.of_int (b2i (cbit A (8 * i + j)))) J)) i (j + 1).
proof.
move=> h hj hJ b; rewrite /u_or /u_shl hJ pmod_small 1:/# W64.orwE W64.shlwE h.
case: (cbit A (8 * i + j)) => hc; rewrite /b2i /=.
+ rewrite W64.nth_one; case: (b = j) => [->> | hne]; first by rewrite hc /#.
  by smt().
by case: (b = j) => [->> | hne]; smt().
qed.

lemma acc_byte A acc i : acc_ok A acc i 8 => u_trunc8 acc = mby A i.
proof.
move=> h; apply W8.wordP => b hb; rewrite /u_trunc8 /mby W8.initiE //= W8.of_intwE hb /=.
rewrite /W8.int_bit modz_pow2_div 1:/# modz_dvd.
+ by have /= := dvdz_exp2l 2 1 (8 - b); apply => /#.
by have := h b; rewrite W64.get_to_uint; smt().
qed.

lemma cmp_step (w : W32.t) :
  -3329 <= W32.to_sint w < 3329 =>
  let t = u_add (u_sext32 w)
                (u_and (u_sar (u_sext32 w) (W64.of_int 63)) (W64.of_int 3329)) in
  u_and (u_shr (u_mul (u_add (u_shl t W64.one) (W64.of_int 1665)) (W64.of_int 80635))
               (W64.of_int 28)) W64.one
  = W64.of_int (Compress 1 (incoeff (W32.to_sint w))).
proof.
move=> hw /=; rewrite /u_sext32 canon1_of //.
pose x := W32.to_sint w %% 3329.
have hx: 0 <= x < 3329 by rewrite /x /#.
have /= -> := shl_of x 1 _ => //.
rewrite /u_add -W64.of_intD /u_mul W64.of_intM' shr_of //= 1:/#.
have /= -> := and_of ((x * 2 + 1665) * 80635 %/ 268435456) 1 _ _ => //; first by smt().
by rewrite -compress_alt_compress // /compress_alt incoeffK qE /= -/x.
qed.

op rngq (A : wpoly) = forall j, 0 <= j < 256 => -3329 <= W32.to_sint A.[j] < 3329.

hoare poly_tomsg_h (_r _a : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_poly_tomsg :
    v_msg = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 32 (to_uint _a) 1024 /\ rngq (coefs_at _m (to_uint _a))
    ==>
    bytes32 Glob.mem (to_uint _r)
      = encode1 (compress_poly 1 (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 32 /\ UGhost.safe.
proof.
proc.
while (v_msg = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 32 <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rngq (coefs_at _m (to_uint _a)) /\ 0 <= to_uint v_i <= 32 /\
       tminv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i)).
- wp; while (v_msg = _r /\ v_a = _a /\ UGhost.safe /\
       to_uint _r + 32 <= 18446744073709551616 /\ to_uint _a + 1024 <= 18446744073709551616 /\
       rngq (coefs_at _m (to_uint _a)) /\ 0 <= to_uint v_i < 32 /\ 0 <= to_uint v_j <= 8 /\
       tminv (to_uint _r) (to_uint _a) _m Glob.mem (to_uint v_i) /\
       acc_ok (coefs_at _m (to_uint _a)) v_acc (to_uint v_i) (to_uint v_j)).
  + auto => /> &hr hsafe hr ha hq hi0 hi1 hj0 hj1 hinv hacc hlt.
    have hj: to_uint v_j{hr} < 8 by move: hlt; rewrite ltc //; smt().
    have ej: to_uint (u_add v_j{hr} W64.one) = to_uint v_j{hr} + 1 by rewrite uaddc //; smt().
    have ex := idx8 v_i{hr} v_j{hr} hi1 hj.
    rewrite addr32 ?ex 1,2:/# (tminv_rd _ _ _ _ _ _ hinv) 1:/# ej.
    rewrite cmp_step; first by apply hq; smt().
    rewrite cbitE; split; first by smt().
    split; first by smt().
    by apply accS => //; smt().
  auto => /> &hr hsafe hr ha hq hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < 32 by move: hlt; rewrite ltc //; smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  split; first by split => //; apply acc0.
  move=> safe acc j hn hsf _ hj0 hj1 hacc.
  have ej: to_uint j = 8 by move: hn; rewrite ltc //; smt().
  move: hacc; rewrite ej => hacc.
  rewrite addr8 1:/# ei (acc_byte _ _ _ hacc); split; first by smt().
  by apply tminvS.
auto => /> &hr hsafe hr ha hd hq; split; first by apply tminv0.
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = 32 by move: hn; rewrite ltc //; smt().
by move: hinv; rewrite e; apply tminv_end.
qed.

(* ------------------------------------------------------------------------- *)
(* Termination                                                                *)

lemma poly_tobytes_ll : islossless UMlkem.f_mlkem_poly_tobytes.
proof.
proc; while (0 <= to_uint v_i <= 128) (128 - to_uint v_i).
+ by move=> z; auto => /> &hr h0 h1 hlt; have := step_ok v_i{hr} 128 _ _ hlt; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

lemma poly_frombytes_ll : islossless UMlkem.f_mlkem_poly_frombytes.
proof.
proc; while (0 <= to_uint v_i <= 128) (128 - to_uint v_i).
+ by move=> z; auto => /> &hr h0 h1 hlt; have := step_ok v_i{hr} 128 _ _ hlt; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

lemma poly_frommsg_ll : islossless UMlkem.f_mlkem_poly_frommsg.
proof.
proc; while (0 <= to_uint v_i <= 32) (32 - to_uint v_i).
+ move=> z; wp; while (0 <= to_uint v_j <= 8) (8 - to_uint v_j).
  + by move=> z'; auto => /> &hr h0 h1 hlt; have := step_ok v_j{hr} 8 _ _ hlt; smt().
  auto => /> &hr h0 h1 hlt; have h := step_ok v_i{hr} 32 _ _ hlt; 1,2: smt().
  move=> j; split; last by smt().
  by move=> hj0 hj1 hn; rewrite ltc //; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

lemma poly_tomsg_ll : islossless UMlkem.f_mlkem_poly_tomsg.
proof.
proc; while (0 <= to_uint v_i <= 32) (32 - to_uint v_i).
+ move=> z; wp; while (0 <= to_uint v_j <= 8) (8 - to_uint v_j).
  + by move=> z'; auto => /> &hr h0 h1 hlt; have := step_ok v_j{hr} 8 _ _ hlt; smt().
  auto => /> &hr h0 h1 hlt; have h := step_ok v_i{hr} 32 _ _ hlt; 1,2: smt().
  move=> j; split; last by smt().
  by move=> hj0 hj1 hn; rewrite ltc //; smt().
by auto => /> i h0 h1 hn; rewrite ltc //; smt().
qed.

(* ------------------------------------------------------------------------- *)
(* Probability 1 versions                                                     *)

phoare poly_tobytes_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_tobytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 384 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 384 (to_uint _a) 1024 /\ rng2q (coefs_at _m (to_uint _a))
    ==>
    bytes384 Glob.mem (to_uint _r) = encode12 (toipoly (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 384 /\ UGhost.safe ] = 1%r.
proof. by conseq poly_tobytes_ll (poly_tobytes_h _r _a _m). qed.

phoare poly_frombytes_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_frombytes :
    v_r = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 384 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 384
    ==>
    (forall j, 0 <= j < 256 =>
       W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j]
       = (decode12 (bytes384 _m (to_uint _a))).[j]) /\
    liftw (coefs_at Glob.mem (to_uint _r)) = ofipoly (decode12 (bytes384 _m (to_uint _a))) /\
    cbnd (coefs_at Glob.mem (to_uint _r)) 4095 /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof.
conseq poly_frombytes_ll (: _ ==> _) => //.
conseq (poly_frombytes_h _r _a _m) => />.
move=> &hr hsafe hr ha hd mem safe hc hf hs.
have [h hl] := dec_coefs _ _ hc; rewrite hl /=; split.
+ by move=> j h0 h1; have := h j _; smt().
by rewrite /cbnd => j hj; have := h j hj; smt().
qed.

phoare poly_frommsg_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_frommsg :
    v_r = _r /\ v_msg = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 1024 <= W64.modulus /\ to_uint _a + 32 <= W64.modulus /\
    disjN (to_uint _r) 1024 (to_uint _a) 32
    ==>
    liftw (coefs_at Glob.mem (to_uint _r)) = decompress_poly 1 (decode1 (bytes32 _m (to_uint _a))) /\
    (forall j, 0 <= j < 256 => 0 <= W32.to_sint (coefs_at Glob.mem (to_uint _r)).[j] <= 1665) /\
    frame32 _m Glob.mem (to_uint _r) /\ UGhost.safe ] = 1%r.
proof. by conseq poly_frommsg_ll (poly_frommsg_h _r _a _m). qed.

phoare poly_tomsg_ph (_r _a : W64.t) (_m : global_mem_t) :
  [ UMlkem.f_mlkem_poly_tomsg :
    v_msg = _r /\ v_a = _a /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _r + 32 <= W64.modulus /\ to_uint _a + 1024 <= W64.modulus /\
    disjN (to_uint _r) 32 (to_uint _a) 1024 /\ rngq (coefs_at _m (to_uint _a))
    ==>
    bytes32 Glob.mem (to_uint _r)
      = encode1 (compress_poly 1 (liftw (coefs_at _m (to_uint _a)))) /\
    frameN _m Glob.mem (to_uint _r) 32 /\ UGhost.safe ] = 1%r.
proof. by conseq poly_tomsg_ll (poly_tomsg_h _r _a _m). qed.

(* outputs of the arithmetic functions meet the range conditions             *)
(* the encodings are inverse to each other on the values used above          *)
lemma dec12_enc12 (p : poly) : decode12 (encode12 (toipoly p)) = toipoly p.
proof.
have hp: forall j, 0 <= j < 256 => 0 <= (toipoly p).[j] < 2 ^ 12.
+ by move=> j hj; rewrite /toipoly Array256.mapiE //=; smt(rg_asint qE).
rewrite /encode12 /decode12 Array384.of_listK.
+ by rewrite (size_encode 1 12) // Array256.size_to_list.
rewrite -encodeK //.
+ by rewrite Array256.size_to_list.
+ by rewrite allP => x /mkseqP [j [hj ->]] /=; apply hp.
by apply Array256.to_listK.
qed.

lemma enc12_dec12 (p : poly) : ofipoly (decode12 (encode12 (toipoly p))) = p.
proof.
rewrite dec12_enc12.
by apply Array256.tP => j hj; rewrite /ofipoly /toipoly !Array256.mapiE //= asintK.
qed.

lemma msg_roundtrip (b : W8.t Array32.t) :
  encode1 (compress_poly 1 (decompress_poly 1 (decode1 b))) = b.
proof.
have ->: compress_poly 1 (decompress_poly 1 (decode1 b)) = decode1 b; last by rewrite sem_decode1K.
apply Array256.tP => j hj; rewrite /compress_poly /decompress_poly !Array256.mapiE //=.
have := decode1_bnd b j hj; pose x := (decode1 b).[j]; move=> hx.
have e: x = if x = 1 then 1 else 0 by smt().
rewrite {1}e -b_encode_sem b_decode_sem /b_decode /b_encode.
by case: (x = 1) => h; smt(trueval_int falseval_int qE).
qed.

(* ------------------------------------------------------------------------- *)
(* mlkem_polyvec_tobytes, mlkem_polyvec_frombytes                             *)

lemma bytes_frameN m0 m p n x :
  frameN m0 m p n => disjN p n x 384 => bytes384 m x = bytes384 m0 x.
proof.
move=> hf hd; apply Array384.tP => i hi.
by rewrite /bytes384 !Array384.initiE //= /bat /loadW8 hf //; smt().
qed.

(* pointer to block i of 384 bytes, as computed by the code: r + 384 i        *)
lemma lea_block (v i : W64.t) (k : int) :
  to_uint v + 384 * k <= 18446744073709551616 => 0 <= to_uint i < k =>
     to_uint (u_mul (W64.of_int 384) i) = 384 * to_uint i
  /\ to_uint (u_lea8 v (u_mul (W64.of_int 384) i)) = to_uint v + 384 * to_uint i.
proof.
move=> hv hi; have h0 := W64.to_uint_cmp v.
have e: to_uint (u_mul (W64.of_int 384) i) = 384 * to_uint i by rewrite mulc //; smt().
by split => //; rewrite /u_lea8 W64.to_uintD_small e //=; smt().
qed.

op [opaque] vtinv (r a k : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r (384 * k) /\ disjN r (384 * k) a (1024 * k)
  /\ (forall j, 0 <= j < n =>
        bytes384 m (r + 384 * j) = encode12 (toipoly (liftw (vec_at m0 a j)))).

lemma vtinv0 r a k m0 : disjN r (384 * k) a (1024 * k) => vtinv r a k m0 m0 0.
proof. by move=> hd; rewrite /vtinv /frameN hd /=; smt(). qed.

lemma vtinv_rd r a k m0 m n :
  vtinv r a k m0 m n => 0 <= n < k => coefs_at m (a + 1024 * n) = vec_at m0 a n.
proof.
rewrite /vtinv => [#] hf hd _ hn.
by rewrite (coefs_frameN _ _ _ _ _ hf) //; smt().
qed.

lemma vtinvS r a k m0 m m' n :
  vtinv r a k m0 m n => 0 <= n < k =>
  bytes384 m' (r + 384 * n) = encode12 (toipoly (liftw (vec_at m0 a n))) =>
  frameN m m' (r + 384 * n) 384 => vtinv r a k m0 m' (n + 1).
proof.
rewrite /vtinv => [#] hf hd h hn he hf'; do! split => //.
+ by move=> x hx; rewrite hf' 1:/#; apply hf.
move=> j hj; case: (j = n) => [->> // | hne].
by rewrite (bytes_frameN _ _ _ _ _ hf') 1:/#; apply h; smt().
qed.

lemma vtinv_end r a k m0 m :
  vtinv r a k m0 m k =>
  (forall j, 0 <= j < k =>
     bytes384 m (r + 384 * j) = encode12 (toipoly (liftw (vec_at m0 a j)))) /\
  frameN m0 m r (384 * k).
proof. by rewrite /vtinv => [#] hf _ h; split. qed.

hoare polyvec_tobytes_h (_r _a _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_tobytes :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\
    to_uint _r + 384 * to_uint _k <= W64.modulus /\ to_uint _a + 1024 * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) (384 * to_uint _k) (to_uint _a) (1024 * to_uint _k) /\
    (forall j, 0 <= j < to_uint _k => rng2q (vec_at _m (to_uint _a) j))
    ==>
    (forall j, 0 <= j < to_uint _k =>
       bytes384 Glob.mem (to_uint _r + 384 * j)
       = encode12 (toipoly (liftw (vec_at _m (to_uint _a) j)))) /\
    frameN _m Glob.mem (to_uint _r) (384 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _r + 384 * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 1024 * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) (384 * to_uint _k) (to_uint _a) (1024 * to_uint _k) /\
       (forall j, 0 <= j < to_uint _k => rng2q (vec_at _m (to_uint _a) j)) /\
       0 <= to_uint v_i <= to_uint _k /\
       vtinv (to_uint _r) (to_uint _a) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_tobytes_h v_pb v_pp Glob.mem).
  auto => /> &hr hsafe hk hr ha hd hq hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [a1 a2] := lea_poly _a v_i{hr} (to_uint _k) ha _; 1: smt().
  have [r1 r2] := lea_block _r v_i{hr} (to_uint _k) hr _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vtinv_rd _ _ _ _ _ _ hinv _; 1: smt().
  rewrite a1 a2 r1 r2 ei hc.
  split; first by have := hq (to_uint v_i{hr}) _; smt().
  move=> _ _ _ _ _ _ _ _ mem safe he hf hs; split; first by smt().
  by apply (vtinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hr ha hd hq; split.
+ by split; [smt(W64.to_uint_cmp) | apply vtinv0].
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vtinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

op [opaque] vfinv (r a k : int) (m0 m : global_mem_t) (n : int) =
     frameN m0 m r (1024 * k) /\ disjN r (1024 * k) a (384 * k)
  /\ (forall j, 0 <= j < n =>
        vec_at m r j = Array256.map W32.of_int (decode12 (bytes384 m0 (a + 384 * j)))).

lemma vfinv0 r a k m0 : disjN r (1024 * k) a (384 * k) => vfinv r a k m0 m0 0.
proof. by move=> hd; rewrite /vfinv /frameN hd /=; smt(). qed.

lemma vfinv_rd r a k m0 m n :
  vfinv r a k m0 m n => 0 <= n < k => bytes384 m (a + 384 * n) = bytes384 m0 (a + 384 * n).
proof.
rewrite /vfinv => [#] hf hd _ hn.
by rewrite (bytes_frameN _ _ _ _ _ hf) //; smt().
qed.

lemma vfinvS r a k m0 m m' n :
  vfinv r a k m0 m n => 0 <= n < k =>
  coefs_at m' (r + 1024 * n) = Array256.map W32.of_int (decode12 (bytes384 m0 (a + 384 * n))) =>
  frame32 m m' (r + 1024 * n) => vfinv r a k m0 m' (n + 1).
proof.
rewrite /vfinv => [#] hf hd h hn he hf'; do! split => //.
+ by move=> x hx; rewrite hf' 1:/#; apply hf.
move=> j hj; case: (j = n) => [->> // | hne].
by rewrite (vec_frame32 m m' r n k j) // 1,2:/#; apply h; smt().
qed.

lemma vfinv_end r a k m0 m :
  vfinv r a k m0 m k =>
  (forall j, 0 <= j < k =>
     vec_at m r j = Array256.map W32.of_int (decode12 (bytes384 m0 (a + 384 * j)))) /\
  frameN m0 m r (1024 * k).
proof. by rewrite /vfinv => [#] hf _ h; split. qed.

hoare polyvec_frombytes_h (_r _a _k : W64.t) (_m : global_mem_t) :
  UMlkem.f_mlkem_polyvec_frombytes :
    v_r = _r /\ v_a = _a /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\
    to_uint _r + 1024 * to_uint _k <= W64.modulus /\ to_uint _a + 384 * to_uint _k <= W64.modulus /\
    disjN (to_uint _r) (1024 * to_uint _k) (to_uint _a) (384 * to_uint _k)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       vec_at Glob.mem (to_uint _r) j
       = Array256.map W32.of_int (decode12 (bytes384 _m (to_uint _a + 384 * j)))) /\
    frameN _m Glob.mem (to_uint _r) (1024 * to_uint _k) /\ UGhost.safe.
proof.
proc.
while (v_r = _r /\ v_a = _a /\ v_k = _k /\ UGhost.safe /\ to_uint _k < 9223372036854775808 /\
       to_uint _r + 1024 * to_uint _k <= 18446744073709551616 /\
       to_uint _a + 384 * to_uint _k <= 18446744073709551616 /\
       disjN (to_uint _r) (1024 * to_uint _k) (to_uint _a) (384 * to_uint _k) /\
       0 <= to_uint v_i <= to_uint _k /\
       vfinv (to_uint _r) (to_uint _a) (to_uint _k) _m Glob.mem (to_uint v_i)).
- wp; ecall (poly_frombytes_h v_pp v_pb Glob.mem).
  auto => /> &hr hsafe hk hr ha hd hi0 hi1 hinv hlt.
  have hi: to_uint v_i{hr} < to_uint _k by move: hlt; rewrite ltv //; smt().
  have [r1 r2] := lea_poly _r v_i{hr} (to_uint _k) hr _; 1: smt().
  have [a1 a2] := lea_block _a v_i{hr} (to_uint _k) ha _; 1: smt().
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite uaddc //; smt().
  have hc := vfinv_rd _ _ _ _ _ _ hinv _; 1: smt().
  rewrite a1 a2 r1 r2 ei hc.
  split; first by smt().
  move=> _ _ _ _ _ _ _ mem safe he hf hs; split; first by smt().
  by apply (vfinvS _ _ _ _ _ _ _ hinv) => //; smt().
auto => /> &hr hsafe hk hr ha hd; split.
+ by split; [smt(W64.to_uint_cmp) | apply vfinv0].
move=> mem safe i hn hsf hi0 hi1 hinv.
have e: to_uint i = to_uint _k by move: hn; rewrite ltv //; smt().
move: hinv; rewrite e => /vfinv_end [h hf].
by split => // j h0 h1; apply h.
qed.

lemma polyvec_tobytes_ll : islossless UMlkem.f_mlkem_polyvec_tobytes.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_tobytes_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

lemma polyvec_frombytes_ll : islossless UMlkem.f_mlkem_polyvec_frombytes.
proof.
proc; while true (to_sint v_k - to_sint v_i); last by auto; smt().
by move=> z; wp; call poly_frombytes_ll; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

(* p <- ByteDecode_12 a; b <- ByteEncode_12 p. The modulus check of FIPS 203,
   section 7.2, compares b with a.                                            *)
module UEnc = {
  proc recode (v_p v_a v_b v_k : W64.t) : unit = {
    UMlkem.f_mlkem_polyvec_frombytes(v_p, v_a, v_k);
    UMlkem.f_mlkem_polyvec_tobytes(v_b, v_p, v_k);
  }
}.

lemma dec_rng2q (C : wpoly) (b : W8.t Array384.t) :
  C = Array256.map W32.of_int (decode12 b) => rng2q C.
proof. by move=> h j hj; have [c _] := dec_coefs _ _ h; have := c j hj; smt(). qed.

hoare recode_h (_p _a _b _k : W64.t) (_m : global_mem_t) :
  UEnc.recode :
    v_p = _p /\ v_a = _a /\ v_b = _b /\ v_k = _k /\ Glob.mem = _m /\ UGhost.safe /\
    to_uint _k < 9223372036854775808 /\
    to_uint _p + 1024 * to_uint _k <= W64.modulus /\
    to_uint _a + 384 * to_uint _k <= W64.modulus /\ to_uint _b + 384 * to_uint _k <= W64.modulus /\
    disjN (to_uint _p) (1024 * to_uint _k) (to_uint _a) (384 * to_uint _k) /\
    disjN (to_uint _b) (384 * to_uint _k) (to_uint _p) (1024 * to_uint _k)
    ==>
    (forall j, 0 <= j < to_uint _k =>
       bytes384 Glob.mem (to_uint _b + 384 * j)
       = encode12 (toipoly (ofipoly (decode12 (bytes384 _m (to_uint _a + 384 * j)))))) /\
    (forall x, !(to_uint _p <= x < to_uint _p + 1024 * to_uint _k) =>
               !(to_uint _b <= x < to_uint _b + 384 * to_uint _k) => Glob.mem.[x] = _m.[x]) /\
    UGhost.safe.
proof.
proc.
ecall (polyvec_tobytes_h v_b v_p v_k Glob.mem).
ecall (polyvec_frombytes_h v_p v_a v_k Glob.mem).
auto => /> &hr hsafe hk hp ha hb hd1 hd2 mem safe h hf hs; split.
+ by move=> j h0 h1; apply (dec_rng2q _ _ (h j _)).
move=> _ mem' safe' h' hf' hs'; split.
+ move=> j h0 h1; rewrite h' //.
  by have [_ ->] := dec_coefs _ _ (h j _).
by move=> x hx1 hx2; rewrite hf' // hf.
qed.

lemma recode_ll : islossless UEnc.recode.
proof. by proc; call polyvec_tobytes_ll; call polyvec_frombytes_ll. qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemEncode_UAGL_Proof.ec ◇
║  kapsam ─ 45746 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  92e0f6b3b79e7e4f3e28d98e8a7c0735095568b5d8457afff5a09ca7bde394bc5a3651e69b40e85b68315234c3f9aca5917dbbd3f8ad5c2a6e02622367c3220d
║
║  3066c410bd8a89d9e5202858b850d60998fa06d9db83732c1c0c0a6b3a159c68a9ede831467eeafca77f7200fdd23f1a74696dbc02d940f544c1212cd44c6cb2
║  bbe90f63bc45a92997d2fe7e0ae056ca05354f5d1238c7e7843ee7beed1e15490ba52957d090eb242a0e5ee91f10da2502da963f223508845825915ee9178bf1
║  e104031780acee47e35c441095a9416e0bf587f877e20973a743a0f98d4cbdc5bd07a0d6fc3e228d6f9dbe2ec92d857898d3077895eab920a4fb63baffc10d4b
║  5c5ef191223675b91d78ed7ecdaa5921277a6d2c36c3e874f05f42a8262bcb8addbafb4422b4b9a18fe3649318a048b1e22eddffd72beb22c291424331fe41ab
║  d7b6129de0ecdab1cd72149f387a13e3d7d471ed03b378ed2336ced6bb627291acafbb64be7ed1561a24335b5a897d7bb1e2812d915d8a21adec1338b7b70b99
║  ac4a4edfe31a033785bbf6f6948994ec3aa61c38af4ca835edb4dc7317bbd568f169b34f90f7fcabe953fe18155bf0e39023a7091b3ccfe6acbe87d209bd4bda
║  092721542d2c9ebf4103b87da07c8c5fd67ff3688af4a6f950098f20bf09a3829f574535d574f587d92b46efc0ded23f900233e32dd85096139307d445f0dfc4
║  311bf791e1402194fead5391e9f0daf8ae34e85b9a6f7adaf8a1e56240a98319b3118886418ec9368d9b015852395f844989e2688edcaa580cc284e798261cd6
║  46025a41efb2e4874f9b67f02790a8d9f356f2402f9ac5488015b5a326f119eb17d2c2036b6792a5d6633d448964cd424f1c8f4a49b14cf4068a89e8ec71d45c
║  27f8b445d8c217546824b0a1704179f20df3efb2f2c629e2abdc687d47e697b9bda4fd0c727e1b419c6433132e2e2fe8376a96d7290f8d747284d29e02e73f54
║  c70b5429ca662d3091fdbc0f39e18782fe2f48863d61ee6af1195b194fd402a66e32b6d914e282fd4046af3c05f281310ec68238a5e16bd34814744d69da2d27
║  f305a4371c3f19bbcddda13b8e55f5fcbb73ce5bd5ebb1b426a0e55479be15d138cdc8fb79672f94680c8b8538e31276256c38c6f591dacef2685cbfee95a6af
║  c6741ee53185ca2c1519c96f85ee1cc9791792c3f791ed5ca2c5cd6e30af739e6a171858024080787454cae2ec2945c8635c0a4860f87e904952cc777090de02
║  fb1b3516ec386b4b4d5916a5d08391ec4c3dfee8dcbc28a68c62d686dae1dc26e39a2e7123486b0300f1ec9659dabaf6dbf016e0285a3dae14d27f7670ebf7d4
║  ce0f94aafaf6d1d70b7f0963ab3e51852df77c68fc046b2cb13c0e7a5672c6eb733172481cf2ddc56fdca3e3f0dabf3fa7f90ebbcbb20e566f4682fa595ac006
║  0c040c9ef2a4c46746c18faa5ca15c75b86b86398c89951415b12f469c33640db0b428bdb1cb788f0dc60560f0fab893bb63a87b8b3b66b15fd0d5be2e18d6e5
║  4fc171a0c34063c174d74efdc352940c0d7e1f82efc065fcc47a10e0a4a87efa8784318a1ebdee0ee8ecc220ce614b72f0e17cb9c9bdff83a3c98a6777e02a29
║  a6c2970868365767c5967c14cd056d658d6921a865c86d505e71b27f98af37101861af71665cf50a0279bf2001e20774f6e6ceaf97e7fcf86de0b87ff2b75924
║  698782d67d1f57abcdc17b5b116eba107202a686d10b7ec85987636a744296eae0b3a497d9f2097155f157224c75aaf7484005fe60a191b1b2f45f3a07de684a
║  97c0013f0fac1e79f6cdfb6f9981c1784d4b7e19c4bd3f66301974d21542bed662487428864860c82b7997fe3e5d0ca12933185a9b995b8d8a3fa77a0371ac5d
║  5ac7761094dcbb5e7e033a17bff549d9b5cd2f96b87a6965cba62953357ec6fc2a7ef4cb28eebb0cb632a3f4bce555b2890b7de88d1265ef2273303f52953d2b
║  32de26fc4d6b3ff9cbfe77d2e758f6e1df68dda6c97bbf297389095303a5d7ccb79678a3c84f94bd2751d1d14f29a865db5de71f3d11029407779aefe7729e28
║  9987c58efe3ff5e1fdad3367160c1e46d5478f0c7a56a7f47fb3e78b0b3e6a1f3dbeace0c04118a41517d76e80d7f750e73b7ea353aec52b99d4085ea7d5856d
║  bb3975138bcdbc727951ecffe5cfceacef02e556cae0b1a817220b9c75dcd26d81f888621189943dfa6ac31f99ff92b6366b5b662138cef8f5bff9a6c432a76b
║  5b31c0ed5aa75a3125443ed0be1e61f2eb2ab72677527821def6f88f4dd87acd04abf01aa9a27b3ceff94bed107975bbbfe75f0c469bbec3efafb2e596575fe3
║  464a35627e220b4b6e075574eff114e1b886014d43b1788058ed376fe34b6a27a3c89dc801e28e2861bf6a2dcd4a324140bdc413170b60d770f5b5fe7acaa469
║  1b3995014905e832ad94be5d95ac046882f593e546e11ca0b35a1609afa005b0c78e9eae6bd2da3247ff2d1db46f7faa35befc9f30051cea19f4b5cc0be99b1d
║  abf0ba675dc33e5248fe205d9ea3cb574ab7510f50ddae95fd61cfb123b7bb95f7a810ffbac19e39b722974b326f3b364de74c5833bccffe5d9a30207abded76
║  d0c807993cd3e87dd97f188013de0c9b0ed3eb6b8b2a63e871182034d8e8fa36df9855e175d5b1b2c1a283a62485c585c6c293dfe57b8cccd55fcbbe261c5bb1
║  167137c543abea220e16143948d6cf90f5299e7da4656989e4fd7fb0859ae4ed41e997943c089baaa30750970ae6d75fa9f055cc3a41874137ad826854f06b1b
║  2c3fb8cb0e0b63045edf6260c8469c19237b407747a4251fe07e8442d7bd2b6aa238cb4d6d5c4178d3c01818823715405e9c95fb20763c995d4f6d4cd69486a7
║  be5a748824f804dc8758e61e093c7da595e3cdcb9981046bb5943c5e9a87eae2aafa562f430f795535a33050b7d8e9ea83e69e4a6ff048733c92b6d94f2bc257
║  9b64ec3a21c68edffa0435b7f8a3d1dc53bf3ab97a35a5a5bf9bdd7387aaad976f8758833ecc1054d7b769bce451bb02be2e080c73e2c6b9d2a762c2cec26e0f
║  d47e14ba0f3fa9b00e5dea006babc114d5382ec9b6d5df6a6726a0e9606eba6f0070c4471432eec4c4b640c7b951e6f23b317148c1d96e394c1713af2f7a36de
║  a2ddc12d5c6fced47d411aeb46f638284ca49e3a7278b78076f5d3cf61b847922a6fc27d27996096552387f1e4d777464291577582484179deddf19b839a6e4a
║  bfc60015617cadddcb9ec37760f00d207b204b15293b971e51f4b0100ba5dbe9c5b555a10d8b52b3940e4c385f626c4f3a698c9df9335db289c295d88f27101a
║  f7717cae86b90c9f76f3e479f0ae30e190a263815bec206a10e1e8335319da77db937980c9569b72abad4d5b885e7ec5a69f59ccbb5e0a3898af77bb4b487253
║  54951af7e1fe64622ee8846301699a5b1373d9cf7d776517fb90cdf2d30da515866f7eba7af97c31c77430b6ec28cc5424a90d69053278a2fc3ac84a5df4dd91
║  50e4fb238a55a5140a948a33b778e4261867c121de2f5a6f6ed4f081074d9e1e6be87c075f03089a6b4917b7cb61452a8fca4bcdbadf2b9c64b6d3d03aeff085
║  80928cb1838078823fbb57df8a015aeeccac91962c69ecba8fe5d4fdb050eaaf8cfd466fe7b2d2198a80bf41bdf5f131200890f72e151dd21741701bcfe56439
║  38e4599a3e10718293eba1b144beaae6a907abbf38d9d703bd5f3327f4801ec8d8b5d90c7885c305705d5923d868df52cd6b99e581c6453d35e759e12b8582ae
║  2fd997fefec16398cdbc2b270a15afdeaad818fbab9cb303f35c2773d2bbae81738b25596a05ad1f9366e05cc685e42485ec9bdefa338ba260224a96e3628ae0
║  7f49fd0ca753a4dd75415dcc416d23b07f1b2ffc1b35818c26591d0f91168747f1f866edc02a4d15c3f0982d0af94d8d4ee0e0995064f3c6271a230cd005e778
║  bfc27913fa155ad0cf12d243e1e53072309b0c6ea199ac6f0605831b3820bb07a22238399b933b09ca4a38cdb3c6f7cce6ff06f3b4351bb13138441beb2573bc
║  1c37c5f0ca64189e06c1b8d41f2638997768ffec0cdedb2830a7600ae16ced123dee5317ba6fc30f27f459adc070012a011ffdcae598c51574d2a3da323d037c
║  5a0a84667b6d3e154af39b8e15d3ad0fdd9cddf1492c7d78bd49b33f2e2153e3fec508895a4d778935c9ad49dcc1652f737f378c67ce48c4ef92b7da488c81b4
║  98ffa1f764d765c06050d44161c97d5f76126702387ca7aa1cd0f276ed91063f9e70a0e49d844f233f7f77762a3c973989241eef2d2319378ac8404ca504180b
║  a1c2918afddd1b5bda2570b9774e8514e561fa89d87aae56abf183f4e3f0a8dd5878b7b341b28a2360fd3e5fd668ee76e1843a472a783a3ee0b2f2b2ff5ab0de
║  afa1c06fc04f532f8fd04afe2f98221ea62202353a232db4ce3dfe771c656b59e3271aeb15b5146dc6b123ead7195830fd624046e331d7e4d89fc1fa969b4e81
║  3fb5995d3a990845b0a9d4cc83c957d133d9cba9d55ba997e6ba91bcc2bb1be38f8fa1acb082c3c623c267091d6832b1fea25b1ceddc87242e4e535b647e68a9
║  a0e2df2c5786d63bd887158fe66ffa688a26d7d174d8dd1e9f4dbf78a5ac3d00c30505683a3cf5a374e160e541ba6b2c89295af37bb9d694a11dcff22cbdc7fc
║  0e3a087a0cf2d90b8e1c3c3a79fd29869894b512be1d1fec59331faef79d476606e19b6b8ac891d6dce96d238272730f4d7343f1cde181f3799336df5d8484a9
║  2f1574fd1b49071c844b73a0953b5505045e1523db735e4b632ccd7a94a261755b05551701e161679ba73c4804e26a43823f02ec09b302e55b38b8197bc9279d
║  4c7b631b62eff4215a42b23769541d76e434c15d1e2495c9f57af963ac9d04050cc9cb0a825e8230599feebf67dbb67943bcbb7f2f5d2f019fd48d75795c49c3
║  4555c20ee7eb6d0487b3884cf57849cd0f5b6f10888ee01bdea8ce07d513ccdf316044a5c1d164ed1a5edf0cc2c2e2b65335d2f68dc8365a5173a6b1e23b4fdb
║  5b26b774a8fb87310d7ce1a243548777fa522d1625ea6fcbcc01f45207d5229e7a2a055a9ac1b49904758514d9c1edc2c7c2e92c5a96a83d782b63085fbad06f
║  cb68652fa22bf008b9fad625464062344534e2a99f0e870f473e1cf2f2b029c7c244ab478f2eebbf58669a0e342886cda11869ec9dca6110e6713b8072515528
║  74b590bf2391b2ab4f52468d990b8147d8e5826a8d45b5b3e06f65d11ea6a259ba2d4317a917e4304f3fb82e0f48efeb11b774723cb0f5c632e438fd9f79e0e5
║  19e928ad456f9207a371dc046149b9b796ca0bdc748852c3f06adfc29e25088ee30e1e0284b16b41cafdf89da576abc7960a8f3e2ea8894fd82e4de3a4091c72
║  4e1e3d6571bdaec712f5f8a7f42754227f0b147059c8e200f11f5627c2d2bf63924739978e2d019237fb7df7d62ae7d850d965753d3dad76b13be1ba5c740817
║  1ef322d8d5fb6a3877f38218392a0c094bfaa9885a5bf71b04c036413c6b4dbfdb83874d7939973fec2bbd3e0ec923f37451e1ce533e5a33b7d154663a734307
║  e2b100cf744eb496c80fec64e4d48c30115a2407674f4cfd4b5d9d12170de6088f8afd6f766f79e48fe0af8bbbbc12382f83ab37b4818580851c628d343224e5
║  4948f8fa8a9e0591fc9934f83fd28d5bc86af988ef6d0a185f1cb29818c5b66133a514877d8e6e844644f687ad9e88e9c18b02f844e85e1f1254a93d067e94ea
║  81bdd606a175e515c51693e95462486a42a64f7d0bde288fd08f2ac46f93658e01a95d44b8e58153e7c1b5dca52a3848b451666cceddd9772346a47c83049eff
║  03ab8cf13693786dac9a156fac4161c9a7eb1032793944477c7af75ef53e6d37270149537ef3266e8a3fc2fdee3fd8df31bdb297225cf129e89b324267cc6fab
║  0f2410bea8b47d7daf4e6b6abca5bacfdaa28d88a6f104c21c76ba74a85b40e2227fbcac65a91ce68bd2edc6d017e5b45edc1e3ea78a6a1c3beb6922466eef36
║  a32577ae487288f4fd77707e4ed149fee0b47bad6ca5778ea4f2dbb09a9a7e5a749243d04b7752fa96ee992e2800c8d66a186b7c43707e78737c8e096446144b
║  57c3a6c2b72065a4d891ee8fb738d7d668da05a0b54636d32987f03b1630ca79d969ff766df564fc5d929e42723885bbd382daf23c072299b73465b3d50c2b44
║  464ee207bf6b5b3d549eb345d889d625eaa8150c3afc2b42d246908db2358a4a40d7cb86a7ea38ed74921dd132b7e5b3545464baf8e738c4ca8d9f066231e18a
║  a23b38ada18e50d851d4b5c728301a843e0214473754adb378d9a8ab4a1fe4172cdd29b25cfa5461301de92230935df495d23f9b6323d8b4688956ce2f5b5a69
║  a5913c400dae4edf857abb2058b47e0ecea11ed10e6403d0bb7deda12b51afd6eadd365e49b72f9c8d6095d543029b73af59e83b85f3eeca7296fcbf52fc5548
║  44788e949fa9c9e5487489a8c3c4f210676c829aa0d4def43e6a96bef1759baaf8152c363a548b9095004865717380cacb2a3d4e506896d2d800000000000000
║  0000000000000000000000080f181d21293139
╚═══ 1 ═══╝
*)
