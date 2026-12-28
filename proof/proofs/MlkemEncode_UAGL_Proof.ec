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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f9a8fb9635ff80dd154d352f4ee7bc702bdb93b061893592cadfb9ebcaea35ac4689af033d7cb8a16145191bbc4252914673788ee8bfe45fcc290014b474710b
║
║  764751130e19e3c1b8dc8acd93c94d449faa863a2e3dd458db2705071850a4081d885831713e9c1a1d303210a3673c481137dcd75ca7be7b8debb5d90a0d05ed
║  c3ad787f164c83482c8b69fff6f29d1a99088d7c45de1263e999f06f386b7e1166bf695ef1db13d32af2d7ca23b48651f63b8481b763f07d96ae33ee0847895a
║  4f9cbc1b2e5ab2f76c5329783075a640846fc9aa268588ccb73c3511b47b1ed986f936ed92186a4621a3f1e0976356dd4c4cea18be2ce7a335f7ab59e9d983f7
║  88a366885596f3c8084ee3f4a58e454c20d0a8d554c310696f684831b8271679f7a1f7fb0836bea1271e94d0bf564dcd726341b590005e08725be0857688fd52
║  af6b0b417511bc00c275239929f839de35a2366f80c77dfa38d201a59af279f71a2b3c167178733bf13754ffc749e44de57a52f4f8bb8dd7aa260ec9c2066dfe
║  bbe3f7236b362339167e4d12a89b6f8bd4938ff12d1eb3752c7efd65f6a0b976cab7499cf68f2163a2634978c1bd098f21d4edb0dd3f04a67a1817a8cfec9298
║  934bfac79f3edddad3927ded18bb8d962d21e7347f36a584e11e6d07f3762f011fc700e4be744af67b1cd0b75279ce70432bb319607ec7599249b0f2446e712f
║  a04f4277bade33f7c210e98d765d08b582c46079be0d6da4e053befc85e52a104e221d3744bc5df16f298ec810bf5e7e1cbcf91d0f0e2d9e4a3eb5b939494dd4
║  f30ebef9ec71979c6b94c497e95231ab388f57a021bcf045a017af4832f16e35e0a2248097050374a3bf83c444f25ff64f1e332833cc95a38ea3f415a0b124d6
║  6d7b3becc1125611de8c272850181557a6b7910cb0e9caaba9f9e11485a02569251dbae9b9aa37219524f27b13a7820aa1aa68fb7012fa4034a47bbd70b6492e
║  832e862d4f46fe9e24a56df697c8a3fe12f2ed3e3fab700aae3075f8a701054b85915b948da6ab1d2ec455d2aecf09701a1ae52e140b2d80e89ec6f25f8c180f
║  719027561f677e0863b07bcadf6a6d6fc3dcc49fd9b7b8f471af8565da265b6e937672570d284d7c3bd38a0b179f25f1569a6f28e3c54da4813cc3a204388be7
║  1ef3e243c09c7a662b3e5b4a3ad543cdfae573940f81b827e02149f30f81345f8218deab8eab32cd1e80eda7a3dc7112b7e9b953ce43d01fe05cb50ab30d541a
║  5092d1dc4e7dc6540c3b7594f32fcf73bee512148540aeae613c5189ee15df35dc4305b06997d3fc0d861a107197da924efb6f05d562a1cae050f32f02c7caba
║  b4a8f24f7feaa949d20757e8fd419d1ae7d2bb24f58ab194c365e14d0d8da4c10b222484f55d26fdfea8b102ee422253ca72c2d1f28d227ed354f97cdf36c641
║  1899138dc8460b14797578864b9ac48808662c16c12c9b166ddc021b99b373907860d3b8cbb6f1967e88a6e851131bd44bb6d119c3aef2b64e7e1d77337418df
║  963f2443a0757753049aaf0b761dca77a5edc524c1020770c6200f55edb2a172e8223e73a2de2960bc1657c172723a20758ea611e423e634814c8287a38698dd
║  03b518b676db2a06f656671658f39a848d8bb81c13e36f824e1f52ae27cdd0fc92c52cc63454550911455216fcaaefe13132561ec093e126d26251357f222a6d
║  160cab43a7abe6704c5ab5f4d7e797991c38c3745068b713ed4c401057092ca08649dababba87d534e6172e94cf356ed6c6b931c8ab5943643f93fe3af8ccce1
║  b3b142ab8bb1c4bd42809187cb562258b8a224136c904c413a1d6a9d440ff8235c494c3665d1a391e431748c741caf01d54bf4d3f7dd420cea1f6377c8c044a4
║  4c8d3822909d2c1c39315427f8f5537334f5e6db30a922635571c9ff80fd760b2082457559eb6c21aeb8ccdd2d8e5a4488548898f567969573d21839ccc74fdf
║  3f78ae674726c7762bd06d2a683d32b944e41f038c33172adfc1e541b48df1e2aee05a846c500733e9fb25adb7962f8ac23b46a411299ebe387d347e52f5ce6c
║  ed5c8c6ed690771169a29f1ed7ac5eae52acdfa9ff2cb3e46dae187ce9f6a4195a49ea81424960d54c2ba2f08ce929061eb199efa0442884ee389b46f7230fb3
║  1b7b1a797218b31c15ad46b5d0a16ab8720292c0205024fb4ad4c679b80be4a67e69bac28de8c24441e472bf9f6fd1aea5ff73271d45510d636c4688d3ee1b78
║  5c4218d33cbd1085f35f798c48d14ae4bea78a7b772378f2257054826c2eace44f2fc6570a72514bf90ff36c5fc43e2c452fa64752e0155c9b104d7d3c23649c
║  2edc6d62f4c8d370e687952c1310d3b8e3eef00593271983f4788dcbf3b3b548d09aae6c324fbd6d0635126b5f90c041f9e2e1f669c8f233989ed79518eb48cc
║  f3323b0830cc2b43e5567ce190e9927e174213c8b46d8d5c46072030f10388c9fecf3fffae7102a8ed5447a07ff2a50af06eeb8b347a332a8a2d9591f2fc577c
║  5bbe0b2acc0fe6f81ca21ed684d20072db651f4199ef0c681acb251f1d2ad7f90a1d12e5cfd53206de4f432d028bc53efc16c40ce6b7386de5ac8c7742ee758a
║  494676d9878378ab94cc19c3fb0aa0754fe59fb57fe679b12edefb2997651d89faa2c287984fc150499d7e6a97b2ce860c613f71b167bef4b43a4f70edd930dc
║  c47b0f8f3769e99a3766295cf1a5650a6b752572c580bd8066275c5854723cadc021775fafe2cfae14f4c3904aef210f5ed5b9c95d6e95e50f2a89f88831ae7e
║  7700bb49780285b67e1e9b61c496b68ba82cd68b09726ada40d97d2a184cf396a14adacb1e0757d7c04223df9ddb9cf2aab3992802898f4b47841432098bf1db
║  3845a8ead5126a43da8d04960abd729ecd5259c1977fa4b0d33d7d50c21ed0f72696da1961bab2598f486f37d38d3a45a1934e964e932e3de7acc2751278c237
║  fb96109325b3ca12203fa3d2deb3cae23c53121088fc37722456674a4b3b22b29fd47ba403e9facdbc7ce428d100f9f9f5fe638c82683858bb0a67844358c7ff
║  16ea4d84a1777ea243b4c38e86ad8314e6e6faf3e813abdb06000ad7c7433eb0fc6cce8878851ad3bcc6d5688e5d53b9b374ea6f1b836b8d712da24f887672a3
║  86e76f921de87b8700fd1edc70568ca5f9f3300e853664846bab7becea503e28b872bd23802febe51440267bcf643fdbe3538c3f4c5bafc3c8caf35abcb53522
║  c1498c00f8b96309890497dad7bfd65c96d3895e698e5fd59506210449da65b8c198ddbbd7e8ad9318455b77d4161503b30b13cf98f648b77b5066138fc29ccb
║  e0176e12aae56e05a1dc3a4a5bffb9133d72aef6fa30f488e0ab808cb20cf03dcd82f61137e0bf09e9ce006de58a83e0f2543375609b6f4e875442171618efe3
║  f1b8b9d9cc22d63423f1ead899fd1bfa627e35b502a13cb052a9589b480711a154b3d3650d4f23d335721ecdcd9511ce5a9ad3788c5e3e86c176375e2a99824b
║  f3491427cbc5a52503207a6835be493e54163329de886731be0b2718c6a07c45dcd2aeece60d015675d139d73ccd2a24705fdd835b51a8ed35a93057ef904c59
║  089f756ed5c8b261a47907ba259a71cffc20325ed30233ca74f0669901023772445ee42e6322f459d5cfb58da22d9f742d54c7efbb04dff6db8bc2562443d28f
║  976d7409ce4370d6e91ff9cb9a6097f77fb6359f1eb6db8ef192d328f1fbee2844113c44c9b5d4f429d273395814f36355504b0f7077e14278c639b38e40d0c6
║  0f56377710323cf2565d566c344050000997ebe93a298967300e4f1b2fb2c632d69fc32327c44a78a2b60e2dcf75f11360491510370e46682ce708c949baa771
║  072fb2a38c9d2e9aab3beb5e59e5b7d9c295c0d144dfcf4a0cd3068ebca7f8180290ef024ab06320bfc44bdfaf2fd0907be88fc91928439e80974b0d122e4107
║  784ef4d8d56ddd5664b3b3b42170c7523c6d4306d6a6c48543cfa3feb380ddb9fa5c9d3c1d6512fe039b27504138119a067f27bf8ef40dc41e04e9121430cfe7
║  75e354520e1928a55b7b122b23fc4b894737ca78f71788ab447cdb79e08f51740e26c679eacb83187c3d209481fc1f31e21bc736adaf294b103c811652026912
║  55047a71339f9e3952b8645dc4aa59bc0e3f5d9eb5d42d8ba2b402da408307e9e2f6a4edbdd2d6b614c0969d679bf0bcc206ecdc1b29104d09566603d4f95934
║  8195d785f84684e417e87d4cca54db744c164ede82bec9d9edb376277e775949afe914e429456916aed3b00839a1e00a3dac797de101eb33d0a602b66962afc4
║  a9732e54dbfe66b55003a8113401a0b2452c133b4da0acc12c45a1ea7c830683dd20358e91921908ee6d636750f6d03d54564d1666a43ac9f9a110ecb6b3d8b4
║  1bb92880ccae3a2eb2d1b240d759df00db75faa72c09f89fe79efd6579f225ecd4338764b21cef2d48f58f30d1aed11b69bb2331e59e2f6f63125a87ad28c669
║  e12b9a49b2c8e40ec9ae7483c17dbc57f42f050d435e37a033f351f1c8cc39802ee927e7941349713f6810c039e594279482c3886c5b10484eeb71b306e48f27
║  77404f18b38bdb8cb366e1326ff45e8ec8bd260e63863e3871430220aa200698a9452a5de9fdf5ef474ab000440a6cf2d637113b6691883a69a639adb4af4298
║  398673300707d1ebc9744a6ccceb06fd4722aeab43e3bcf8b35b69a0c5690a60da0094cbf7dfde1fd598466d588ed0e86d3b7be9ddc3855a1298e6d64a562b6f
║  fc2d9f1812d731515d0c172594e8e3c9fefc13012ca0a547ba8db635de2e453425e8411a19692903db6f817755a0e1cef6a5c400a86df1551563d649c7269edd
║  ee5d94537814b09d0c458a7eb81fa90453d0fbdc1a55be48c48616f3d3ab3655d9ad55cef4de347afb671552c0d47bde6c82d583396487a6149df4ae51109250
║  7e62c0fabaadf69fab0ee1993091bf7e2b42ad5b93a23a2aef21d90c1f59f5474451efdefa1a965cb59e03337b7de565a95183bb16c3fd0f9772cb8474d29e91
║  ca328f0e9a79b6531c207597a10865dfb6b3da8f65a9c899a3626a92811c52baff0f9fd62033c0828063015aae6a8b224d4563aade83bb992106ee06d3b9f9e1
║  4085074a47b2b06be53b3a703b587478759882fff453801ab72b2c71bb0f01c41d1c2523c4c340c5d0be7d28654a709defe4d66bdc990c8529a98aa67172a635
║  4f4065ba4ec683d50babd6b78744ce92a590df8ff9b31de8cb8d5a0041d3bb1d4f7385fec4b4a974ad537d228ea955cf9494f19f89a094aedab0247273bfc6b6
║  05c04f79578da390416d90d3acad420f1392070db39fac2884bab17751b42a39a75350ed693fa519a525d6c0575aa7f6c1ed2464ac8c3890be4e41bb84e078bc
║  23a3ac40892de7b0cba9a0327ac219fb76c30530670083d0b8915922127d2c796a52f6a4a100bd3928ba32cee577ba1630242b06bd48147e6a14752e21fe60b9
║  a7379216b6e314a57e2a8cf9bc3bbe85613d6f199514f110b0b6ea71e53d879f060688a01f3b0361fb8fa58979c0c4523e0952eabc9db9b4f184e5dc73d1ca41
║  152dc5d590ff0228024f7022c8023328be58e63dfba08f972885b14b7e0a9ad8b840f6a29097721c131bbb88f84247943d41d692b39ad48c553fae38c77618bd
║  fc2a9b6d30ca665561dbbd88a4c6213b6d350b42008d5ebaf607d9ef57214d2fae29c478a6d600db62b7616ef3fc824f38fb942df5c6aa9e87d853786eb85169
║  16fd9028d7e8b43cfc67895ce6801f2ee0694d1d3df0235d093881e41f8bcf214ef3ea738d3feab83145dee9706a1b2c5c4fa7c9b93eb09c5d801c68af953296
║  03cb5a640a8bc2b27ed1bf6836878f0625ea89908673e298e66d1b0e24e3551b34593055996ab636f570d923167c33f5ecfc00e35981caf634975e6ff7c60494
║  7bb4c48225a5aa930cbad00962930d5137ebb147f6f26b2f4de005a9af703a329dca9069c0f0021b25e4b957aca31a029e61f242a3fb6cfbdd5da52e51e18b75
║  359d1bd831cf3e3d5c5a392839589b6df8ff0ebb4a58e53de27cf721d13724fda899edd1834ef4753db38e1841b4486afce5938030345a474d9a51980b3d3b15
║  2130396f623c9a15b4d6f7ccb4f941fa36000fee1c93227cee9088bf05b4c714ba8ce01d8a24fa975fc9e9f6912c17cadc331055de4594c7012d4e959267e7ad
║  7748400543463d3a4ed0a031930b99ad99f154bec21b0ed7fe96b1d0797b80b12f868f01f6bb4d7450150acbdd35997063f7fd57b2fb4f267d8cec59e64e838b
║  127280f200310605017849f6d820fcafc6a970ca7d1bb0ad28c593f189d7f73dd9adda79f154c60a6fba0c7f8389bbf9d1cdbb1c1094f2a1e1ce9e8bfa19289a
║  7371236320c3a0e1ac475951481d941ef101db77ec344a537a8f065d788a3838f584054f4f5020cdc7c6b31bee1f44154b9ad34d997e62152f0a80aa9bff59bd
║  121e2b304084119fa5cbec2a56979cbac6d6d7f91e283a4c4f5152a1e5f0f60d0f6479cacbe2e5384c4e779fade60c2d555b667903091e2b494a4c7db7fb0000
║  0000000000000000000000060b141f272e343e
╚═══ 1 ═══╝
*)
