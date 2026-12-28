(* SHA-512 on byte strings: FIPS 180-4, Secure Hash Standard (August 2015).
   The section numbers are those of the standard.  A word is an element of
   W64.t, `+` on words is addition modulo 2^64.  Words and the message length
   are stored with the most significant byte first (3.1). *)
require import AllCore IntDiv List.
from Jasmin require import JWord.

(* n bytes of x, and the word of a byte string, most significant byte first   *)
op be_bytes (n x : int) : W8.t list = mkseq (fun i => W8.of_int (x %/ 256 ^ (n - 1 - i))) n.
op be_word (l : W8.t list) : W64.t = W64.of_int (foldl (fun a b => 256 * a + W8.to_uint b) 0 l).

(* 2.2.2, 3.2: SHR^n(x) and ROTR^n(x)                                        *)
op SHR (n : int) (x : W64.t) : W64.t = x `>>>` n.
op ROTR (n : int) (x : W64.t) : W64.t = (x `>>>` n) `|` (x `<<<` (64 - n)).

(* 4.1.3, functions (4.8) to (4.13)                                          *)
op Ch (x y z : W64.t) : W64.t = (x `&` y) `^` (invw x `&` z).
op Maj (x y z : W64.t) : W64.t = (x `&` y) `^` (x `&` z) `^` (y `&` z).
op Sigma0 (x : W64.t) : W64.t = ROTR 28 x `^` ROTR 34 x `^` ROTR 39 x.
op Sigma1 (x : W64.t) : W64.t = ROTR 14 x `^` ROTR 18 x `^` ROTR 41 x.
op sigma0 (x : W64.t) : W64.t = ROTR 1 x `^` ROTR 8 x `^` SHR 7 x.
op sigma1 (x : W64.t) : W64.t = ROTR 19 x `^` ROTR 61 x `^` SHR 6 x.

(* 4.2.3: K_0 ... K_79                                                       *)
op K512 : int list =
  [ 0x428a2f98d728ae22 ; 0x7137449123ef65cd ; 0xb5c0fbcfec4d3b2f ; 0xe9b5dba58189dbbc
  ; 0x3956c25bf348b538 ; 0x59f111f1b605d019 ; 0x923f82a4af194f9b ; 0xab1c5ed5da6d8118
  ; 0xd807aa98a3030242 ; 0x12835b0145706fbe ; 0x243185be4ee4b28c ; 0x550c7dc3d5ffb4e2
  ; 0x72be5d74f27b896f ; 0x80deb1fe3b1696b1 ; 0x9bdc06a725c71235 ; 0xc19bf174cf692694
  ; 0xe49b69c19ef14ad2 ; 0xefbe4786384f25e3 ; 0x0fc19dc68b8cd5b5 ; 0x240ca1cc77ac9c65
  ; 0x2de92c6f592b0275 ; 0x4a7484aa6ea6e483 ; 0x5cb0a9dcbd41fbd4 ; 0x76f988da831153b5
  ; 0x983e5152ee66dfab ; 0xa831c66d2db43210 ; 0xb00327c898fb213f ; 0xbf597fc7beef0ee4
  ; 0xc6e00bf33da88fc2 ; 0xd5a79147930aa725 ; 0x06ca6351e003826f ; 0x142929670a0e6e70
  ; 0x27b70a8546d22ffc ; 0x2e1b21385c26c926 ; 0x4d2c6dfc5ac42aed ; 0x53380d139d95b3df
  ; 0x650a73548baf63de ; 0x766a0abb3c77b2a8 ; 0x81c2c92e47edaee6 ; 0x92722c851482353b
  ; 0xa2bfe8a14cf10364 ; 0xa81a664bbc423001 ; 0xc24b8b70d0f89791 ; 0xc76c51a30654be30
  ; 0xd192e819d6ef5218 ; 0xd69906245565a910 ; 0xf40e35855771202a ; 0x106aa07032bbd1b8
  ; 0x19a4c116b8d2d0c8 ; 0x1e376c085141ab53 ; 0x2748774cdf8eeb99 ; 0x34b0bcb5e19b48a8
  ; 0x391c0cb3c5c95a63 ; 0x4ed8aa4ae3418acb ; 0x5b9cca4f7763e373 ; 0x682e6ff3d6b2b8a3
  ; 0x748f82ee5defb2fc ; 0x78a5636f43172f60 ; 0x84c87814a1f0ab72 ; 0x8cc702081a6439ec
  ; 0x90befffa23631e28 ; 0xa4506cebde82bde9 ; 0xbef9a3f7b2c67915 ; 0xc67178f2e372532b
  ; 0xca273eceea26619c ; 0xd186b8c721c0c207 ; 0xeada7dd6cde0eb1e ; 0xf57d4f7fee6ed178
  ; 0x06f067aa72176fba ; 0x0a637dc5a2c898a6 ; 0x113f9804bef90dae ; 0x1b710b35131c471b
  ; 0x28db77f523047d84 ; 0x32caab7b40c72493 ; 0x3c9ebe0a15c9bebc ; 0x431d67c49c100d4c
  ; 0x4cc5d4becb3e42b6 ; 0x597f299cfc657e2a ; 0x5fcb6fab3ad6faec ; 0x6c44198c4a475817 ].

(* 5.3.5: the initial hash value H^(0)                                       *)
op H512 : int list =
  [ 0x6a09e667f3bcc908 ; 0xbb67ae8584caa73b ; 0x3c6ef372fe94f82b ; 0xa54ff53a5f1d36f1
  ; 0x510e527fade682d1 ; 0x9b05688c2b3e6c1f ; 0x1f83d9abfb41bd6b ; 0x5be0cd19137e2179 ].

(* 5.1.2: the bit 1, k zero bits and the length in 128 bits.  For l = 8 |M|
   the smallest k with l + 1 + k = 896 modulo 1024 is 7 + 8 (111 - |M| mod 128) *)
op pad (M : W8.t list) : W8.t list =
  M ++ W8.of_int 0x80 :: nseq ((111 - size M) %% 128) W8.zero ++ be_bytes 16 (8 * size M).

(* 5.2.2: word t of block i, 128 bytes, of the padded message                *)
op msgw (p : W8.t list) (i t : int) : W64.t = be_word (take 8 (drop (128 * i + 8 * t) p)).

(* 6.4.2, step 1: the message schedule W_0 ... W_(n-1)                        *)
op sched (M : int -> W64.t) (n : int) : W64.t list =
  iteri n (fun t w => rcons w
    (if t < 16 then M t
     else sigma1 (nth W64.zero w (t - 2)) + nth W64.zero w (t - 7)
          + sigma0 (nth W64.zero w (t - 15)) + nth W64.zero w (t - 16))) [].

(* eight words: a hash value, or the working variables a ... h                *)
type hv = W64.t * W64.t * W64.t * W64.t * W64.t * W64.t * W64.t * W64.t.
op hv_of (l : W64.t list) : hv =
  (nth W64.zero l 0, nth W64.zero l 1, nth W64.zero l 2, nth W64.zero l 3,
   nth W64.zero l 4, nth W64.zero l 5, nth W64.zero l 6, nth W64.zero l 7).

(* 6.4.2, step 3, for one t                                                  *)
op round (w : W64.t list) (t : int) (s : hv) : hv =
  let (a, b, c, d, e, f, g, h) = s in
  let T1 = h + Sigma1 e + Ch e f g + W64.of_int (nth 0 K512 t) + nth W64.zero w t in
  let T2 = Sigma0 a + Maj a b c in
  (T1 + T2, a, b, c, d + T1, e, f, g).

(* 6.4.2, step 4                                                             *)
op addhv (x y : hv) : hv =
  (x.`1 + y.`1, x.`2 + y.`2, x.`3 + y.`3, x.`4 + y.`4, x.`5 + y.`5, x.`6 + y.`6, x.`7 + y.`7, x.`8 + y.`8).

(* 6.4.2: H^(i) from H^(i-1) and the block M^(i)                              *)
op compress (H : hv) (M : int -> W64.t) : hv = addhv (iteri 80 (round (sched M 80)) H) H.

(* the hash value after n blocks of p                                        *)
op hblocks (p : W8.t list) (n : int) : hv =
  iteri n (fun i H => compress H (msgw p i)) (hv_of (map W64.of_int H512)).

op hv_bytes (H : hv) : W8.t list =
  flatten (map (fun x => be_bytes 8 (W64.to_uint x)) [H.`1; H.`2; H.`3; H.`4; H.`5; H.`6; H.`7; H.`8]).

(* 6.4: the message digest                                                   *)
op SHA512 (M : W8.t list) : W8.t list = let p = pad M in hv_bytes (hblocks p (size p %/ 128)).
