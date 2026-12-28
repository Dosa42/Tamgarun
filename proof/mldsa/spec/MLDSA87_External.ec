(* The external interface of ML-DSA-87: FIPS 204, Algorithms 2 to 5, on byte
   strings and with rnd as the argument rn.  ML-DSA.Sign_internal and
   ML-DSA.Verify_internal are the procedures of libjade (MLDSA.ec).  None
   stands for the error value that the algorithms return.                    *)
require import AllCore List.
from Jasmin require import JWord.
from Spec require import Spec87.
require import SHA512_Spec.

(* M' = IntegerToBytes(d, 1) || IntegerToBytes(|ctx|, 1) || ctx || b, with
   b = M for d = 0 and b = OID || PH_M for d = 1                              *)
op dsa_msg (d : int) (ctx b : W8.t list) : W8.t list =
  W8.of_int d :: W8.of_int (size ctx) :: (ctx ++ b).

(* OID <- IntegerToBytes(0x0609608648016503040203, 11), the DER encoding of
   2.16.840.1.101.3.4.2.3, and OID || SHA512(M)                              *)
op oid_sha512 : W8.t list = be_bytes 11 0x0609608648016503040203.
op ph_sha512 (M : W8.t list) : W8.t list = oid_sha512 ++ SHA512 M.

module Internal87 = MLDSA87.MLDSA(MLDSA87.MLDSA_XOFA, MLDSA87.MLDSA_XOFS, MLDSA87.MLDSA_XOF_SIB, MLDSA87.SIB_RO).

module External87 = {
  (* Algorithm 2, ML-DSA.Sign *)
  proc sign (sk : MLDSA87.BytesSK.t, M ctx : W8.t list, rn : MLDSA87.Bytes32.t) : MLDSA87.BytesSig.t option = {
    var s, l;
    s <- None;
    if (size ctx <= 255) {
      (s, l) <@ Internal87.sign_derand(sk, dsa_msg 0 ctx M, rn);
    }
    return s;
  }

  (* Algorithm 3, ML-DSA.Verify *)
  proc verify (pk : MLDSA87.BytesPK.t, M : W8.t list, sigma : MLDSA87.BytesSig.t, ctx : W8.t list) : bool option = {
    var b, r;
    r <- None;
    if (size ctx <= 255) {
      b <@ Internal87.verify(pk, sigma, dsa_msg 0 ctx M);
      r <- Some b;
    }
    return r;
  }

  (* Algorithm 4, HashML-DSA.Sign, for h = OID || PH_M *)
  proc hash_sign (sk : MLDSA87.BytesSK.t, h ctx : W8.t list, rn : MLDSA87.Bytes32.t) : MLDSA87.BytesSig.t option = {
    var s, l;
    s <- None;
    if (size ctx <= 255) {
      (s, l) <@ Internal87.sign_derand(sk, dsa_msg 1 ctx h, rn);
    }
    return s;
  }

  (* Algorithm 5, HashML-DSA.Verify, for h = OID || PH_M *)
  proc hash_verify (pk : MLDSA87.BytesPK.t, h : W8.t list, sigma : MLDSA87.BytesSig.t, ctx : W8.t list) : bool = {
    var b;
    b <- false;
    if (size ctx <= 255) {
      b <@ Internal87.verify(pk, sigma, dsa_msg 1 ctx h);
    }
    return b;
  }
}.
