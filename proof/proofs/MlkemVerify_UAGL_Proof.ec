(*
UAGL ─ MlkemVerify_UAGL_Proof.ec

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*)

(* verify_ph   mlkem_verify a b n = 0 if the n bytes are equal, 1 otherwise
   cmov_ph     mlkem_cmov dst src n c: c = 0 copies n bytes, c = 1 leaves dst    *)
require import AllCore IntDiv List StdOrder.
(*---*) import IntOrder.
from Jasmin require import JWord JMemory JUtils.
from JazzEC require import Array32.
require import UAGL_Sem MlkemKem_UAGL MlkemReduce_UAGL_Proof MlkemPolyvec_UAGL_Proof MlkemEncode_UAGL_Proof.
require import Sponge_UAGL_Proof.

lemma sign_bit (h : W64.t) :
  to_uint h < 256 => u_shr (u_sub W64.zero h) (W64.of_int 63) = if h = W64.zero then W64.zero else W64.one.
proof.
move=> hh; case: (h = W64.zero) => [-> | hn].
+ have ->: u_sub W64.zero W64.zero = W64.of_int 0 by rewrite /u_sub; ring.
  by rewrite shr_of.
have h0 := W64.to_uint_cmp h; have h1: 0 < to_uint h.
+ by case: (to_uint h = 0) => h2; [move: hn; rewrite W64.to_uint_eq h2 | smt()].
have ->: u_sub W64.zero h = W64.of_int (18446744073709551616 - to_uint h).
+ have hs: W64.of_int (18446744073709551616 - to_uint h) + h = W64.zero.
  + rewrite -{2}(W64.to_uintK h) W64.of_intD'.
    have ->: 18446744073709551616 - to_uint h + to_uint h = 18446744073709551616 by ring.
    by rewrite W64.to_uint_eq W64.of_uintK.
  by rewrite /u_sub -hs; ring.
rewrite shr_of 1,2:/# /=; congr; smt().
qed.

(* ------------------------------------------------------------------------- *)

hoare verify_h (a b n : int) (m : global_mem_t) :
  UMlkemKem.f_mlkem_verify :
    to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe
    ==> res = (if mbytes m a n = mbytes m b n then W64.zero else W64.one) /\ Glob.mem = m /\ UGhost.safe.
proof.
proc.
seq 6 : (UGhost.safe /\ Glob.mem = m /\ 0 <= n /\ to_uint v_h < 256 /\
         (v_h = W64.zero <=> forall j, 0 <= j < n => bat m a j = bat m b j)).
+ while (to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
         a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe /\
         to_uint v_i <= n /\ to_uint v_h < 256 /\
         (v_h = W64.zero <=> forall j, 0 <= j < to_uint v_i => bat m a j = bat m b j)).
  + auto => &hr [#] <- <- -> hn0 hn1 ha hb -> hs hi hh heq hc.
    have h0 := W64.to_uint_cmp v_i{hr}; have hlt: to_uint v_i{hr} < n by move: hc; rewrite ltc /#.
    have en: to_uint (W64.of_int n) = n by rewrite to_uint_small //= /#.
    have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by
      rewrite /u_add W64.to_uintD_small //= /#.
    rewrite (addr8 v_a{hr}) 1:/# (addr8 v_b{hr}) 1:/# /= en ei hs /=.
    have [h1 h2] := diff_step v_h{hr} (loadW8 m (to_uint v_a{hr} + to_uint v_i{hr})) (loadW8 m (to_uint
      v_b{hr} + to_uint v_i{hr})) hh.
    do 5! (split; first by smt()).
    rewrite h1 h2 heq /=; split => [[he e] j hj | he].
    + by case: (j = to_uint v_i{hr}) => [-> | hne]; [rewrite /bat e | apply he => /#].
    by split => [j hj |]; [apply he => /# | have := he (to_uint v_i{hr}) _; [smt() | rewrite /bat]].
  auto => &hr [#] <- <- -> hn0 hn1 ha hb -> hs; rewrite hs /=; split; first by smt().
  move=> safe h i hc [#] _ _ _ _ -> hi hh heq; have e: to_uint i = n by move: hc; rewrite ltc /#.
  by rewrite hh heq e.
auto => &hr [#] hs -> hn hh heq; rewrite (sign_bit _ hh) hs heq /=.
congr; rewrite eq_iff; split => [h | h j hj]; first by apply eq_in_mkseq.
have := congr1 (fun l => nth W8.zero l j) _ _ h; by rewrite /= !nth_mkseq.
qed.

lemma verify_ll : islossless UMlkemKem.f_mlkem_verify.
proof.
proc; wp; while true (to_sint v_n - to_sint v_i); last by auto; rewrite /u_lt /#.
by move=> z; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

phoare verify_ph (a b n : int) (m : global_mem_t) :
  [ UMlkemKem.f_mlkem_verify :
    to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe
    ==> res = (if mbytes m a n = mbytes m b n then W64.zero else W64.one) /\ Glob.mem = m /\
    UGhost.safe ] = 1%r.
proof. by conseq verify_ll (verify_h a b n m). qed.

(* ------------------------------------------------------------------------- *)
(* mask = 0 - cnd                                                             *)

lemma sel0 (x y : W64.t) :
  u_or (u_and x (u_sub W64.zero W64.zero)) (u_and y (u_not (u_sub W64.zero W64.zero))) = y.
proof.
have ->: u_sub W64.zero W64.zero = W64.zero by rewrite /u_sub; ring.
by apply W64.wordP => i hi; rewrite /u_or /u_and /u_not W64.orwE !W64.andwE W64.invwE W64.zerowE /= hi.
qed.

lemma sel1 (x y : W64.t) :
  u_or (u_and x (u_sub W64.zero W64.one)) (u_and y (u_not (u_sub W64.zero W64.one))) = x.
proof.
have ->: u_sub W64.zero W64.one = W64.onew.
+ have h: W64.onew + W64.one = W64.zero by rewrite W64.to_uint_eq W64.to_uintD /W64.onew !W64.of_uintK.
  by rewrite /u_sub -h; ring.
by apply W64.wordP => i hi; rewrite /u_or /u_and /u_not W64.orwE !W64.andwE W64.invwE W64.onewE /= hi.
qed.

hoare cmov_h (d s n : int) (c : bool) (m : global_mem_t) :
  UMlkemKem.f_mlkem_cmov :
    to_uint v_dst = d /\ to_uint v_src = s /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    v_cnd = (if c then W64.one else W64.zero) /\ d + n <= W64.modulus /\ s + n <= W64.modulus /\
    disjN d n s n /\ Glob.mem = m /\ UGhost.safe
    ==> mbytes Glob.mem d n = (if c then mbytes m d n else mbytes m s n) /\
        frameN m Glob.mem d n /\ UGhost.safe.
proof.
proc.
while (to_uint v_dst = d /\ to_uint v_src = s /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
       v_mask = u_sub W64.zero (if c then W64.one else W64.zero) /\ v_nmask = u_not v_mask /\
       d + n <= W64.modulus /\ s + n <= W64.modulus /\ disjN d n s n /\ UGhost.safe /\
       to_uint v_i <= n /\ frameN m Glob.mem d n /\
       (forall j, 0 <= j < to_uint v_i => bat Glob.mem d j = if c then bat m d j else bat m s j) /\
       (forall j, to_uint v_i <= j < n => bat Glob.mem d j = bat m d j)).
+ auto => &hr [#] <- <- -> hn0 hn1 -> -> hd hs hds hsf hi hf h1 h2 hc.
  have h0 := W64.to_uint_cmp v_i{hr}; have hlt: to_uint v_i{hr} < n by move: hc; rewrite ltc /#.
  have en: to_uint (W64.of_int n) = n by rewrite to_uint_small //= /#.
  have ei: to_uint (u_add v_i{hr} W64.one) = to_uint v_i{hr} + 1 by rewrite /u_add W64.to_uintD_small //= /#.
  rewrite (addr8 v_dst{hr}) 1:/# (addr8 v_src{hr}) 1:/# /= en ei hsf hds /=.
  have es: loadW8 Glob.mem{hr} (to_uint v_src{hr} + to_uint v_i{hr}) =
    bat m (to_uint v_src{hr}) (to_uint v_i{hr}).
  + by rewrite /bat /loadW8 hf //; move: hds; rewrite /disjN /#.
  have ed: loadW8 Glob.mem{hr} (to_uint v_dst{hr} + to_uint v_i{hr}) =
    bat m (to_uint v_dst{hr}) (to_uint v_i{hr}).
  + by rewrite -h2 1:/#.
  pose W := u_trunc8 _;
    have eW: W = if c then bat m (to_uint v_dst{hr}) (to_uint v_i{hr}) else bat m (to_uint v_src{hr})
    (to_uint v_i{hr}).
  + by rewrite /W es ed; case: c => _; rewrite ?sel0 ?sel1 trunc_zext8.
  do 5! (split; first by smt()).
  split; first by apply frameN_store8 => //; smt().
  split => j hj; rewrite bat_store.
  + by case: (j = to_uint v_i{hr}) => [-> | hne]; [rewrite eW | apply h1 => /#].
  by rewrite ifF 1:/# h2 /#.
auto => &hr [#] <- <- -> hn0 hn1 -> hd hs hds -> hsf /=; rewrite hsf hds /=; split; first by smt().
move=> mem safe i hc [#] _ _ _ _ -> hi hf h1 h2; have e: to_uint i = n by move: hc; rewrite ltc /#.
rewrite hf /=; move: h1; rewrite e => h1.
have ->: mbytes mem (to_uint v_dst{hr}) n
         = mkseq (fun j => if c then bat m (to_uint v_dst{hr}) j else bat m (to_uint v_src{hr}) j) n.
+ by apply eq_in_mkseq => j hj /=; apply h1.
by case: c => _; apply eq_in_mkseq.
qed.

lemma cmov_ll : islossless UMlkemKem.f_mlkem_cmov.
proof.
proc; while true (to_sint v_n - to_sint v_i); last by auto; rewrite /u_lt /#.
by move=> z; auto => /> &hr h; rewrite (sadd1 _ _ h) /#.
qed.

phoare cmov_ph (d s n : int) (c : bool) (m : global_mem_t) :
  [ UMlkemKem.f_mlkem_cmov :
    to_uint v_dst = d /\ to_uint v_src = s /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    v_cnd = (if c then W64.one else W64.zero) /\ d + n <= W64.modulus /\ s + n <= W64.modulus /\
    disjN d n s n /\ Glob.mem = m /\ UGhost.safe
    ==> mbytes Glob.mem d n = (if c then mbytes m d n else mbytes m s n) /\
        frameN m Glob.mem d n /\ UGhost.safe ] = 1%r.
proof. by conseq cmov_ll (cmov_h d s n c m). qed.

(*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ MlkemVerify_UAGL_Proof.ec ◇
║  kapsam ─ 8598 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c4eac2e3a57528de7bb71af36dcf29dad8d7b949cac3a563aa94525569f4a2a79689069b7cc68637977ba7c5ddc0c3942d409f28f3720419a06e725b6a2afe0d
║
║  7919e0174d832ae8af82193742a88e532cc85cca70cafbc69c59797d4ed003fd6b154d34605b0c8a18c555f7036c0381a2247814edd3bdcd26cd4d988c3d1010
║  af9e12e4f04b003c5fc9984f5ba2ec9a2263c07f8b73ff61ad658786f37f843185e7df4cb4cca70b5184cf173dbdd0edb6f1864cbe439a5e0f10cdc6775279fd
║  0b6fe44e012ce8bf89d1985faa34d581077cd2f1e28032bc1f6ea55ae015ea0873563fde777dddaf4d101418047579dc8274dfe64bc4a3faddf288878c5e0b32
║  56bebc2ee51ed292667ca2e6a1dc404cd204cc4791c485efd9def5b6511334dab772d38924d04af1675dfb52209468e65cb9f5477f68235796abfd3c44b597c7
║  f81283c1a69d3c6b51f420e9c2b77851910470eb86a3a785508eb86ec79f6fdca9b88791e239698b6d6e1784a6af8706a8cd8abebd619f4501c5e4d73a87870a
║  3c8ad22e55d1d7e50e54f67da7f06a82c748e8d99f3ef4053c36ea2c2e732b50d5bcb2050c6c283103082a6736182c5898ca26fefa55b7967bde3ce33abce9c8
║  23ce48e910026e1887957f27cb566a21ebeb7e19d723d74974d709e189a46f0bfc538e61786a4696728bfa03f674c8750433eaad3d111603cdf570debc7371c8
║  49211dd533ca6bc495209f8f068fd3936984a09c1c90999395b311661dff46f4d9892791d91a7ad8d444693f79f231814915d9f7bf6316d5e37fac847332934c
║  c172318af92ccc01566890ff7eb814c380b39ee51b0000927596df9e6d1f16008fcf8c403e1264d1bce46da4ef35fcd74fd9eed9351a082aa1191ab2768f153d
║  a7263aeb0a7773b7fbad9d488f5ad683856bbdf7ec227bd311dd1deea661f016c1c0cc6316a435271a65da0db6638dafc9fec8a4a0376cc372da45fa7eeff000
║  21225cfb0e93d44d34f18504e33e0e7dce120178a3e133257db8c4861deefe0e3f7dffec5854e667f013475d4aafe1908c5754a77ae3813ede2a46ec79ff9795
║  208865be3ba6c3efd4d415ee5f668a593ef9a48373493e3009cd907224a3d8c30a0090a5510e92af5ec25bcc0bf95816be9bf60214667f95e25466db19e9595d
║  28cab40f1619ce6fbd61266818f3b1c7915b328311da71cb3d79661a366121bdfe6eed1074b1ca7173b0ec4e5eeb5da2ce163160f93ca0e61b5ab3834d23186d
║  42af9569fc3e308626b663bf7b0baaceeb2ecacde530307177230d0fc8fbc2f21ad4a77dbe273487fe26cef26fedb06640d4de6be6ac8d2f6e21966098b50fce
║  197ddd4d2478c2c83434b560db837189b4916877a99f56c147ec5c5e3f8a3b327a31df594b7479e683b496c47287f4a42788979b9c13c9e5c497be5dd1fa4b6b
║  78769d180e8008aaa9851014488731367023d8ec40dcf4c7c008e1c69e4e848bf8dc8db5977ebca43466e791e5e4d4fe302a1577c0869dc67e2f428e3174c00b
║  3a8fc4d03cc3e26aba143e03c02a85d41c5d23a75536f8f8deeb99c93a5283fd2caf09bbc79e7658ddb9d9644c12c9127ce0e85aa1c7b7dae4a67d18b53c98e4
║  5797936a4b75854db680c96b686c8c746342b7300776419dab0ac6fcc35566027ec7c53cd619f7643efbcabf31cec3f10976563b8c3f540a6144eefcce72b847
║  6ab56b38b6cd5d4999694b93342e04f66430d7c7db14ea76935249a95e179ddbcbe7877a045096404c58bc04ef7c911d1c3b6cc5073ac011897ca084c45ad3e8
║  9b23727403d9030ed7d752a2e7d1620e2c174d91e90f594d82d93c25229d3400f9761215ca3d30d24ffdb1e5000e482782dab04b5d9c51dacff706a7870d825f
║  fd47ededc561cb27d4257cf542a3affa9a0c9494223d1836f5537ca4701f6ac0d23f68865055a52374cf87eb3dc688ead7859a32002c15cd57e99d6ccbde4432
║  627ba7cb94f336ddc195fd5a1c1778a063acbcb211c41d39556a57dcbeeb9f1c921f9430be91a09508fb87bb38d714399db9ae6bdf8cb1c15ec1b6b82ef1d4fa
║  500842dd46cf9e86c2ee2e8e20b02fb52763eca5b9073c07e9cc2ce546751113f44e7e5aa52a3ff0c9369d5b9e46245234ec883c42ac6effa5e21ee0b4b97f2e
║  a4cf93b92e5da5116d02815d0e61842226bc417a93f35eb2a7e36fdabb4a9a7b510adc6c2f7131fcecc4e38c7c9feb3554fe9b9ae5d654824d80244226560c88
║  86d97859306b3b1750b35e16ed5be9e0ea3adfc53ce1bafab87f581c7dc748522bdab76ddd97be3f789b16d8ce42ae2553fb3edd52e481d257f54ed48614e394
║  c78ed7a2b1e32b9412c9202719f740fde34aa21a5114e33a41e7805e39d9323c88a61ecb501202eb60186da483e4e4c5640d9e13f8b3773efb0c2961a9e7f419
║  f4cfa525b5a274b10b7431654b5a285b20055f2c8b291051d2ee484223cddce9962386d4a6a04b7e89a68805741d89c8544f39ea839738edc936cfd172418354
║  5b3f0d891ad0b77f331a7c1c2330d6244fd9d9e77bfcc6e6abd81d5b52a14ff48b45dc90dff8b5f5ac637834ccc742f0db5c9752823326373f46fc8887435bb2
║  8301dd3c47ffd31ff6cd726b5e330bd1f506e32ecc0d5c653f318b6679136bfede32832c7e3f84953888f43d3d201c65b172b09e741ef73eb44c0adddb61498b
║  c8ba6fa1b2633e4a7f9b17bc004a0208950b99497e7889afdd4ac3b8bf96c3b67737a99cf4efb1904a1206fe386a4045e8ddccef23febc02416c58905d4fae34
║  aeeb18429e65dec01bd7eb660f68f140d751006ad3cbb23cf478cafc67ef16a65cf3458db0bfbaad69d233f5de3d421b71a7172cad4d5e92603cdd2f4148cf17
║  fe335964947398ab4c8e049c298b8c18a51526f9c8088511785ad41556d6111ae68da10673e21e5338227d2cb76a1c9b76f92ba74f1e4a3b10e5adc5a375e2a4
║  c89142b821ddcaf3020c5574667fb44acccf5b7b453017140f4565cafdf03555c19a90d2bf5b80038f886d9e6494f49dfb4d894520b536eac84d233ec1b3c151
║  2ccc3eaadef54f3060aba689984916b120eea4900096b6ab00f8b2ff3129b96de90e1ecaed62e2925ed09bce74f47d1347ce69c1e17442ceef171fea140b38e6
║  3761f876251898013acfd23f9b9d9b9cdc16ac2d5d70ccb7004bd51888a78e5552eac85e0be07819ae123574d67ada171ec6f89e2846d5476942022c5175b415
║  30cdfec202894140993d630a52a38fb38b6cc783ce6f64206832545ea6ac3f5cc7a39f5f37dc56225e2f9ea32758cb4987d6e36b2f9fbd9f10990c4e74355a92
║  2ec9dc6c746f9cb3c5bed76ea1702e5c3f86bcd7d87b6d80f5b5f90007de06ae91946433e7bee0adc742de6e7c1b34ea0cbe01b4ceabedb70fab158a09151f10
║  62c6c426e1dd146979ad7c225952bcbf79ddf6b6431fb0b9cad43930d40d97cff35971ba002e8ae6b7afe59683cfd41a635c92c752869c8d2361fd7d4c33225f
║  076cc8033e52363aaa8382008ebe605a48d6d9be381288a12be7a2174db514df710a5bdcfcf90de253d755127b7bfe937d0a7b446399a6229cc85f5c655b7c37
║  69dc51bbedaa71e73f86a7468a6c2d0e15a6709dda33fab391ebae855db363d2aa7e2cca995e106066cbe7e4fe0403f4bc5798191159bcc7a1e6ce6d87830788
║  7c8f2359ab792646619b7c5c550210052c5df28b94ea45c61db2dbf7701324996138f365b405c6b64ad7d5caeed99b362677dfbeca31af27cfdfe2ebfe36e4d7
║  b3d6f62c1d3826261b9a473725e354ba36fb67f27c2c44b2f1f70317a1f41fd23a28a2b76da98e0d28f86201a4f58f37cdf9089d4fe736c5ce5484a3658280b9
║  2c4adbaa2924f425786c0e487194f48f5a29f3440ee0f25a83d914d465aba5b8725cfabf5d9dc7cf380824182c12cad243f6315499400c5a48805640c4b2af6c
║  067f41ad067cf29f3b7baf39be0c26cc8c780409a8af4b631866b2be2d65d2db9b29acd41a1c8d320c05e955f642cd8399bb58b624a97888fe1031fd8f9ad1c3
║  e937c385b6180a0c4cd8911f349677ed1dff3dff1e211be217b68aee5683bdbdf64bb263630c33f0057a0916f90720ed9d0621374bf9ab0590aaa54ffda5f41d
║  2b393781087bb00a9e02c421183b0ae5a5125eced865d5a6dd788847c2d18232d90b80432c510461ed35de3899c2083d60b32c3270f2c9ca309e56aaf323678a
║  c46341ff31299a71861a7865365325f5625adcc5b180a4e91ca38cfa1c2d23f3b5409ed1d2775c82d5cff9b9eae81bc7e5e7d97320fc259da4f5a2577e6f934a
║  ef0aaed309150988052af9fdc95527a55b91e305eba04f3f8c8a168db1eb40227d2dc2b26398cf1594281791271da662f70887940eb3e1f21ce7e9ff85eb27c0
║  b6123e801b37f88eddc431cc9df1b7d8a2f71beb360420e5a7ec6dc87218ae7b45a316c4904c378e719ef5ff93d7088dd51ba1293b60cf802d33d0399a8a5d0c
║  838c6d702aba96cc55d2a4fbbab01ae06a3084c2ed5449435b946cd25513dbdd3297c8834dee1635e31d8a12c460fada9a6dfac9bcec1c4587612a8eb66401e2
║  910b9bce7c2548b33256be6a39587dc202c1a765bafa862bda3468ba08ff06c243328418897a2736c6beb2d7d7570f10df04b377b00554af54874dd13038c259
║  f5009660d4e9c9cca4d1d0a005b251cfdd3cc373e532d99009733057c798b4698f1af5043ec601bf974ee42a25c105c29a389c54330ffbf97d0d914906c18dd5
║  367f8c9901bc20ed42091ddf3709ba48f670b1189d1ef8d3bbc5ed1092261fcb5797720b9aa2b6290b187276a3e0c09980f9fa773874f4eb77731ab44faedf4c
║  29f37ae1e6fa6636b3ccbced24653bf2a142df23a70fa9688ef7a4ef3fcf8fe171095e367f093d52f2dfa199bcb799ed2ebc42864e89097024044a6d8c8bf60b
║  343e81a09ad89651553160b24a64dfbdb078ed343dfbfd65b7dfa820d0b2cc24de2a2a3e00af7c274d7d3a2bffcf881db1d883e6ee1438ad2b8b0bf157df7a48
║  fad700209f8c6a89e4e2f16d14159020b2376399dccc743802ebf8dfe35b49abbce363123d051930760f73390d74ba2c1ae082ff0aeb58aad8eeffa4c026d11f
║  21646a16150220a5fb577353142e312c699a93f0604558913b0e07ef715fb0b05cb2d3c68285240f1e49b94647d7e65dd13a2c72a0c5fed9d5aa9cc0ada41baf
║  442a01677b9060bf0d386e915e519e7f392836c5b8d27d89496e02aacb64a9914310ce71958e77b7f2756fa0437183d82032f9314018adb2c20e5455128da27a
║  60f33e1e54662fcd491c37f83a3ab17e283f9a396e4a64ceebe0cb7fa6ee170e35a04a23b21a1a8e91198a51e077726fa9956dbdcbcd6a0f54a3b9ad0f425452
║  a0b232be930fbb1d2ed488edd639269c86f940011f5be1b82dc9d901330d2f9b4029df3f20c250f1ec1e1e7b674b834768cf8d01078ffbb78eaa403c0898b843
║  2862daf3eca87806d8b6fee1f4a3c99de77c8fd07855dd843fa5f76a5c069ef4db3e24ef16c09147a779cdc7190f46aff0cd316a954647d1752176163b0f8192
║  22f51e3c6b474bad44a8b53bf4d9cc7577485fd27df35bb4ef9ac5d6ffdfce7ee5056a421ddc2c3f7371646b825e6d9f4b8021bb5ac7af0f2bdb2147d910a3a3
║  c5d160561a2fc0b1fbf7c6027d518d0d795feadbef01df45da8ac75ebdca7387bb1562d42501b0dab8d53db57bf57a61337337a96e566c1df58388892f0d7a42
║  31c47766bcb675751f1febfb1959086f08afac30aba9f70e74b39fa14d4948a26875be82be32a9d62ad1815f9739e21cb671ba5a91e7cf98640dc805b3b64ced
║  d3469cf9e8ef9250fd132b432d64b63c29dd79c20ad0a8e55e0f8b7b5c13c8b3a31ee5ab7c3160ecdec9ea5c3976bd51d07a89c315fd61e3488ce087a8e16e02
║  5f59e76d2580693227d4832f68dc72003d5b9e050aca90d4f87702dcc30266f1eca712c75bce8f64ae621faa171361a68eda6bf9e1641129b371120b17c1d08d
║  f427b0f4a5a7161a6c41c2a20cda7ad9cf9368bc72a55e1f87d715c7928ad9f2fb4ae343640e7a695a6379f777dd0501bb94399be941d2c21fe31ab2f39928cb
║  bcc90daead697600bcc18f1eab3db24cf54f5d14840a09b3212a26a47e80ebdb32b27c06d4dc92e285393a61a375fc1b67b15f1f03006e7d17e80ecb2ea58c80
║  613b4354a40c82a4b20e882666c90f8a3e753f401a36b82fec4a9a13d6db0ae06739082254b251da676d3841cf83cbeb5c68168f3383a55b1cfd7884d03e9572
║  91211f909eef84b6a8ea4861adc52162f3463eb35ac8c0f4aa4c0684144d17b5fb082ccc115250b04a747fe54d7a2f4660bcb9b1c21c57d0ac5a0be5d7c8c160
║  06017dbe5cc1245a28b50288769a6abacf813c84334fc7f22d61a06fbeecdbe847e27cf6d6e3c1231281adb89ffcd1ce8624b85296fe875411f4db9629508e54
║  0b0d1e232c31395db5bff4293041646a6b7f80ccd1181e2547587983ce00031d343b8a91abd2e4f54e7891a7bd1d27333e526b6d9ac0c1dc00222f3b3d45bec8
║  f5000000000000000000000b151d282d303841
╚═══ 1 ═══╝
*)
