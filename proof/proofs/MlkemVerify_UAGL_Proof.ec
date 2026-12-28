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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  6b67b295f9ac8d47703902e8b56dd7d3d20fc01e2ab0afdefb3a7c7f3fb69a30e4de53dac9cb6df0bc8b596f93660f1a4a8e132086fc63bec0c008ebffd86e03
║
║  e6ef7e0883b52411411abe9b5f4a3f87a8896775831a75c9312f21bfc41d7415f681994cb5a9711971e6dd21aab0d1746ac4659997fd07d743cfa21df4453fe4
║  e535a1a408bd412d235736ea2876556634d49b4baad2416eb7e30b546f62730e05a4e75063a607d4753cb1780a8a14d5fc7d260714fd68315f27d4cad9e6ed6d
║  e6a1ee376026e4996a9ed44f8ae4e5cb5288469f257b624711aa5ee615de61cff0487949da112ceae84389e0c1d928bc491d3938b6f64167b7cdd77c9e6915d3
║  715824e102ad6f98b70056fd3ecd94e97f22a4f2532a3b521e161188099581b16d2b719bd36357a21954a64de591f3c3e2cb474a8a6d72c65cd244494cacccdf
║  94d9e245c8b480d5e3bc2ccc3a428a2e30920226c0df7967100f0d7a9e6d65683af31f9f670bf3817b080042fd81f3153112d05229ad41406be903cb96bfdd86
║  8b741dba686233e6f8d84e0ff32963a68fb0c9c7c615b57b6663b7e5f8b8c0a5ebfc549c6b80f3788d4ed27ac294a7296d360b4bf5bd550f1b7bbabb09005f05
║  ee8ae5f0a5e30b35ffd8f49c980aac10cc8dcf5f2da511d9a47a09f04fc9342c8a76bcce6692b94733ec53ef17c26646604fdb8cf14ea3aada3191e4039f305c
║  71ce5922b3bc2b34f6e0550ef7067cf4bc55ce94acd8b5c3084e9651f6c9c456424de8ed6bf12f4404d54d77fcf75adc1566e03ae62d83d14782cacd86281960
║  4400d7bd6f4f54d0ccd6a65c53ea9d58df969d195590482f04dec437bcdf48bacd58df766e23137ab82b49b73b398107165bf06605a2c47567106160ce745f5f
║  001198800571b7430fe444057203bd1f66f35e0029b1c872f308aa27c9c894d567e8246ce7595b0947aeba7ccdbeff89ac64c5974c61c11602bd16452c91d725
║  36b2fd464baae9d7715bf81a2b7120fd699863c1db8ba94ae7024e82a0bdcecf3856fdb36062146dbd8d4deb742cc50566c0b918036f24d9a7f7d6d46ad7a70f
║  81fdd96f8ab8473591dae5a0fd7e5bec824a9337a056d8de992cf85da9dc954049bfefec9b1337d4da1d66645e09162fd443dd9960be8ab31b675162f90c6215
║  de805d3dd53554f8445bf2938f1034f12629f56db5c0a438893a6b83af400f3a166afa4d8eb461700e7f35f4b37ed4b2b0ec376eaf4a263090cead5bb505b061
║  570cb96548c881f8f8a733d5eddb0e8a8922f038c76c6141093edbbb5d19ff389e3b87fdce10a5b0da12116399449d47035afd4a579d787186371a9ffd589019
║  b7a9056d2d607958beb16d278573b33a66923ed99df1d2f8ff2ba200b7743b6e84e2b5cc8dcdb33d6f50d6b68fde8025a65164cc83015b45bcc026dfc5941e27
║  ecad8d472b3bbe710f440fab34284f638772755324493fd283d924b0381fa0341dd0b4a6b6b45bdb6815229fd3f277119a9be0624146bf3912747edd22b5ee53
║  1d1ea5dc9ee05ff3fb343349e619c4bcb87975bd6ab994abea949dbbcb1d3dac3a20f55abaecbbfb39c78c4a424a2e3ff0936ed9488cde60231a5053fd30529d
║  45041599e4e13e575aec971e0a019945acbce3c1cce04ec7d5108b004e7d719fa886e13b94e5c59b6e4ff39970f4af675d9d8953fec4fc92b17acc1e106dcac1
║  704a1d0ec44c98fbbb2f362b6b310135617a2fc6ea223d6e7a4fe1d6d2bc234128b73e7a1c60d24a67cc7a330b24c989690d4fe7b65eb9de67ce1a8bbf31bfdb
║  72b23c67bd96b989f032615a5798ea666143ae6b31ef2dfb9453eab652069e26774831db3e22538f003729727412b1f660bc283f9ba8a6c6549f2542186423f2
║  6f349fc4ceeced36ce424bdc397276048e54ecd1bc6e0c696c8eb4298d771640a79c3ce7a510968d0e4cac8292753c17225c05e4966a66812d52097a216123ba
║  00532389f16f0cb1529c0b10ee8f7af186e51ae3971304aa7cd86e9facbf5a3caddb8b50aa99f0168ca5ed59f1e377a6e8855ad6f9b12778ce00d4489d198656
║  3a25d66ea5878967848099a483c3e98ae7c9932c8a81f490c96ed724b2eebb8d0de07a53937e07d72474a72f7529d4eefa82cd40e418e18b462f2ea96603e444
║  2a2db501a413a926a8cbd15c8d3263a3b68a8bea67021d9af8975304978f97be6df7bbcf0daf2512bc864aad5a0a43b0563be4765e830022dfdc2928ee60243c
║  54adbfeb3f31772f45bbadc220871a6dd5fe3bb852dd56dc03a579009f206ed0a99d8cb56125f4ac2471a0b24140464a35c2d98794edae552ef6ac1ba6e61c12
║  66b2980446b28a647c38871a5295ab7f58db9863f2bfc9da6385d3e83f48806ce76e2bc51a20d4e9a9cd9bc91f9ebf49428a815f1f39368fcde3cae26d446a42
║  b86cdf728d3d7c80ecea909888cafcbb0cc06f80e7054792366c901f2fa330ba907edf7ff24cddcb71abed8ef2ae15f78852956510ef433c20e1e19fa7bd8e99
║  b173016c8384e4b4b765b4074bb8ebb34daa4a795f72c469f00caa7bbf9e1880b4ce5604e351e1ba3d3baf3914867da40f2569eef74307e54aed4bc3404a120e
║  4ea741b382bb137765a3c080a8976e32f9ea48d71d008920cabaa299ffa0779e84608eadb9e57ebb5b674bac87493385713d6d9355cb3d2baa0e9f8f2391be0a
║  9e2a0d1197720f013213cf715431f091cdc7abedc5fa9521184b3222fe65e9ba5b9e6ff4312078bd539047480dfb83fb42fbbb0961beee2f3e74c0d092f78539
║  b17d78389b215f26012911061b936a586df91b1e65f78ddf71daca7a56b873c970a360af6f0710cdb47640fe17efb3a857aae7de27bdb074e49c3f697d2b2d5f
║  2d2cbf70a82e40ac253f50623dd96bda4fda5aff96484619ab8c3cbf2e95dd2929826af1f8cb907152df07580885e2ec69f9599e21ebe45886eee8959fc24791
║  4d90f37b7139360da7f4b1e95d3e9203024324a375bc459c1e5678f87180122e547e0455330fe16eb9d71030d0631c0439555f1a3c378ad3a30ca30f5eac7a02
║  78037f912a6eb475c7fb61d1f91449a2abdb36205c02ac5d246041e9c9e8121db03e33eb870b44d7baf93bbfefd722b39af26fad74613e3f30d9583e4c841ead
║  ec3a71acddd2cdb36a13a2d155af6cbfc09fbc42248ada3e95619f2b48851c2333f73ea4cea3dd821246b80c45bc94b36c9680e5e5e3cea3b91f6ad2bb267382
║  d86c8f398c0c1cc6015fcd33fe837d4bff7daaf23310fe39f6668c90763657853ca0b07720852bd2e474c7def4d9e1585c454a9d778be4107db9a6e102842fa8
║  85fb692b72310d64f9087c240b67b45db51cd56b68b39570027dfb70690563545cce1460dc295e8f773e8e180df53a8414344ba9e9f1609732a3c5eb2650bfda
║  bf32c0d83a7018eb4a7a7327ebc5d013329073ea69f2f5cce9e93e0812069831869100c5c534dbe43c062e9c6d55acb5fe31da5608f5fe37b8fcee191db32a16
║  3a9b82b9d417a73986623f6ad92cc1f114b52ff9ed37f87df3b323de0d664a56d08947fe87585e1ad61fd6e4c608b7df60ae3760df9e86542b01eecdfbefbb3a
║  c84ef72c9b58d42abc15d2b0a6d3ab11cc3c5a93d7780b5ce17855cee8a4644c6ac5cb52d958bfb7b6f1bfbdbb61c342f904d6db67cb306a845ad0b597eeb7f9
║  731ba7b13eebceb5379e42479b12eaeff82ea248ff7893cc43357688928ac71a8443c17ecde4f78469231d295e576b16cf2c3a557d735470beb9863b8900161f
║  1fc56e927b99bacba35b8b56cc7e49d4b66c26f6267e222baf431f58aa58d24e3f70707f6e32ec01741ec94e331a3e5a8724a54dd606a071822e0d1df3b0c617
║  46ceec11b5e37986220382a2e48a5d9de009e2a620c67ab107099e296b496809eec5f5a6830d380ed6cf0f414e00195460a392b91fb50fbd10d0ba951bd3bd08
║  1e246a29e3259e8f0a08de1c4ec635dd3df40bf3b708e445192b76ce61c4ee55202b5b5dc2319a8c68ee4af1a73404109d5009663f47d9199b48dc0c1631982c
║  771ee2c1414cc20442d3382188d3e92f58811f7262993d84d623c5c2de50e1c672301fecafdc006b2baabb0761e86bbcaaeea31d3e9b5ca7764cb4afc3faf7d2
║  334e23586d344eb71d39f3cdabc835f384cbf1044393ce0bd487f9a0ba9f8473d64e39f26eabf88ae32fcd58d7fb9314f7278c364261b248cc8109809d2934fc
║  b66f8acd553d0f9052a1e8959df6ea0dcff84512239f4b9b16a29275b2f745048d965fbbe54fcdfd6ac7ea7c8e34b896fc57d4ee030e4ab0fb3fb193cf2bbd25
║  cae66119d15f8c050737ce857500f05af88f6fdafbd0fbb57cdef09d76a6542b77043ace4cec23e66274fd11455ad8127fd099561c2514d885248c8dd7e9fbee
║  81e58796441d148c054cb9b0f21a56de824dba52071e337ab8da57428159a7c95296a56e6636f28b51a9a66f0a1bcde9339cb8461a9dc64db78f4258f28b7bce
║  9a8c312eb1a0de1c94c6734f2688bb1b48622112c8057ea81f683e2704b56dac98700469d1567ab1841cd974f7a0cef5e973c74bc044e58340dfe15715398dd7
║  f71cbb3e1ae288f2768d53e54b644cb9c064595dd1f46da3a11611b117620dba962bcd9338989500df27d70293c76756b7000df9aac5250a792a0c18f4ad14a3
║  65ed11fdd1b80c7562f030075ed66c3c136bf3f774da36fa91831fd207e5698223d4b12625f26710120b745427d28f527363528df816c5a7c1224805f7115225
║  85d1dba1edcad5f61fea988c0c2600bee5c4611554d47787fd7c3f350863068b0b23371e51a95d4cb4f42abfbe3d0b60c50b6dc44aed30604f7f20752d0d2a08
║  5e69653d37189ae4ad271609f5044f3f79c0cd3ba774b004d34999c031833520394ec46bc458b7f2f85b9513c4a9ce3de78a86e71c774c3185f49ce7ccb7a5ce
║  571e81d4b56f3d96f0ce6209ffb9f0744c78a5531dfc533a100d83acbfee2f5939db3dec2d84be1eef20a53ab77de33b3891ae68a801a9866bd3a167c0b7d4af
║  5b1bcafcf99b3f4ae41c2f24f80fbab7e6e38b9963c50171e8a50354e1e4c0a744f3e18076d49db51ae0f2a8d22eec7c0405a9a4be0f396de80c6d462ffeea46
║  e5d1ca94d785a4c2d86dc2449af331c955ce84af46b6b299fe855ee7c8ab1950aff86222a0a44b8073776af4910b8669a833b6fcc3975d7fed7afae1dc0e52fe
║  4cc9fdb6c026587dcb75ca45194f78ebd66595f16ce553cddaebcef920c210f6b27b13b11be913f81e3898c45bef0732be308bcbba6ccd96b0b43ac697cf1d3f
║  0498bdebdd28401abe0a48e9f0e616a74bd8749c5fa88f88b3c655097646b08a60aac8cfc9aa9881191cb70ddd066a904fbb362fff3a3162daf41855ba230496
║  901f452200dabf8d91cb29dbc82f0ddee3f1cb8ccf35e2c1fe7bd88ef663e1a8a1996ef9058da9f6ed34d2192b2016dd4e15b6f6f2fda66b4db5b08cb21d7faa
║  3cfea5e9bea9a5c3230bd9b16da881f2558cbda30dce1056a3610f5ed0ea8818fc7d5ae7406cc84605bf8f1e7c2943f2bfab9c529c51cb6bcc77cc56d98fd173
║  0eee6e3f47a74046d990c2b989c5ddcab24a42e27007a9a0bde2a3dcb6c96d90e39380f08a52ea5d4d95cecaa5bb7228f6fff72327b0eb66c34b0e4564f85e2b
║  ca9eabafee8b35a5e0f4fe7e9735847177e42735afa041edf8633c9ce9ac90b89b144726ca47aba0dd094076b85aca167f0ac1bb4f474ee61d7dddece74fb0fa
║  e69664dab78c5eb545171e48c2fc2bf24161c4b92699d26db4dbce9e207d998299486a758811ef25a3356aace426fb29f62872d45d66f1a2883166386899a3da
║  2a9fd9c0ab84eb1b0b07a008c1dcbec4cd39daad9ef1b36ed38e7191e7caca3662e6a1927f129e7ebe30b5a329551a17d163fc52e26d7a07468581c37298f2c6
║  7a7a882804b1e1b4a868872b08663ee73e86f6b33e093905a92506148370cc781d9092fb066bac27d3f7e5930ff93e05e47a121a80c375ce8a19bd825ad56307
║  2202c9e4ea8582f84216a767be64d6a00b57ccb4e00ac06aae4f8c4fbaae6f3240f590892bb559da945978c20d4728762f4da5b0fb0e4c9b3b42e725ffd0ffa3
║  74207647c85bbb5ad8c72ff78e45bd33c4784a6b32a347ebe1eacd0bcb45aabbf105d7d0a03ef10193a985e03c279952a696ba895439132e2b4ae869e51c7b18
║  954ee0e7efeacc58cf13f253a02f5c26d2260d6737164b5f995ee83856031ee1b714280e2e24b71a8562dc32048ddc972d071f59a655c12f66cf9d442451a238
║  881b88b126bf6e1e68b0784233b72b836dd3b507cad64853dc57811c330988fbefefc86a23ad0ac5bb95583b0ac0bbb50aed3d81339e3e63865a72a607fa5a92
║  b4e87ab2e81720656334914e151c97f174e3b8c08dcd68a22b1dae41a3b45d7cb252ceb742cdba7c7fba38d72702f581d9b8950c1e45b83ce987f1e8c5d4ace0
║  0a2f3a9cb1bad18a94a7ce4370c6caf63c3f7d7e9cbbc8cae2fb0b15213a5d5e68859bc5cfd3d6d9ff9fa0e4f610111a35880a4344888ca7bd00000000000000
║  0000000000000000000000070b101a292d3239
╚═══ 1 ═══╝
*)
