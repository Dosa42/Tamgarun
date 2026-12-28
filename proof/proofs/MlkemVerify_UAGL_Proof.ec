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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  73a05f2e0a11b9c69ab1e5a8ad6ed5b2faaacaea837ecfe621667c45b67fbfaca6077698d1756136abc50beeb12dd1f0a35a754660b3e8d755ebdc0c6205f80d
║
║  961926b41e617bf5fe3a86b798590bfb75d026af247e7fe88b2fb5460d04d5ab21cfb1c0cb273ccff704eba97bb99aab35c0a1a1f0a255aa1c2b8d2318f8c94b
║  79a7cab9ca35339edac9ec8031ca662005dcf4f3fbcf4fc50afebb5cb09e42db98f0f188ad5b382a97247eeac5b561d7bb1c9a6a86404d70a283f0bed858d5c9
║  a18b34464c052e6cd1198d605f0f3656d38a75b73a252a68fe92cbb71c18b8cc6d63b117d34c0dd0ca486a16ec26c55072030798c853cb1546c4e813019c803e
║  a9b90f7e194e6d2454ccb673071ec98187e4a5c3aeb54d945d9933975768dca2ecb6a597a10b69695a8206c797e4fa0d9411cd39a58ff7d2614a5783e9b5b9ac
║  4bdb2075d8ac6d679cedadf9766fcfb67698376944e77f6ebbab6706701c0f7b4d9e83de1edecd4ed9d73072ffabdaff2e392c383246c98dbb1dcce22fa88627
║  d4fdeaf9cc222d6d36fe5704812253f1ad58c852a38a2c8c3ff199cb79656126d61036519d3a1e51167ed65f47b8700b1928118393ffa693bc0fa5889d8436f3
║  f1cc1c2018e5c531867f6ba767342707bcfa4fdc6fcbe6c5d47c3d9875463d2e6a0e28f28777a60afd213374d99af3ff33cffabd0e8dcef5f73e9f44cd476b91
║  5ec7557603679a781df53c3a432b81a5200143936e49d3e70ba3543460f15492a29412673c4644e55cd137739f58ea80e319a59b60d4ad3b2715e39b61d77e6c
║  c63c6056af98b7c429a5dac2aeb57a4041a7b20d873647dc587f5d1ef519a2d34f1f6fda0b736dbd5f7458dd0cc20579071941f528de182ac4c2cd0723ba8664
║  8378d4700940f81caf410b6ae76bf7fff78be9aac837f8ba44015ed3689bc9fa5776088cc3995abeb24bda1c04d663c00f77efa5b099069ff5c79b3aae7d3658
║  ad6814efce1071b19678b60e3cbb0391b3a7e09372cd193773fb5f08151c070d64e084459227ff8e0195a19bcc76c0cb80dedab53fed8c831ac407320fc26559
║  0959d15ef859d8e3f992f3b678c367ecf2e7f01690cc792ec8bdc8a7817cf55fd66825b69754e558af5bf36b571635b7259547fb695f9466fc0a9958bbcf5ea0
║  8c422b1876ec5317ec3874f59f711103e2e85b60bfa456a48dc9b5a113c26bda00494686159e48d14fd4026301433c0d09f8e5014d8f4d41efd5207eae729c00
║  e748107db75dcc59367bab21caf545a0b3382e78c329ef8479dd37dec69cef7e1fe5bee9c543e2604ddf15f2cd6b97f62df24895c4d06f2ee79839c52b713694
║  48296b221e32bef522c8e697d6bcf7a6c4fe54ec8296deb4d8c4439748632b92993db1c3be23d548dbf27f4df1c0870e0afbd0905289dab9a995bf943104b2ee
║  ed9576ad8e550356a3c08ca1f16179149239577ac73661fbb8a5ccc469a1c9bbdefac813a4c14081f5986dabf9b897122a131cdceea59b1d5c73b9440aeacade
║  9da48bc321a43e9fccbf0601a1ce5d186a4c0dd962920f09ac71e728d6566fbafafe698e374cb2e09d772df4184f7c12308c41974065c101ed3a7f0eea91551a
║  3e4c90cb9ebdc9de4779bcfff04961221c1a048abb2809f75e707e71575fa93b0987bb28aa545024c903dc6e11fcf99c54ef4fbc4c3bcb229c7c8e58abf9da83
║  690c8136085fe08fea69c0c49a43bf0c68c8b34108fd1cb357f45ec61b3b364b6ab291b5bec68b1bfca3ed2b8ce9a8fc15398dffa05eba96def084f762a742c7
║  762d5f7823065eb66c78010b9a0d2a5d036c497aa7cf1ada384568c194180f7abe123738f01269a16fc0a91e76245e7959a24747c58e565a5ed5330c2736c34d
║  e06fdd495741afff977151128c5de3b26008845d5b2f0c51f9c4ac81fe4fa8827d659fe9ccbb28985496f1198cc1aef85a9dcb4fc96788e22a1b7b8e78a1453e
║  afffb0b37950c768e49696f4c8a3a90dac9c2d10d6825fa203dc24b3a910e583b8b77db02802886686bb2c8743cd592949ac64c5846e67a8e48d787efaa53e68
║  b0eaaa69beae7febc267bbfbfdb48b2549ac7ad7d5f93110639417b5fdddf1a0397c8d521ff98f22ef8c99abfab193fc2a111f0fa05299427be7d7b713ecae7a
║  b5f6552a891d67bc50867315c6b2552ab4e342f8d27fa8c2c3625256b9b5831869ef45585250a4bc176404d0c87af6d8d2fdc1fc5330ee86c6de863fd7be4708
║  2c8b2757ca85661487ad255a2e52d757e23cb5717d67b1244d07eaacbd6339f78415e21ebb1d4b4b50bcf7f31e89e544e11fffd76af9d0778577c70c32fd30d1
║  19860bafb31c6c9b901775b9cb408fc100b565d02346c27c2b050bc662b9cab85801237ddff62abe41c88a88be3408d62bd5d4fd31549822ec401b5a4a3ebdbf
║  e087bff74682b0cf6d372ad29cd654bd6d79a6fc60414979f13e16e0adc04f376fa2c646d5f29882ac7c4dd936a541fdfea0beeae71fbc800e8a49d2888bc2f5
║  3585fd5bf93d48c23d353ca220e6db63b9368c37eab983a05d34355b31e35345f31182737f34aff286557f3c086fd8806f0258a31a0ae22f31e3740097274771
║  d4e3f4af958376a01d9ffc0109453cf2534d94fc4c73860de34da09ba4dea7da3d74c5c157c48dcbd6aac74f2c13f2ac0f28d4483988438e37bc2eca1bd9db36
║  d8016b53aead60286afb0633132689b16a48b4d23b312d9e02056bbbbff1c82d5d84422fe7400700837c02e5743d2bf3e60e2223eed5a217128afca1546215aa
║  631daff2de62be75129ff32e01f031291dda59ad85c7a8a7c162b38e696d7ec7e9091ea52bed9cc3de392d301535dc84d5390b8e5c513c35582358e0f59d75bb
║  ca88512555d1341abbf20cfac14d1c2ac12ac2ad9a87134958ebbbffffeec25025383bf63403d20076ab613cc336013fbc1939b1089475294a4dd4425764c913
║  dde7d4d5fed267bdbd837597713ab9da0e8fb9fa74ecdf5ff7e52ecd47f63a97c48e7101dc6c8be8403a931dd0209cab672c4996d0d9efed2a8b350bd835369a
║  c5b9c0bd1b45954fbb61001f1ad934c3ebfb9e1bff16e5093ebe2652c71e2db2ff61b9335e1284a7ff11d9840cf897cff6588147c3037229527c88f255646e2a
║  d3bed9b46444f8a4704dec718cbf85515a0a3e90f94ba216a1806543af4001dd89e4d63c532b254c3153ada649df399b477c181a321da0daac5cc6df15e1b0bc
║  722c2d862f38f8989f57373c063dd73fcce8526e04f9471e3ae22576fa46836c5d81b4215f7139d5ff13301ec1ad8c2514458623e863a8399a5965f4d39e9029
║  054850c86eb9b7d4644afe1abdf765d632bd6bf033c43048408227f3684eead7b96e178e8124cc75a3b65ab7198b87a88c246b47d568773c15dd83cd798f01e1
║  ea7db16e29ad8c428c8a3edadbd52bd5ae5c0dabde8eef47af6ddc6b263ba082028af9521ac0b54bdacca3db01a88e58668007dd480e1834c3b2c2842ad1f08f
║  9feff0549b5b2aeb2d7449e5d3845198aa1d971d522b88cb79ed33881f04879097a7afecd8b1e1fdc05e56cfffcd4b5239a3c412b05035b200a030a11cb24526
║  dd144eba20c0f041f2b8f32fd99001374c0153d95d041d4fb7c3314ec611deeafa2a536739ec5a2611c476e20f3b02c154ec89463f8b2342e97e8b2024fb39ca
║  739756c2e0f53bb5360d1359ed5e2f8576daa5231fc16f5dfcfec6ad264614f84e7112598fa4ecec7189844c2bd1f226f7188163bc081e5ae03929ab81026103
║  4f8d9be72fb18d27b74ca62a4f0beab1ce237fc4edf9e786e826f1a230128fedf790fc2e68397efdd37cd41dba2d51e8610dc405fcf53f204e1a3a7d49fc6a05
║  a18000d2dd33bcc91f3d1a35e458a44463284c6e40586d0cc31f737905408015503d0906b0f477e7671cf8d6ba02b8395e1452a4ca13724b03de72bfe8df008a
║  1b91563f2a934fd6d0918eda1425e303aea98e106f7c6031793af4aa59ed80e42dd9d7c0c375f9b19d3f3c382572d41e5162b8ebf6b4789b173240420aacaa1e
║  00a2d609331de76d2622afac76643274b071e936b31f9aaae600ca20e056ecd34220a0b9a5a0ec9d93ed0cf93a8ffce87e92715e6976b9ea0f22b0b87da36eb9
║  bab812509c229c5647239366b4c86d7c5db4f7e262ba703c14ed345504d4f2a932dc4334061582fdc185b7338ca68186e292c57c9da60c55a3b45cbf63506a4a
║  25d3420c500d0acca08b8530289d6126a554970b792997de1149a614f98c1261aaaa4faafb502952c6c4ec3a28fcd516e2df3c20a57ef09ccb2410cd05d7eb37
║  2c129c09f1d02210853b2c32ec08935137f010dca200fd1bf795343e8f35776ea6ca5faed2d629ec9f48f98743e98b65021edefc9eb9cf3294dfaa7cbfafae11
║  50a3e3fc0f240f71a1ebee1cb690333f50b9db21ff6855acaea783f972ae0d6b687061cf00dd25d8bd825595e52b12e45c80eafb98d92bb58bca4462b466a01b
║  3dcd29859a5539ed4d4b66bce36ceddfe43b9d727c63d0852a16e077edb346581d84bf615d46c8d4808f88b227d90b2e00076721cb93a263f313b24dd63f08eb
║  857d3e30adbbdc71b0210d75f4ad3b9e4e5c869bd32f01d19de8f0e6eb87ac6fc3ec45903cdc81bce0442442c249b359a5927d171bb3ad8af1e83988d54453bd
║  029930d591dd6e5fc0c4acd4a60d43967a9ca9fa575a9558b71d72a1fbd8fbb6372d801793a3630c66409b1c47f50f1156c93e54d4be93ee8d4909609d2e0db0
║  792e3d0d74f1723b5294b0e765f20f7bf27e140bb653cf937b5604fe5deb1c2fe3ae6e85bbf9914eb395eb4a53bdbe1393a378a561f4181658393e2ad09c9dea
║  90ad82c3b8d5f75b34630748bf9c5023a334f3f8912d9b811d7a8d9722e6826bb4591b192e27aca5dda593060923cdddacc34abbbb121bbf960018354df4fec1
║  c02cee3f1a6361bdb2d262b7e63d48fdf34296dccbe09d07e746077d6b05fb48c3e308ccbbe83c0f199744a7624300cde52dc2532bfb1948ab7ee18bf09bd43d
║  621a74c976b8502ceb91a0309114ec0ad5fbf6fb3b3e23297b9824c0df7a61fc528e4b20a534fd99695ee6a88ca4b26e5ddc633525acf339c3b231126655d7a1
║  7964527eea57b4a4c207c3fd52b1412c43b7e8375cc16f1ec540e356c40111ffd3891b82153cd4e69d49245d012c07492af025ee5549f37c24e532171d409901
║  dcb8c811080d1eb70d67fa4792a0e5d4418a9f8020dfc13add8bd36c3b2605a360f46f48246ad7c575ee84b685f849a05dd8b6b161c0548c53714ea4ccc60c50
║  f4ba74c202501f62ae4a7430033059af2162c382ad082309d9d0d162fc2df8f714221aaa5c825a17f575bad17404aff879e53e1d80bb9745c3f0c5795f4294ce
║  ee6aff6973fec0e54ddb2bc814a3d899434c637150b2c73d084957c0d002093440ba75f178aebe7c6669adea1774952d45ce34d8372d583bd5aa10703d11d7f6
║  9e5053bfe144f34f9365e82415c4df2af3f489ed1df3cfd3b4635286e47a527c2a1fd808a393cd358b24902d1dda4148b897dd00ab19e6de2c1761d58cc4dc5f
║  1b199f8a4feeee27ecbedff74c593d0f5c65eef53589636213fc1e899ed15502b32ed0ea119d9693646f11da170b89f91877e9aae0cd91b466c9eea955931f81
║  bcfc25dc0e5cb1b8bcd28e8509aa93af55949aebb06a365a57a64b711bb59eb8420868c1e0f5a5957a7adcf26855dff6410403d38217d53973600180de8184e3
║  588a9551c85b219029b5059abfc43441fa00181c61d8ec3a97c610a42a5b8deac8bfcc6272b03bc4a66b8d395631cc9621e04858a3c2a1a4700471f02fa9b2c4
║  e1674d148126a60845bbd52bd11e219b7e78c5c7cff33f094c516d3c1f464224a1d866251ba977a9a5c960ad52b29ab1ec3e9e21abff077735e8d69a73a393d3
║  5ef4f9ec24493535610d1a345bc44e6dfe706c7770f0ec521be3662ed1e6d2bac8a4c29072bf2154cd91e76cb36467496d8811b9c6777832af1ca4df67dc13d2
║  243440eb002f96c506f91d01f5eab4cfa7b838160b7b0717a413cf2a36461cb8273bb06c67579e25bb7872f21ace428db98653358a47e59860f1c65e2835b86b
║  8a84bf8f514142dcb2a13719e167f7b80522a84d15d3f14512d066757d415aea7e825f6a9e8a56922fe066c7bc0c4325d8cf372b4f7b02b24fdb8d8bbf5177a9
║  e4af20a365a497e5b3aa3e5681115e7550fd1af42f6ecc452ba34fa20fd727c5ae8606b6eee024d226a5eeb4a48fb592d65cf6fcdefd0746640d4c8bc1fdbb5f
║  176915d39c58c14493f2d56b56a63f13d0b6080a04cf641ead7cf27b2eca11820c1558d97cbe9f4d2b2ebdc239f58da0dc3348eab4483b0896b3d98e568373bb
║  b2a42aaf51a353a65664e7823b0ea2f2bfd447eb0117075ca0fb42742b2f0c91a9a845c0bcf1ccaf8d859663850ae3ac5897ddb9b2f609e6d02c5596c1781409
║  074f8ba6b6d30d4064a6b8c909171d284156bddadbe3e9f85773bcdde90b294c5d6b7e909fbae71214577b98a4de0b44a1b4c4cd0729ee000000000000000000
║  0000000000000000000000060c181d272e3437
╚═══ 1 ═══╝
*)
