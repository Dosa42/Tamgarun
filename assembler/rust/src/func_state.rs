/*
UAGL ─ func_state.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Per-function code generator state — a faithful port of the `FuncState`
//! dataclass and the free function `reg_for`.

use crate::tables::{type_to_reg, GLOBAL_TABLE};
use crate::types::type_size;
use std::cell::Cell;
use std::collections::HashMap;

/// `label_counter` is `Cell<i64>` rather than a plain field so that
/// `next_label` can be called through a shared `&FuncState`. In the
/// original, the expression-codegen call graph (`emit_load_value`,
/// `emit_call`, `_operand_aarch64_type`, `_emit_struct_base_addr`,
/// `emit_comparison`, `emit_scope`) only ever *reads* `FuncState`
/// (`.params`, `.locals` via `offset_of`/`type_of`) with the single
/// exception of `emit_call`'s `__memcpy`/`__memset` builtins bumping the
/// label counter. Modeling just that one field with interior mutability
/// lets `Option<&FuncState>` (a `Copy` value) flow freely through that
/// whole read-mostly call graph instead of threading `Option<&mut _>`
/// reborrows through dozens of recursive call sites. `alloc_local` (which
/// does mutate `locals`/`stack_size`) is only ever called from the
/// top-level generator methods, which hold the `FuncState` by value and
/// use plain `&mut self` there.
#[derive(Debug, Clone)]
pub struct FuncState {
    pub name: String,
    /// [(param_name, param_type), ...] in declaration order.
    pub params: Vec<(String, String)>,
    #[allow(dead_code)]
    pub ret_type: String,
    /// name -> (stack_offset, type)
    pub locals: HashMap<String, (i64, String)>,
    pub stack_size: i64,
    pub label_counter: Cell<i64>,
    /// Index of the placeholder line in `out[]` for the prologue `SUB SP`.
    /// -1 means "not yet allocated" (matches the Python default).
    pub stack_alloc_idx: i64,
}

impl FuncState {
    pub fn new(name: String, params: Vec<(String, String)>, ret_type: String) -> Self {
        FuncState {
            name,
            params,
            ret_type,
            locals: HashMap::new(),
            stack_size: 0,
            label_counter: Cell::new(0),
            stack_alloc_idx: -1,
        }
    }

    pub fn next_label(&self, prefix: &str) -> String {
        let next = self.label_counter.get() + 1;
        self.label_counter.set(next);
        format!(".{}_{}{}", self.name, prefix, next)
    }

    /// Allocate a stack slot, returning the offset from SP/X29. Offsets
    /// start at 0 and grow upward, each slot rounded up to 8-byte alignment.
    pub fn alloc_local(&mut self, name: &str, utype: &str) -> i64 {
        let size = type_size(utype);
        let aligned = (size + 7) & !7;
        let offset = self.stack_size;
        self.stack_size += aligned;
        self.locals
            .insert(name.to_string(), (offset, utype.to_string()));
        offset
    }

    pub fn offset_of(&self, name: &str) -> Option<i64> {
        self.locals.get(name).map(|(off, _)| *off)
    }

    /// Bug #41: globals weren't visible to `type_of`, so `&global ─ △ field`
    /// accesses fell through to the UINT64 -> INT32 stride fallback.
    pub fn type_of(&self, name: &str) -> String {
        if let Some((_, t)) = self.locals.get(name) {
            return t.clone();
        }
        if let Some(t) = GLOBAL_TABLE.lock().unwrap().get(name) {
            return t.clone();
        }
        "UINT64".to_string()
    }
}

/// Map a UAGL variable name to an AArch64 register or memory reference.
/// Note: `size` is accepted (matching the original signature) but unused —
/// the Python original never references it either.
#[allow(dead_code, unused_variables)]
pub fn reg_for(name: &str, state: &FuncState, size: &str) -> String {
    for (i, (pname, ptype)) in state.params.iter().enumerate() {
        if pname == name {
            let prefix = type_to_reg(ptype);
            return format!("{}{}", prefix, i);
        }
    }
    if let Some(off) = state.offset_of(name) {
        return format!("[X29, #{}]", off);
    }
    format!("// global {}", name)
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ func_state.rs ◇
║  kapsam ─ 4224 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  3fb2b3fd8ff1735e515e54bbc72e86770606321d32ce43252cbeb117d4df164114042260d7056adafab97158586d94552dadf4b92905ac9acf6f39c1f2d55b0d
║
║  d10b4ff21aae759733b7cc990aa771558e0cbd4eeffababe9f2b3f407f08964deab4e10e03381c05527a274eb7501aec6582e9ba83b9a947d41c66395d2e2943
║  9d85eef551ae96b28f33a852778d4687ded2ef007025066ba45518fa8fd182fa58676b47c8b7c4f4f1a6ffe6d36a3ff93f418f4c87116ccde81493631b3ec7b9
║  7c90f262f1e6ceb8421e03585a9caf8e7ada4d73f0ea391d7cbcfcc49c1b10dc84848111f44af181e9e57a1feff08d661cef07888c6fbc073942cc0f93e32975
║  d2f06075f9218728df47143e3a586dafc57b3b32efc9b4966c51f537691ab09b556e5b55d13b5fd3a5b873ba356aa3335fd055b074f63997f54900e9fdddb459
║  5b9359c23a460db7bf567ffd69327beb1bc2cf84cd1a6c91cea09eb39c8e14e6b7c328eaa875bad92010289054d7bf7c846f5a183c201203974b33ba07c765df
║  8a3e2e9b7c34957a98381a615ac9914cf4530c75446139a0dedc6854345d531921fe6875e8e2b5bfab3d55bc0ce69d84f99427e7c374d912ae218add4bc38648
║  158693119beba53e333b083d83c4a6e110c73ea589530858a162f2290852882efc93519cc1648c69fc7acee1b34c1c3c29e4bb39b46ab4d1ed6f682a4840c47c
║  d5e8935811c9fd99a29eba9d7e8ef30efa7b58e96e4350ff8323b4f2d5e1ba5ea74d34aee7a7ad084a6a382d6e4dc0c96869391ebf9b4a459acd3fa201143e52
║  591adae207965b43c0803625971ae19526ae0025b27c74d839b3477e9e31134756b9577fe3c20f8e4fad7e36c721459848f5bcb1cb9de151cd2db1c50fb90b56
║  d701ecd743ff5ddcede60f6e90de13a54c7247e420784cad120dcebfb0933ff2a3478184ff0e9ef7dab157c8f00464055d7ae2f4e37d90b9ec647de2a766d98c
║  66c68e495ce369bba045a7737f144ea11967a1cb24aff29384e36bccbe341afebae6cfbde95cf6c2ccd3e29843d1858f48b376ed29b5e1300a5c46e1e38e2bf9
║  d19d69faea96eda2895125d1d861784495d9aca2f9ac6c07d87bbec6c99ce10425f5bdc6b0815edd2409590db6311753c14f22a5f22d469442b900fed3d1b2a6
║  949d9f7244efd0d910425b91434b62bf2383e3c680d76a8324e4245d773a34e412c572cc20d60f66cb736b2a7b37df260771ebd8a6238556c09dcbc72cc0562a
║  f486ce71ba248d5a6750f2b1eef30f73fb19507e8824cf32dec64c30e5bda875f40a3b1a09f492b53d01407d73cee66af95dfc3ca474e078d571da156c8e964c
║  68146ec5e28adcff8127e54672bb739896286778e2542b94729f4038a636ed9738c90e87f94c461d3e7f55a9338617c89345cdcd7f197c86284c03c18bd7b6c0
║  d305d0cda6b5919e80d73fa27d59a550887e2c90ef757ebaa98e319184d22c3faf0041b47b6a23befe49e04dce5f9b7fa62e3c7c7f553f2d0f18b2f2afd816fc
║  68aeb69f77ea5b06c6083a739fb35807ceca7c2bdeed25a4ab2bc4e02dd00434115d525cea5386fcc027d37463cd4ba2b89bc69d01f598c49253c48860ba0338
║  73902d29fdbcfad09388dba606ae7e78fa94f3386a9ffa9d66d075dbbaf7bc5274e7c1bef72a46b4c4e9f3066b08e9a974eb20d76f1edc9b0e9dc5f91800f764
║  49535791fcf9380bcc5e0d83c9fd9977627021a0ecf1811232886c6bf014ffb6de13852eee7d4af96be2bfddcf41920938dc0b48cf129abd8486bd5a8577ca9c
║  018557c4f7a787e9bebeff0d9d48a9d45781185a037486ad6fb5669e68d044abf828a7bf4a039c30a19972aecc501df57ec93a5cd31300424b0e12474ef4885c
║  8a32936cad6f2e2fb597c6557edb753757c9a91508122fcb1618bc40863f4030e2a59270ba4b854c84d735c445561a788c587a6d2dc48767bd4c331760f3d625
║  ce41025b460358a3a6a9b753d594cd918f46efc3b7c0b24b2bbb006960f8cc41e6c7b9d98afc12001f3a8b18cb0b64eb5bf0dd4b6bd137709d10a6eb9ed99bda
║  9fa77474e62043b2f47dabc0d917c253a2e25f818f2da08fad8be169d516bd397cbd85d8f732d55da59f444880d289a77eb4deb5d710cc248d2cd284ef413181
║  567984b41d01a51b5e51559bf2952376ead8bada1622db8c5ac6e087ec3328ddadd6124ae66cc9861f4ee6cf9df1e620614c0bfb83b66fd2196fc829fb557526
║  5c2f6d6410474685e79770267f887f7fcce6f25bd4eab96af38030bad7b340d60b0a5fc23d9da794f257fd966c9d0f50da29a9de80df38a6f1379723fc77dcf8
║  57b79d97ac1dae3a33718324eb516533864d0a460c0e0bb952146ae073bf63b467e30e1f3dad708364c8ee39108ebc908d23382f9de1077e7dff86311a67f7e5
║  001e33c37fd211947758ee081dd50256559fbf968170470f52fdf0fff2eeb5b16baf96dd6b51fcd66f6bb6d794d9c6dd24311b2d5e6857c8f894d2c9d05587d0
║  f4a75db5f93119a31577fecd3bf01fad869d89308e9d2039c434a2d1ced4e2a5c0d989d3acf1f26aff16d67a2e374391f0882cb52e849da019ebcda50a6fd6c9
║  59f48f9d7a9169278ceec64780b16fe81878a68725e783ab755fc0c8eb3337e06ee646aeace9efb2cf95fff63482a7c2e7292e45ef2302f6bb557e81e172eb90
║  8499b11304ca590f692b25942a7c892cdc7d739c8bf07e68eda35625c142b739a86896e7b995d675b9fe5fce85b43690ca82b050bbb2f77b7950f312cb518fe9
║  2bef4c841e1b285956439e195b51eaa0284bc7631885b7174683041037c9d036b4efbadf6d969fdc1364112413b59b0a9645c9ece0ef1293279694df94e31ae0
║  71ae57b2cc58260054a2d74372d5658dcf5bc07aabc6fac993aa85efa75465875dbbb05a81b7c1b3ef250c45ca6bc2a58e2c7602f41852fd7437b1c294c841a5
║  770ef32833df95eed80afe98c07a2e081981d9e0bdba84164ef9212347a06646133200d65638ed63dabc75450f30d42222e343128fbda5cfa762212193b5e797
║  6c23005416297ea639ae8d0f2e3006081040b32b77ae5a53e80018564ea207091459a5ff90240e98778083ab0ace507467fa9d8922f1e3a1db3e63c749a5bc90
║  dd6550883bdb2f01c1ee6bf936a55300288487365cf7056cb90e6809e8506a7ae933b1df32b2d41e554dfa466ca9fdf0ba54f0c9a44b8520e7c44379a4a119e4
║  eaa9b48bf00c2406bfa4510b5ace5b876f0b9b2553866ad570c23e30eb9f957496938296d544bc754b05f65c2f0fed21a654ef576442ac6512e33f83da03e5f3
║  d7826e57308fdfeb156fe8610a27ff898f4027d55fe51c1c0b3eb0d80ff171a989ad2400c5d3f7776684f436aa17d4304eb38e75b8de84c3f8ebaea02c2d9b91
║  7572decabb7ef75a22291aff5e4707f0c7878fa2b645958684b8edb3a36fc72ca199a2320580e2ad877b570bee5704942fa04ccace840f6afaa45b22782e8476
║  f2cd1818e3a0b1cb59bdb0cc497c81ccc3ed018d29d18a2c8949c8064a0a6983b5f254db156d335b3d5253e9e6bbdd5c304b21a98bdbc008cfc643b54a236992
║  e7c2911b81dda0699a104e8555e4e841c58ed8a62080b27dc1257e038528b83502db70b006654614105adf3e44d30af4bd4916fa9f5ad00bdf29a068bcfb13f3
║  14124d7964a22635dfe01f5df2ec1004e565380bc54a87d31c4bbd7d78f56f2aa0e6d17c4ab2ba054c354dcc2c99e35fa84f5ca980c56f136917b0b80d8590c7
║  8e7209a52a774c8483e35bf32f756fa01f2bf6c69e5d289ad01791ac016f445e2c13c885272b421239a8dc213e69e5cf5cda0073078e70d07b6cbac3d8c92b71
║  cabe55ed66f5f91ce62cbaefad8d827825b466e710317905c2d38a94f33d9a497a74cf62795c8d621007a40df9b5daa6dd9b0f2591bef3284bdb0a591e82c0bf
║  049ca15defaf52bc9dfb2f965f1da6a9d91119abc72c2751fa85572b2934bf2d96198518787a6b1d0e76fe92ede7ef92033ae94c6bb93308e5c303fb83b31214
║  1c7ca3096c4cf228022267e598f9715902d98a465b31632e3c0de296618c5da2bbefaf351b108780ee8cb63680b8f2f5e0e8b59a89c29b0c298d1b6f65b9feb5
║  d1899318b423cbaa10f7f7dfbeb6ddd2d9c4fa75d8feb2809e5f2b103d85915a783f75e2c4b3c32e6f8b176998bb73ea7f9cbc4ffc48cd4b356c74fd13be46e0
║  f85fc36d79ab9b2b67adf7f4b19f7cead41f036c1afec7ca94e2822fa2d3b11bc567daaf70f4ecf142dbfa64331ec57d4712af60d038eeea312f22f313219da9
║  d6e678bb88ca6305f8f81db86ee6da133e3a07b5d313c67fa878a9f9b6b32f39281ff4a8255e19dd9d36d809131cec9f1bda9b8e21fc0b0b0637fa6ce34fd8eb
║  3435e2f23cc751629cbb5b68fb495f7e8bed1b49889544a9450687404ccdf8cfa7c91f26d10c3006b530477135b120fcc3026c5a7b1df0e3e882bbbaebeeb3bb
║  6378ec2bb238d7d6ebd0ea8011592d3ebd4184a889202baf85b59976fbc4bec62666c32c000292a8af8703276c4d099cb00b1d507d5298e337bb619617394f4f
║  4eaca381bd2d318c97787ab17712045431da97f45d480b853767f2e903fac834c4f80d46a4af3423d9ab52bda1fba3b03afa046fbd72cce580c3695c092ecbbc
║  4cb986bae3a725b3634d4918da0c2e5b8cccf1651539a3680ab245c4a398983cbdfc229f2c025ecff6572be2e86e0e333a8409f036f26bc17121aeee1e258b03
║  36dd4cd39a2bfe2c180ee3bc566930596a63d8a4a7694ce1ea9f2f5c27934542b5bb292b20d2aa306ce1c5c57f207fbc4b066fe8c27f8560b8ff3049929d9cc9
║  f367100b649f9d240b31f7e2fd266e38d38154b7386cacc9e805a88c61db158bc2934d8589b0c3d8ad119ea5e44251022132dd932a9316bad2a4de6af8ff924f
║  c3cefa6ebf0e2993ce1da62db5d8c3af21c8e459407db3e55c279b98ad2f1f6964ea6b146f474248366fbfadc5b24768848bbd5b8ae5da0b5e80ea95094a79d8
║  14608b1b6a6333806c2c27ef2ba736b5603d029bb98098b13c1fc143f89a7366b6a6bbbc659b9476dae3afa99410ade7284ee6ed8c19d97cf9e93c933ea60362
║  c5cdddb57be1e0d1f88bd4bb975becf42d76bfd775aa60449bcd7df33d548d0883fbf1db1d667f9ba565a7aa5e16e01ec05ffbb187c03da3d5c4a85fef20b849
║  1e0ed310cea8f3543522f9a64f77d2dc84324d3b1adc3209cc107b96f6a7e2d2f67f8284fb9d95be88781b81f2aab7c3753fdfff666d2c805637e1a4a35661a5
║  4fe191e95adc15e132139518d9e1a2f2a58ce294b96882b0af84e389ac3854681a74aa59a1a18aad1fd388e1e60d48dd0bd15c845e1cac4a728139e74f0d1e90
║  11db6fa9557597dce11b4c05f9017e1996cb5f937f48d88a0c76fe91b1a5ac8333d6d7c5f08e2ac8c1dc4f6b20e609dfbb3e1f4b14d047fe793c300624ff2481
║  0b66b80b6a66245458dc510df67307df5ee48b2b7e49299a63816f1457c0e87a5a73b66ba3065cf0d519bbed37ac87c8b692131daa239cb4d55609cadd919bd3
║  486b4bd8a4a385616cf1e23d958587bc7260b51c6f7dd595f9e703aa6fae9a8745cffb0306e2939a7ad77f05276b802b3b76384b3faaf2fab062f9ceeb4453ae
║  0f4c8200b7c302962b62b612e207aa84050ea64c298c391749e3ecb6f6a8d38feed7ce486295a095fcff9c37558ed7a09ed4d880dfd528f8de01170329238d6d
║  1780b1a77c3d1b5a7eab9202879cd8e4a65837831e75e74c9d14f6ab634b4241bf333f4ccc6cf990c4feaead2b06024011ba8c75723d48b2f98bd9899e1b0709
║  3246257c8b5e1d8db1ca74df5fa18f044591d2e8f2e15e7ab516fa07a201b01167d2a6dc76e69b2ddbfd7d69c220446d22b169ae193a4861efe29a9f69927171
║  6c6b079f97a852780a375d7ef9a8e0b9c3bc3de98a5500d9e2b2ebcae0a9414a2dbe3b4ccd88b75d31785a95b804fa4cb2b9e66a67c416a8a421fe3532e3f01a
║  ed12bdac649998bab8a8ea8eb10d6520631d5dc781f5cbabdfe484ee391de7aeeb2b3740670ac3d650df09eb89e3e08bcbbaa3d68aaa934c8a0a9b1e347d7ac7
║  5712646d3429c3d9be3c9829039ff9d7cee12e9fbac25bf03f6c792b21aee326865702fd7a0f25def74670b92169dac9350c453228be938cf802e5137a2d6198
║  6100bcf85deb10a307268458db78171ae76be5ac6265f6833f76ee06488955d508d9ed428308f4f08e640bdf05a9894b66aa4c296c9cd51ad3a4d877d0477db9
║  3b7cc176776a0e92db713d703933eb8da2651a2fdd9df16160f4585aa6ed247a58cbf706ddc33f8836d59497da0936afe7dfe28fa7b4e0495d6da1d6b713bd20
║  4686bf0611ee7b2bba6092e1c9c6bd9c2da9e8d4da791d2add16134502207af975b5177c8c8804ad03b9a3065394bc8ccbce3749e5577ec92859e8742f09fd19
║  03353f7d85ab1e4c565ca7b5bcbfc1d7d8e40b0f1b257d979b14484d5d6ef30b0e2332455879808a9198a5e5eb050b4b92acb605275c7d84959809183e5e6276
║  78c1f800000000000000000612191f2d333a43
╚═══ 1 ═══╝
*/
