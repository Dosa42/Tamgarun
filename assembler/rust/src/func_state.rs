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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a53e302da72b3b98db2413e0a0ad8de9d8668056048bee8265f4c2c30187890288db9a777861af8fd7a4532daaae78d7b0a3cbebb4ac537f1753a5652a6b6f09
║
║  c1f1b52ddfa5e69b2d204764fc50619d5521d4012546ce1e03f4a650ff9cc799401bfea6a17b23a872243e4a2aebd988e82ee329eb7d66d1ec0195b058418452
║  40ff40ea5e8a7eefc219d9ae8b81a1855a6d048fa5c59aa0932cdc843e293663d65b268ef07609dc87bbd2a09910d4609185a575c545b8ca07d79ac46d30d303
║  204ef1fd315124c34ee81bd377dd10a46f334a19de218887223037b3cdfff527928fa13c138de57bf095cfea562da81c14c8b227b7cc580c7d9224dc8d7bef1f
║  2d608ee2f8bf773a5695ec5cd6437f5c73f8603ffac571146ae4bad92f9229dc9b4c7bbdcd743f549073a7d0b7351e219e10e0cbb05eb4c08735df0264f7340c
║  192ad470ba535e22c40105f4cc65da29310d1112e6f81929705944162e0235bf17cf84dd1710195a4a053b57bd1eee9b304a548fddf206be676fb50b1b6cb113
║  db797876c18a904dbd05e3dc1748bf747a46640521486651800bdcca0cd5900c943ff00944daf679b8d3e841b37cd3382a30adab7770035a7334c89706091b0e
║  25301891896129e726f9f1fded6ceb07816f2045071f000aa43673d7d234ba59173af2824573afd4a99bc3f50c7678b3885d0b18e8e858a55d19e6354d934de5
║  cc8fee811913279056ec3d01399727f21f51982149bb44a376098d84a574d56b918d852c5a8e0c9baad232fe33e6a5b0d3a532a157415ca20bb58d4476cf52cd
║  d6b98356d8e58f973fe4900ffae8bfecd3405a9bdad9093f9e714e5941776cb162fb2a064b6bec89b604501caf64c95c2aab54a4c4a12f56805de79f22fa7ec1
║  f16a2ab62b1ee103c4c3b3e68c4edfa271503317efd7a876d06330b2089b86f75c2bbac548f3a1d20f7518cc53c7e41ea603273e0bb815c21b6d8e6fb6648ee2
║  01ba64c26cfd9862b896ac3af3398d4b6cf9ba20bb94a79c512a911d73dd3d783d01b6566ce053535f11effbcdf30f65e42ec25152b741ae940642b185b84ca4
║  8f182e192a8d264fbeb9e11c4763194828382f6eb38bf2bb3e76e692a1a83bbf9fcff11994718cfedce95cc24ebbc9250e66c4706840da14bc818618c98749a2
║  7a274f71388b330db2e669ef8ef78621b540d771d8834a33815a10b0d0163b473858245b3de2454a99ed3c3002ea1be11dabb1e41f19ebe42ac348cd3bc339d4
║  31d8b3d4d2033ebe11cd23307840391ca6d205d8bb06a5b7a875345e1c128abe09b0a1e9a96e38610c0404b1f4671751f6b8bdcc36d99c2e4920c45499de1f10
║  961ad8bf08695f4b5afff62a2a7ca3ee0b4d8aae64bd52f7c71e933265a947bd087af3f196e1245e5d431b1ec2ef363145377ffa0358ddc38d3223e10210a8ec
║  841ac8dfd473df0b2d197bb0f703cefe6a99a81ff0bd48c3c3c50b315d5d1d99d2b6b3bc74b38f199f12570b964da7ab5c79cfed3cc715e3173f19c030abf8f6
║  eb4bb835e92a3f4e5e909294e07c21876971d9b423d0c638d24a1168b5cddd1ceb12aa6b0d7d5fc41e5305efa2ddb08058aa98f2f74f4f5130e009ae9c8b9218
║  034f09b8e55c6f5607ce0b4b1432a58b0b8e92070206d76fc9cbdbb4edd9988a0a0da08715c2ffbf90c8cf8e8c481ea72dd46663155c81c9dd9db2f126c4a856
║  be358a1f480cea8def3372a9771381f8c064ab0b6ae676af2c9932e2f4a512de0c8e47112e0081667e434f7e0ce5ea130e84df19bb96ba950241b029066903cd
║  66ba3586af26d1463f50966099f2989631d1f54d269c18f088eb33530bd39b2275cc286f3cec8bcbd27e78b3961d885b1520fbcc3fcbd63cd423f8978a18f893
║  ff0d59479fc3e0c611ec022e5bc7410c6461c4d2fedc67c61bdaa5dba2ec3c789cf2b9bf68187c6ebb01cb9c463201816061c49f598465314924f375501c474a
║  59e53b530fa5f62e36ae63c5c52dbfcc2ddf9d217e0602e7914ea4a5d43534f07e98288d686727f6725bccc51a4dc32b94ad1b1ae1f82a5e01b257b4340a3315
║  a72ca1ebf1000bb2d613aed539b546190bda87fb01c8074f80b8dd3e708c58ce7fa1a1ae456736fa9beebce167da45f95b1114e0c05bf9d6edb2122b978bd7b7
║  a60fa00194601ee3e4c8dd2b008abcda619760c1b061de3bc419d04a9836df86b21538dc1c7789be8551251b8c629528c6fdf3d266077045f349e7b695014656
║  5e8f5d653e6ea73083afd641b7a5c35ca9299aaee93503c8b9cea7cabba2492da635db6a31da748ee7f8d4e268703da1963880dbb39d9637ecc8079daebcf127
║  44b2da8aa2b29d327ea5908d040f5473728347e9caa115699cf0a415de1ff7ee4c5c1f64e97da8b54bf9e229726e66ca48f043be4214daa90247c4ce9e431c65
║  e6f0fefacbe4a1199ece43b478dc220fd81cdfa687ede4ab136c995aa87f0a3be790f976034232dfd315c60b20f8e04717d7d4d94df6cb08f86e81b3f15d4885
║  75e46bdcc2af302b9e0116ff8134f44610d8ef57b144dd2a9334790a6fd306cfbb4ab95d22d7a16df56d68bcf924503aecb5afcebf42e153e035715375f0262c
║  feaa87d1fa84ce2b5a80d14040eb6f559d3fdc683f5ce20010ba88452021536beb7bc23cfc6cbf6777856b88bb5af68b7b7e1c0e6f1f8b7629a9ed5889d8415b
║  44a108252a448288a6e0f571d6fbb3ffe2038e91e29a5dcfbb11c005de09d2d705d23f3cc6107d510dcb8c3a410400eda1b0134215df51c4b2a48c20adc16aea
║  49e0f924f1b734a9a996ba3f3dc863184a4965874720a702ec9c0c4aa6f81968730e0d07a97acad2ca6b5eb6e3bb06da46c353f2b91feb8d461db1ac0f250c40
║  db97fe5d074307594a63aaaf09db62a21fd3e15d367280249fa89fbdd4f5b0b32219dcebbdb451f9a66ddeacd2a62a71f0c0024ad0a5a04ab307698b666b7d04
║  e4c403359b273c4f1611e53b7835e1461ceb208c49058f870891344229795a50ee0163b51ea63e3e33841c6e7ca1026cffb22712af59b35547f79fdc74aab9de
║  a8773bac2ca9eea89e410138bf55e021eb12e7259fbe0987730320e75700d53011c833d740d9b5a2f105c2ebb33767c29d8e45dbf3c98d2266a7bb542f7663d1
║  f445a5f0068ab38f28efe362fe97d37e434b03557853f8b01f7bd7c66bcec4a56fa733bb37d19d2db7cb9df1dad05953be07258d60a682b535fad0c58d087531
║  dca66730d0f585b215f9a21015d05cdca52221a839a1d8790b414c5697c583d3571e11adc1d57a04f5ce3f7ab4c1ed215db4225dac9b322bd8909b5565bd011d
║  c1fb4766960e7b223481d91583ae95a97028ac2ff634fa31526d7b142830d5d983101e4bdf69c645e2df01dc018a966c0e43a09d68be961da64b9260e3480cb9
║  dfafb52dce0b57cc7c3241f75250637798e5e5f99b19671219f33dcb494d3e5650d58057019f58317b7eceb38252e99ffd3045fbf80e247bac5ecebf827376ba
║  f987a3020ce42664532e1e877053b8a99ac0d0cb174c2352c802fea229e539120b3c15ab0e3a5b34ee8c8d8a1537dd29ad5c673ecfe6a6f110a8dc31f9c58360
║  fe9c944169a1644c82030c54c1ddebdab609d96164b83e6bed3fe2f2c856c58964eec89c3ab3d2a413e925571f168237db4184b86e64d7feb94f974978d50527
║  f9c9bb0976278976ea2b5b768451911737f429046a23b0319fcf1b91dc69db6aeac35171a2d11b530af490ff5709ac38bb5900ff6f51a9e9a7e9066c943f9fcf
║  37ee58e239f60ae7008573dd31e3a83e00097e3ca54b88550fd54973a818e33dd7d27dda833457736457d295efd36b741c241718d587d0460659db3bc5a1df08
║  b4c8fe8060fc63bb7f207c1bb266c2c2dfa01b58c1f83b06b72027b10c478d2669754547e3239b47f9326cd46124e1e16782bae299b8dabae5f2e701e9e816de
║  54acc2c9387f357774b9b14af064264d7be7e9bf64dbd75d3e2bca7f812a9292a75fc8dbba0934bd8850d0416aeff174c70f05ce64bd6d9fea858f683ad7288e
║  5172b0f40ac374422760118e8983abdf6f0f232d8360d1584e41df85a9c9a2e3812663be66764a442384dfebbe4e9b9e91704af6f14f98d0cc6e00392d0de07a
║  606588dcc19b731be42a627e019127b42594f8c65e1f4c6130b7a15c9f14394639c90ad265ccbb5a663f49f6724665e41dcad7131aa1d0bac85d75cc6c235c0e
║  24419b375281116d95b604eb3a1fae03bce4962881db95cec191f8e80dd28aef6eddabe99a47882c3bb49d6f0696b1f17bb1ef5ba8964e2287bf32e2d0c40445
║  32faed6d248396496200042dc1fe409b7bd0bea86820c07da27380d1c565061e2c89e329bae4e770a05e5aee93d2423460300a62da2c878ccb0a9689f78ef68d
║  89e25c0b425b5eb7dff4ba3a8e4418befb47327066d1e2928e024b7a698d9181d08afc99e830fbf1cac77deff76933f88b92da830f3ad1537741cfe321019f80
║  bfe48acf95bb6c4c87370baa0745ebbb1e961bcc718c00419af7790c5a46bcb22d14dfaee158275b0079b82fe2041737eeaa1f73472b0d38b51e1df63212c256
║  433791f0d3d2f91e8f9679b8c7548c33fe709a88d3560c81bcdaa0646aac6963f439d940953740d7a03f297a5dc297dfbde180cdbda82d2b647bbb1e34445c54
║  481f9be47d00f8820dfc715efd46c00d57af6f0821d294e4f7e99d082d1522e07a59af0f47385a153850fa5c51f17c418e623ba10be9f34e08942bfbfd1b96e5
║  c7a1148e8ede6140a398f8c67be996c07bfd0708b4b3a9bc2c689692e02f8c42fca0dab3a3bd0defc7f70a4a69e40c75f5453e634f1bb54379ef13b24e1aac43
║  ca480754ea43706ff683d3ef56a25513f5f64e9972ba8ef759273a46c55688775914f0b31eacfb66b2260731a3d9048a10fdcf5e19abd09d79f2c96cbf619f83
║  a7d21a8c14830b6497d545e47418bdd74d5d1938c69e0ffaa7604d3016c516ffb519080b004456d8d1af6bfef98f40fc0ba5d9a4f0dc5f034abb654c839ed74c
║  e9b56484408bc294aa33ba584e9c59e86e70e62339cc644c1b15a6233d85357af75e618f726fd1c744c1f187b832536bb74dca39452315586d458b278b981c77
║  aaffa26f7dc01f842ae0aa0152c6d1c19393cd444d57ba1fd829ee3f20130d3ea35efb0d50e455b7595a203a59ecaf78aeb515a3f9c06f8c19b98a0deaa934ca
║  114e98b5f3319a38435e09f07ebd2f865256a7c3ee1545b44f90ed1cb7625b1145c9d206472cc5fd4fef8070ccb0675c5c4cc1c887a77d0fd87859f34adfdd24
║  36461df1b28073779305b77621960d97349c9a470aa27175c0c86af67ff51a138891bfdb9ed50070b21647c296e4cf3d188f53b385a85f8303e3e50cb8c79afb
║  be753bc7959b8aee52888de65001d7a62a907c0dd1592005c1e4c6ea2bbd32727250342d941bc140be7b5db202c32e96ffdd281c4048a532bf29ae7c6c6fcf01
║  bf044ae2b8db625b7acf769e3ca60c61249759c227b031fdeb02378cb97029dc0d19054c07bb6b67ca0b603a82552e08cb5ccd8c39eb65420ef5893a3ac6937f
║  0a6cffd7511c2a112e7c71f39b71a03f08a3a4e22f98880d7f3b70fa8282f223edec9a06b06d93647b6b415464c017f51a97b7ff8e6ca9d9e276d665f6c040c7
║  fb72fc31f3874b3e9f7b4cc98089ae5dea2dd99fbbee78d82ecaf0843c7f371f509458b428604080a1fb61a0c70314a7711d36371f8edf4376e61163b67059c6
║  aed5084d39a195115dc378790e10e25dde328754f7087bd5e97c32cf16142b5ab9acab9728b02267969106d6dd6511ef5977c2f77f4a4874314bac073ef86acf
║  5d94778ae570a398ebac3de37421f286e9305076f0c83b79e8e30daf3e1497ddc2269d1fa6e79063fd9516f329c809862087ed020a657e6d2d54349e0710e463
║  f4481f35005819c0e53bbbf9f1dc65706daa0184d8017a1cfe0b5435cb0bd0c3239b8d8ea52bbc6cad86e693b66501baf8a177f3c9503371d098764bf830ff9a
║  44e04e43aa6e1b3c7f7787b92fef29c7c16cc5c1c065b0c7052f8f3afd8787e22e4cab4cc960f8ba1b7e33d0bc68cf073640b3bf3ce1aeb85c401064ed0c8d13
║  b46822f4a832b29a8d90efba760191110492c223ab0932491d70531181db3c5a78c114c056257ba5cd7c35cbc5c16f54dde4880479a9922aaee2015df6311b85
║  576ed6af865d0ea7c48e408f216927e01d5b70fa1a8da275b91e1358b2e5e14b417da54103c5d4ec33c47dcc76504eb7c176737dd7e058cbe481d465d7861aed
║  c1496f991bc13412f51b19de2bec0492e50dd4f9273fe3b70659fddc0ed2ee2053dad57c0a5aecd82b88d6b7a9b13453af1b94beb0f4d0fc5f2b6935f1c39e40
║  9d5ce735bb3ce8ff9e33fc784d162a2b6ba5466443d5fdd0b499bbab2ded3e3aa352c9188cfb4d657f95b821309c235b265b63e82ae32c4313cbe4a3840317d7
║  3e449b2c7596f1f6112999b4fa1f5f6c9fbadef0134653546a75779cbced323b4c9d9ea3cfe3ecedfc546b94e0e2ea70869badbbd1d4f0fb0000000000000000
║  000000000000000000000003080d141e292f38
╚═══ 1 ═══╝
*/
