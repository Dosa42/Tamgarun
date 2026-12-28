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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  2bb6c2d6998f2d1fae116c1bab700c28966cb31410313e341b09aac4a6cd679805b79c8761f4c620a0dca8bc3c27b4603d0cd0bbd7f259b3ae62b2e58e658e08
║
║  247944531bd2b229356c0513c102cf09dc298fa03fe83b8b00473ddc80d15552e17fdff60c767649a5059f579f513b5968dabfdabb1945581e8772d7dab727ce
║  2b7d635b792215f444cbe3735c16a8d7d6137fbbd57e67f3ec516acf2f063051b5678390d1982af5507534bb7040fcc741ec13b8b07716ce9fcf13ab9e38c453
║  4ab342b7afb5268499e4d32ddb4cc190a74858f2f8fef9da70440ef36f24d90d014e4a9df1a773d4a8597a992a8e1a209802a6852557eb640460a0cca184a3b5
║  4676488cb0d90a7b44aa8fdf581001aaa70f802c04ad9ef76531389342c7a0e763c7a27f143cb97566a73932d31cad96f55c07e96944746fd42eee1b09113700
║  4e8f7ed871114fe06e99a972d5c44b9db0a07f48e318b86785a3339bacf0c3ab946f08ee8ce977e9c11b18b0f5879af1d39e352e6cae563c285e459b9c47eb0e
║  6ca7c54e68dd2251623e48a0f50ed0e069f758df2abb2b4ef08e7ce58e129277ed0be768bf1bffc549fae9a03818fd7ccdcc90d2861cf4a8b66f40032498afdb
║  213de73725b078221a00dccdd75be85145618fb53563279576fcac3e1302687045e12f93ed365c2bda522c4b303d06ebfa6ce508d032f42a335edc2edb854a1b
║  94d76ec2dabe096c3c7d883a64b988eca490b28974f679dac505520b2edba385aae821478cd16ba88b1eaff0d9ca3460bfa964e08bca06ccd299f4415d5ddfeb
║  fcfd6cb3e4825547ca5ccac01b5221df69a69f6505f37f3d202c7320487ec0a22cf6903e7056bf7ed0a31e30518d53d29c83e3c04200d21ae784ff481acc2e55
║  a1bcc25971f42f65febfebf25db4a7b7381d8f78b1829a19537e0e87ad6e4acba2222c0976b872984832619bdd8b3d40e90eea79c900a3848dc177390376401c
║  20e119c5171907f504fb2308f5687e1cfbabffa4d77e5d0c5cdc92d8959c2f430d47605c755a3add3cf7910c42bdf4d72383d9575c3f1971e67095bae0975bfc
║  fb0a37b54f6bad262f933ae2cb9d2bc2dfb6c33a90141d941146b10ab5e9c7ca23655d48d4616c4af72508c9d7693fced28f49b7f5bd804150b23e7232d90512
║  90c8432aa7efc3fcc8c732f5a26aeba4dc73fe7338f0ae9bcb4c1b8f7bd0e735f57b9e31ced15ba756a8bdf17710a2273473fd865f304c603139280aa54ab466
║  7942438fbc4c313462d2d27387cf706423f1bff00faf19b67876329816d8e377409517cee99854c89d0d6e8a6f59274dab72e4a66097f30f7f236f7722e90bd0
║  96a8eb31fcea3f3e7171b56e24d8abab0712a5488ff9f2658be42b5c9af6bb55df9323387fb5279a14e9875d0acbca6f874d39d02bb0d91c6493b4136c3480af
║  531470dedb8a38d5cc03ccc8fe15e5879a5c79ee7ef66ce2757b4fa8ef8bbbbcf25222a0f6084c4740b01a0bb9b6a7eb87d00ad3422305f3b71beae9b63d996f
║  05197b9e87d0ee5c5e116bb621f18006c4cab17b0f63f0ae4f28acc9749682e5ec0be4461e8c01d3bf7b41cf252b4e107921ac239721926c0cc36333bc91973b
║  04c851dd66494fe0facca879cdb58b0cc256859d625e69945e2a5d58e595fa0a0c9a0ea4d3520a5f401cccef6199a25ce8ced92f9e4433dfe67d0febd858c2ac
║  00d4b66b10295c49fd3de612abc291dbc2b459a49f7f52ef076a1ab6abf5c94b2ad851f7e851b563e55a4ab59454f103899efb657d2780eeb0dce2fb902f3ec1
║  3b1c35917d01c2e8305c6c73c2d8490eea6b7b2a10fa640d0736a8aeb834f68af54c52c9c9a4bb75d88f901ed7d26dd21630b0ed23d6d0860d9d4b5593d6ea78
║  7c3389c18f87af2503013bb4125fe614b3eb471bee59b813fea1ca892517c43e03298cd9b61cc567666d45fa2ecb2ab33bb73c076551c6aaa79d1e47c240f140
║  b73edadd44bc14cf022b6b91fb127181fb91671fe80a1d5a395b8006b04ed502a1e4964afab491ebadbe686c8ead120c3b494c468fd0c763a9732dd044a03259
║  8625d1fe9c1a7bdbd1def90428768a3b248da7a11abcc1cc810adfc9052247c118e4da69e99afe9212e8cd379b767da88a6628df4f5ebf44117b5a4ccd39fb1d
║  83d21d5ba1ed4a71da696a83eedaece4cd3dba17d05918682c3709cdfbe80b5c2de58ca889a6a8ffa49c8286cb993731c40d4b322c86472ef7801e21840782da
║  6ced74412246dcfed0efb3ff1a2a4d43d8763cd89907937a230eb7f6b26639c3bb8054b689f35b0981a9027dc5cb147e3b000c8bc6e987e581b774893245dc10
║  426492be2f82afcc5766def1a87afd0912bb14daeb13180a8e649268f439db379f19d25a62469e3e5b05c86047dfcc77efb4e2d631516ca0edc569c23e24a47c
║  ef32d09676a907666b85792ca26382f21076e96114d2ddb4ff57155b9aea160e2a8150c5642613613c49a706fb51425964991980911aacc1725db1c1487dc739
║  5a73b1663878817b291d67f6f8a2bb47e518559ad663bb63fbdb10dc2898caeff876e65131e61ff42bb441d98389f36eb5d684f33f54e03df6f62e00be52142c
║  8b8cb90df4a558d13ce8f438ed6bc41dd955fc6fe78c323769305080bd3e1c4734d6382581b29298984b31f1513d5b8e972f9ad69eab91008e34e812cd042451
║  afeaf452366eacd998d0780b47dde373240c4d29a57e146eb65e937ed773bdf9636aced29fd6911003e79eae574c2ad110c1a817e8054563da524b69196c310b
║  107e9ead3bfaf6e7d37b1e737eb5f89c8fa011469d90c30209f521c7bc320c31e6455e9ac9f751abdcffda8b1eecfb41446fdbc5605286e81a67886a0e344f56
║  74be40efc5b31c78f671fec38303cab86bf2b0d28451ead330face710eadeef4997796136c8bd54336934ac4c57362722da5e1632b588310271cf630334cf2ae
║  ee0bea9d4176d0bafcd15dd77979b54c6445484f61bd21afc80905a93073bf28613754d35a9a99d8f97aa411d916a4c993689284f632e41af6e19fc5290f40fd
║  45ed076b0e37525a7e9d754ce603f09cbd171481d816a1b05277f5dd370d3af0f4014c351a6561c4cdb48c4da55cf4362e4bccd4cf0405c494308928cbd57889
║  d43bece0d29631fcc4ae63d0c3bbe3bad35fd6ac67d9d31c08e3d87022b27be2f1ceaf9da664079a3a6e5af3a5703b8d34fa8e5224c4a9ee2095eb18c593d6e9
║  96e4d1bb64f425b38bdf8fc05cf5424b7f8b07882704f50ce6170c0a9ee9e7e0b765441a4d35f3fa9c58ac472534330aaca54ba3a078aedfc2643d3a40a71933
║  ac0e2da4a07470c13e12e7f1cb46728b35390615637fa8951d8eaeb26ba9eadd7427981bbdd81c25b33a5704823827539056375fb4ee4b81f4d3782fe91c107d
║  d84b1dc3f0a3bf5f7657d6047a48f263689cfc99b0ba330755bce56baab3f36403199f1e223b9acaea7d1d23028eb45a69d1d2d6de32540e554af59705dc4038
║  7bd4a87c0ea1eb2306c533f9db0717e62c783166a2bb0302c2f6673557bc08cfd7a2623988c76037a1ffdb71e5164b8216f3bd59ea1fb103d36d7cfba7b5c014
║  d2c8b562214e2ff731077a7585f36bd026563f6032f14a125da9444b3029b7545ad5f9404ad0d13eb0d7a3bf5a92c456cb66fab91c966d0d802be3e52852d900
║  ba017601fe17f8b2738433889992245b1707c7d2ce15d5757e2764185042bc08f462ea0d9a08690237165e01dab6fa4312de39398b8c118619adbc21231a180f
║  7556675f7944ec3008b504f3c87f2418a1d76d1d834bbb7354459b458846404f59750169e8869ebc24597ca5bd197048b06c3e5443197dd1c52492fe49da18b1
║  fe4c9f6ac47b6d617a8cc901aae884bc7f56abae833940278c9cd27d21e8adf0373931368413db941a0c0f8854507e4039e552d8d8498f76d764cd61ffdf3a8f
║  20f36fe1159d6f1a8399634e018e1a7c3562cb73f8b7bc957f96b7eaab642852f78bf19ef79b1046da90f6fccf192e16fc3a990d90e3439280863f914ed05810
║  b2ea19124dfc604e49836605be5334ebf7c09e8a98982364609f4d994c958bfe4117092e591b51a57392eaaa6addd64d1a4875786701897f7dffce8b1ae9a1bb
║  5841a3e0f6fc841bb2d5365feaf22dd637db88919716bdffe49ddb9c144b49998a6d6e0e44d8ea032ff4d3d355cabfcad007ee7c691ca6de6048aa3d0ccdbf17
║  5abbb4bb440d10aa71a5daedb5beb2c1d3fbb3bca29bfcb540454611bf596661ea65367f2dd1dc244b5d3a15440b3bffa31820f676583ebc8486598865fd77e1
║  b01b7d5aa762e48252e0bfda41b1a33dc91a1dea1c070df723853b69070551820511972ebf432580d3c5427457343a30022b20f1ddf418cb9eb1a58dc3e61537
║  256a8fb3a34ea835229c6fca97f336b61f0bab986c4ecfd093df61b277e249b2bce5bc2cf024f51848adedd6716c562888e27a1337909dfb5f1414ce82829db0
║  df36ecda1f338ff0134820391da5f4eb91120a49cbbb829bf1e69a92ed61013a1ab290e885d7bdd1df35a07a09436d48b9f94e40d8d79bb95a5b7da568d25c3d
║  df8dd0743a5063b256efeb57fd9c30d2979fc61701fd9471c7b8d7a3400b10b7bf775865535c1f52562e22a2cbc2ecff4ea8d2100f691bea6bd55ccb566b1a81
║  bcd7f6e7d5138fe5dbdb0735153743e2590a5c824c696d31dfcb0fd9b5ca7ee85f0a1632598ed6880bb07bb91568bac5e2f22567c57559008969f9f6ff4ffa8c
║  65661d176d760cbd5133990b6d2e96bd8a83239edc7339b160ab289a45b8144a5b557e296d065d89463d414836cee0138d0c818315d7790cb8ff5a80425e0e75
║  708ebeb4392e611cdddb42799e93d8c5589121f9ebcd3cfd80b8d8886f78316acc187a582f64afc3dcf0912bbad4ffd3a35bc828414957696f5138e52b7899a5
║  73c406ab154cb62b7cba0fa52753beac4236151d34e973f97b59168799ba1bd6327ad0e81c01706c5a95da63f1993e3d2aaa50b7478ac71a20d8c92a3d807958
║  fd978b901d39593710622f8646ecffdad0da7f299ecc298bb02bccd774478ccfb93acdf2b541cf8c9febbee4db4ff7ab30ab3c2ae4ce35e8635e569238a3f0e4
║  f77c07cff799f263c09beb0ff63d1fb767addd330628adbde0904fb7aec04e2d1eed34c635e6f38b6c59ec5de5a51eba4b6779a137cf1771223566d45ec0e9f2
║  db65a77b54d43639eb018e866439bc24c2429b982d8806a3d9f95c8078989b8f052f224caca6d7cff233d7259703a81d54744aff2746b6222dea23e7b7bf1dad
║  57df738fe3f5625a4c09f490613f29cf8cedeca1dc9998621d2d1ca46274de125b49adb6e74e3e4851f8981a26bf7d0c141d9504c6832ee2ecec97a357b75122
║  166587a2ff307dbd3b59c780794d16225494e3453cd91308de274a40fe6c4ea307dbd8d750e9897320f400a6f2ba8fd3ba5473fbbbf413eef69a2ea1cedf8a7b
║  64b156b4fb20dcfdd1fd5cbc56e1a8e64ada0188af0c4420022ebde1fb4d758b180a59d197338fa1f5b9be489c32136de994304e6e204afbdf81e8a5cd966934
║  5197ffa20284dd2d89526555b8aa66ca3364863ef9cffdc3b60ad103c9c00b0c6444017c85049799f1e7ab6282392602c41565d18503e6e8a1d56c0d0b6dc0aa
║  c5fe6d15ad19c0f8380ba7fe9919e95750bc942d073247ef37f0bed580124d0382e45457a5c3734ffa7273258a5f063ab055e2537e9c922c51ca4d2096ce1dd8
║  dc6eb3b08ba1a538419afb86c250bda27e77c43220bffdc287125b4fda0b55cc9b9dcda6282600fad169a26aa137fbdd096d1110870bf62cfb848335bffeb212
║  ed8151d65646c2e801c1b23a3669acebd30dd139f9f35c3fba000acad6a7d2890a61bbacd19fd5457191a634df907bc1c373e06d41d508688c75a5f0b4e5fcb7
║  ad287fcf9ea1a7feb850784fb10472a55904296de8c65ea19c0a9c5ee3b9bfe07395fccff464be1be2e2217cbda0178a6c67dbae020d7d36df94ae3f75be0e33
║  aaebf5ce0849ea1fc818843386b786079b5ce89b8db96370a8572e84604352a78d336ef53fff00c2ddd49c46b7674eb6fb71b48130d6aaba202f10cb0f63b87f
║  32ba13b074eb1a7d7b230ec2e380dfb24e42f672c6fa09a30f9438125443d48de83b02ba2b53a0b0f8e54ff371bba473d1222b97a26f5a708fa18b067c182836
║  99e304b9f90bed055247ffafad2dc0dc954c21aa13bc48a2c09a4c018b197c0dfc01db12d90a4a23dc98dc0a6b0ade8a704433b1e2c005d7165b93dbfc8647af
║  13cf8a696b25f8e4e32ae6dd3d3859be2e70a451a9a3dadf6daddc7f818b5325b38d3d2423f5ad863b8378ec134c623582ef4431fde9989d01f6ea79177d6193
║  71bf60084ac7c1dc0c67cdebc2303832a2c5083e69a48d65facf8133bd577322a5402594105810fee441507882dcb939ccdb04c763e81395c98295da8b515d7a
║  0f5c8b96acbbf75c63898babd8eaf632485777c20f58658993b6f409132fabade107a0adb5b6d6e53dccd0eef4fa26283b4460739eade8eb0000000000000000
║  0000000000000000000000070f141b21282e38
╚═══ 1 ═══╝
*/
