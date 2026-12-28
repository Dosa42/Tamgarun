/*
UAGL ─ types.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! UAGL type sizing, alignment, and struct layout — a faithful port of
//! `type_size`, `_type_size_align`, `_compute_struct_layout`, `_field_offset`,
//! `_field_type`, `_elem_log2`, `_struct_field_elem_stride`, and
//! `_global_array_elem_stride`.

use crate::tables::{GLOBAL_TABLE, STRUCT_LAYOUTS, STRUCT_TABLE};
use once_cell::sync::Lazy;
use regex::Regex;
use std::collections::HashMap;

static ARRAY_TYPE_RE: Lazy<Regex> =
    Lazy::new(|| Regex::new(r"^([A-Za-z_]\w*)\s*\[(\d+)\]$").unwrap());

fn primitive_size(ftype: &str) -> Option<i64> {
    Some(match ftype {
        "U8" | "UINT8" | "I8" | "INT8" | "BOOL" | "CHAR" => 1,
        "U16" | "UINT16" | "I16" | "INT16" => 2,
        "U32" | "UINT32" | "I32" | "INT32" | "S32" | "FLOAT" => 4,
        "U64" | "UINT64" | "I64" | "INT64" | "S64" => 8,
        "F64" | "DOUBLE" => 8,
        "GVector" => 32,
        _ => return None,
    })
}

/// Return (size_bytes, alignment_bytes) for a UAGL type, recursing into
/// nested struct fields when needed.
///
/// Faithfully preserves an upstream quirk: a struct *field* declared with a
/// pointer type (`@Foo`) has its leading `@` stripped here before the struct
/// lookup, so it is sized as an INLINE `Foo` rather than as an 8-byte
/// pointer. `type_size()` below guards local/parameter allocation against
/// this (it short-circuits to (8, 8) whenever the untouched type string
/// contains '@'), so in practice the effect is scoped to pointer-typed
/// struct *fields* specifically. See the port notes for detail — this is
/// preserved as-is rather than "fixed", since fixing it would be a
/// behavior change beyond a straight language port.
pub fn type_size_align(ftype: &str) -> (i64, i64) {
    let ftype = ftype.trim().trim_start_matches('@');
    if ftype == "PTR" {
        return (8, 8);
    }
    if let Some(caps) = ARRAY_TYPE_RE.captures(ftype) {
        let elem_t = &caps[1];
        let n: i64 = caps[2].parse().unwrap_or(0);
        let (elem_sz, elem_align) = type_size_align(elem_t);
        return (n * elem_sz, elem_align);
    }
    if let Some(sz) = primitive_size(ftype) {
        return (sz, if sz <= 8 { sz } else { 8 });
    }
    if STRUCT_TABLE.lock().unwrap().contains_key(ftype) {
        let (_, total) = compute_struct_layout(ftype);
        return (total, 8);
    }
    (8, 8)
}

/// Byte size of a UAGL type. Recurses into user structs via the layout
/// cache; empty/unsized arrays default to 8 (PTR). Mirrors `type_size`.
pub fn type_size(utype: &str) -> i64 {
    let sz = if utype.contains('@') {
        8
    } else {
        type_size_align(utype).0
    };
    if utype.trim() == "VOID" {
        return 0;
    }
    sz
}

/// Resolve struct field offsets + total size, with natural alignment per
/// field. Cached so repeated lookups don't re-walk the field list. Mirrors
/// `_compute_struct_layout`, including its self-referential-field
/// cache-preseeding trick: the partial layout is written back to the shared
/// cache after each field so a field whose type resolves back to this same
/// struct (a self-pointer) sees the fields declared before it instead of
/// recursing forever.
pub fn compute_struct_layout(struct_name: &str) -> (HashMap<String, i64>, i64) {
    if let Some(existing) = STRUCT_LAYOUTS.lock().unwrap().get(struct_name) {
        return existing.clone();
    }

    let fields: Vec<(String, String)> = STRUCT_TABLE
        .lock()
        .unwrap()
        .get(struct_name)
        .cloned()
        .unwrap_or_default();

    let mut layout: HashMap<String, i64> = HashMap::new();
    let mut offset: i64 = 0;
    let mut max_align: i64 = 1;

    STRUCT_LAYOUTS
        .lock()
        .unwrap()
        .insert(struct_name.to_string(), (layout.clone(), 0));

    for (fname, ftype) in &fields {
        let (sz, align) = type_size_align(ftype);
        if align > 1 {
            offset = (offset + align - 1) & !(align - 1);
        }
        layout.insert(fname.clone(), offset);
        offset += sz;
        if align > max_align {
            max_align = align;
        }
        // Refresh the shared partial view for any reentrant lookup
        // triggered by a later field's `type_size_align` call.
        STRUCT_LAYOUTS
            .lock()
            .unwrap()
            .insert(struct_name.to_string(), (layout.clone(), 0));
    }
    if max_align > 1 {
        offset = (offset + max_align - 1) & !(max_align - 1);
    }
    let result = (layout, offset);
    STRUCT_LAYOUTS
        .lock()
        .unwrap()
        .insert(struct_name.to_string(), result.clone());
    result
}

/// Byte offset of a field within a struct (after layout caching).
pub fn field_offset(struct_name: &str, field_name: &str) -> i64 {
    let sname = struct_name.trim_start_matches('@');
    let (layout, _) = compute_struct_layout(sname);
    *layout.get(field_name).unwrap_or(&0)
}

/// Declared type of a struct field, or "" if unknown.
pub fn field_type(struct_name: &str, field_name: &str) -> String {
    let sname = struct_name.trim_start_matches('@');
    STRUCT_TABLE
        .lock()
        .unwrap()
        .get(sname)
        .and_then(|fields| fields.iter().find(|(n, _)| n == field_name))
        .map(|(_, t)| t.clone())
        .unwrap_or_default()
}

/// log2(byte stride) for an element type. Falls through to struct sizes via
/// `STRUCT_TABLE` when `elem` names a user struct: returns log2 of the
/// struct size when it's a power of two. For non-power-of-two struct
/// sizes, returns 3 (8-byte).
pub fn elem_log2(elem: &str) -> i64 {
    match elem {
        "UINT8" | "U8" | "INT8" | "S8" | "BOOL" | "CHAR" => return 0,
        "UINT16" | "U16" | "INT16" | "S16" => return 1,
        "UINT32" | "U32" | "INT32" | "S32" | "FLOAT" => return 2,
        _ => {}
    }
    if STRUCT_TABLE.lock().unwrap().contains_key(elem) {
        let (_, total) = compute_struct_layout(elem);
        if total > 0 && (total & (total - 1)) == 0 {
            return total.trailing_zeros() as i64;
        }
    }
    3
}

/// Look up element type & log2 stride for a struct array field. Falls back
/// to `default_elem` when the lookup fails (unknown struct or field).
pub fn struct_field_elem_stride(
    struct_name: &str,
    field_name: &str,
    default_elem: &str,
) -> (String, i64) {
    let sname = struct_name.trim_start_matches('@');
    let ftype = STRUCT_TABLE
        .lock()
        .unwrap()
        .get(sname)
        .and_then(|fields| fields.iter().find(|(n, _)| n == field_name))
        .map(|(_, t)| t.clone());
    let elem = match &ftype {
        Some(t) if t.contains('[') => t[..t.find('[').unwrap()].to_string(),
        _ => default_elem.to_string(),
    };
    let log2 = elem_log2(&elem);
    (elem, log2)
}

/// Look up element type & log2 stride for a global array (or scalar).
/// Falls back to `default_elem` when the symbol isn't registered.
pub fn global_array_elem_stride(name: &str, default_elem: &str) -> (String, i64) {
    let elem = GLOBAL_TABLE
        .lock()
        .unwrap()
        .get(name)
        .cloned()
        .unwrap_or_else(|| default_elem.to_string());
    let log2 = elem_log2(&elem);
    (elem, log2)
}

/// Insert-or-update-in-place, matching Python `dict[key] = value` semantics
/// (re-assigning an existing key updates its value without moving its
/// position; a new key is appended). Used when populating `STRUCT_TABLE`'s
/// per-struct field list, since `_STRUCT_TABLE[cur_struct][name] = type` in
/// the original is a genuine dict assignment.
pub fn dict_set(v: &mut Vec<(String, String)>, key: String, value: String) {
    if let Some(entry) = v.iter_mut().find(|(k, _)| *k == key) {
        entry.1 = value;
    } else {
        v.push((key, value));
    }
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ types.rs ◇
║  kapsam ─ 7980 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  8c17eb097ea126d2c496af9c24425997c0d828451be4d98522a294cee1ff4d3fe2698759e66bb2acf56ce8950eaab01e1bb4813984c252856bed2f4e6849db0d
║
║  bcde64a17089d3dc3f2e3eeb5752649a735841099b384868fe848dff88ace2657a5355387d69ceddf6a942878c785445c5514254cd2c4aca03c8d112c040ab61
║  c8d5b3591d35f152da8781c820cc62a9bed9e6401eb949886cd28acaf97003f48595247a901799b1e3fe22ab42d22a5df7f0fbad6f067dd20df2598c7ce0728a
║  e293622ddd173ea99dacd8fd4d29fa38279351f4403aaa1547d9e644ea254f39ede2448ab7d02a20ce705e6e7579278f66d4dbda2f4c7b077ca1faeeae797493
║  9c5b95ff342de4c9742187bb2dad96076aea9913a0f5b81cdce54eb3d73d847e219c4f054b32510c57fe1dee563f3e1af0e79b3b38baaa9ae4a9de4101ea405b
║  18037baf004706dfb8608aec5b4191805492b324eba2a8e95a43a633989ee0027519c5a11787132f67d4ea6c21680820856906dfecb7ebb11b7aa2e6d1858a5e
║  0943b3160d25f0d18b40ce20a0a2376044a3f57c961599a4b8368f7a0b7bc2729be01fe9f5b7b61dc612367a530de0969aa5e800324ecb3adff280dfa9a36a3a
║  d6e24a300c57faedc2b8580d70278e161151087a26d7b5119058ed51f2e6091b400b0ee33d1bdebb324973f51b786182f60c9f4c2972f22613741f26433e492d
║  2e122ddd7466f16e47cf06edf3ea9d02a9dcd7ec9c85866d909c5b19e86e45ccd326dbb7a8a0b0f021822a15b2b1fe16edc57501dd033c7000acc2ef9f574c96
║  d880f8e6a0447ccc2cb48b7f0ed184b0b7e0d1e626f69dbd41b5694a87d9482e5b52978551af7cb848c7dab903dfe051efe2f63105becb5eb75e8ee75b3ad62f
║  e587aad1ddd9345b9934633b8a87357ab0fce0d8a8211520f9980cc45a89ee1ff13315d1c09e4a5a681e0105f1c16a03e40eef0619a495c026b19e261498f9dc
║  63e9c1d891b6a76ba9a2cf3cd79b8acf7ee5a119befcac019d97fce48e9e25c9a470a073e40f6711a49f0865a8e64128d71c66a12f331417bdaf1d3d9e3a55da
║  38dce93d56de893fb61723f5d0d59092da8dec7328ad5b77aa7ffb475ced1462b8b61ea18d0fe98d8cf2a4679cb04b7e3868d85af32f107d7c46a458e89d8ee4
║  ab86a8d7a41bff4b2568c567f1c8de605b8f3e224f43d4c3301c4f261340dff4e96b6d2d18b6700e34e1aa1b2b53a1137b06b3fbd3b0f41209233b056d32cb80
║  88152e66e535ec25194b298bd56a56427d9600504c497273cb8c461de43734627bc4289a0bd0162d1f7864b4eafb7de2a84e0fe5a675a604b373a60be513aa2f
║  dc430d93f1ddc64d5e7020785c181d9fe6ee1656b7d6967522c7b92c3d76c5299347a89251a3370bd45ea6f6c90113d9d96052418aac81c9e564ce056e978f77
║  f1054b25db90d430c3e29c81cc8e3623fa83e33eb1087854f57a28b63eafee73ad51f9c45853d1900e0245463b2ba24d04a6e7970647b74d7f84c6c9c7598fed
║  ccd4ee89b577fda7a44f684036a374e7a23c99328ac79f9cc0aef6425e3524cf416c86415a860ac8987b229b94656554098c146cd9e87fe349d9531762f359f7
║  811dcd9c53f6e4c3dd97888e35e70487bae35d091add3c342239f93dd4f107e586c58b048f35cf1b077eb50bc4748c143cf01c545e1aa6087619bf4e47eec686
║  a73e7f1fc67f7de9dcacf761defeb1d7c813fbe3a23e1017ccc14a58af8f527edbef47d56a59ac3247b7724e88a636885b96834dbb0976c4be4521faae65156d
║  5f78562c76cc0a1ce3176d1954d2dbec81c93a8b383ea3f360947bf6a43e73a902f2a990e52b6cb73f35dd468eb0858d1b6c657aabda4cb9268e3178fc6106b3
║  5a0da7c03880dfe4e2546dc40808252d3303290b4c2d3e09e73a67b4727c453e06685baf7b4ce7d7cdafdf256ada1f6d1205a97bec0722c07346e8210c73761a
║  97ebd63fdba594cd6f66a3258026e50ab9a40c8396f83489c17e9715c5e14370a340b817e3060749d8c387af28bc254bb2f9027f3e8b04afceb14ce4d68a6a31
║  d7e167fca8ce7e499b2c08af120cab150bc29295f7ef2266381f18f9042aafcc3728d1ee1b7af7cea4c2a419abd3bc75929fc1e4bd961fc9c24d1f1cc61f028c
║  c339e10ba64d0abd226949bfa85d3fab50b7badec227a70f008fb377745be5326e04b5b6fbbcda15cdeebfa3e217a7be93049ca113041042f6e91fe9efe268d4
║  f57610e4e0a5cddfdff220e5db27b4ab4a578a07252112b28255f8e42b9a62629376ef8512dd1ebda90ef66b362ea5d855873a581cc45002bbfc74128ff05d4c
║  affcbfafb3045c03d72a31d373da7dc3f952d8ea42862046e62f2d436efe14cf27be06df211d9e5914b7b2236e132673aca0ac1f8894538b336c6892e16031c6
║  9403e615294bf12943084a603ba4c607053d23f565f16f9473ecea8b22ccfbba94611418044550c604a5720fbed8b815e5f1e19be635687eb5e2c78738ebb0d2
║  126c854320a0cdf0dc58bc6642eea9fc83fdb58c25cfbc32855a925bc71bd4d5eb08dc61148303670afabe074613ac51c11572f3460b35273e461f145fb5c898
║  a244bf52e8b5c6da744507cc2d6343cd612c99528039e67f912b2579eb0db9419423b03befd3b0fe45d9164cbb602e90ac6f94afc1d040da3e8d7bd759dda849
║  30742d1a3812874f51006351a2c4db9950d3303569b0ca2b081773250caf6f9977af4e58d9a7adc4762ed7ac1ca6de12e1dad96ee3b33be2a75b1e6bfdc5b869
║  51a9c9bfdcb321b3518c744e30c25f1981f3287f72f5906b1d89bfb51566e559d976ad679b3131458b5044bbce077f290991b65d09c0adde9cb9c5b6f3659fae
║  115f319dedc4b2b5720bfe28fab998c038c9787d483f1750edfb68dc5833c853932f353f2020d3293a59b18e023ec0ad6a302be9ee3bda3e9bceed663a914e11
║  6328d3141a0abc7edacc0a6df993d5817dc3e4cd554fec2ed3107c6a704c707c39ec80a59cd1affc87979bd3cb9c2e4587f778ad60c48cbb18fff33d275c9671
║  3da36086b9aa58938e3d59cdc1e75d8090264130bb03afc3faf5b9b8ff6b34adc0bd54ec97e1753cef1497a7af91dc0feed26911a7eecbbc57e128bf87fee7ba
║  b691d4bbb99ce935ce88db2fff7f277494296b689da118a4ae5cf641605429198166dc374e7ca953bf55e40bfdfa4c37872f3e760d7e92f3b950593618abbd06
║  264f2e9d61bebfffb87ab1adf492af5e31ccbd57de21e2a29d012523a8b42cd13b999edb6d4ba5ac850d843027bdb2f0f64325f7d61f3eb5c00d59b5975eedaf
║  6a7ffd89da9d41b8386070aca5ebc56f619ee4cabf16d504cadd43af5c282ffc00c88868ce2ccf2b6183d4d62e5486795a87d239b2536125bb430646e244e02a
║  66356f4f14503a05d890995bc940928f2fce4771ad1efe5c3ba4b21f75c90a94580b72c23c91ea211a318d70544711b45b49bfebbb469b8324882965a957087e
║  7215e578d678aa26f757833b48a1e9503c93a416e3db4883b1aca97da7b95825e1a0408be85ea087cfb00e7f962ae2e37233921a178904170804f9b93afe9f68
║  0676bf2b1328cb34bf25d77ad5931dd9200a57984897a229b4b3a659d0dc41fe85e5d2a1b076cc146fd041b0f32986799804a87b9f60626d9183e36b9379fd48
║  47e13ed38c8014bdfebe18c7374ab6d4deb43d26343425758e41c56bdbf9fe2f7d93ca6808d0ec28b35b84970940b6326017a9a8d74d579e0fac85d4d4741ebc
║  0f38856e85435411eeb8fe7cadd2842858c7aa5b04fc1ae77450d9facde1bfa4ce287caa5dc0c2853696310cd87bb6fdfc2e5440e9a8ced4c4196ecb3ee4e41f
║  a9e260501c49c28222ee892fdf45a31c13ea1469ec5d8f990d3fee312dadab2f56e207cc0690c5b65ba51608727f26076ca249a40526e327ec6dfb8444dbab46
║  f9326b8bb539c6f60971b3cb6279f4970bf037dffdc6f38f3836db76f4c9499c6d36555a43a227cf9db80cbe7fd03b72d3b85d4ddaa4b16f65f8c5094d5dd4de
║  2ffa08aa24377460c3a87c8d89a9034a704cccb295cd39ee1716add758f4d3b94f12ec024b59f96a166ea5a87059b78b573a0d2d85b57334454d9cb1ce88b2ab
║  42ca930456d5f50cd3d4e64efc4391a6300d5211ff10b8329896492dba38c6d6975365b144ca7354863b07cbae0664d8172660d24cf1213aa43d36afc275b9fb
║  239d485b6df9ed366d4fe88b37873af5d6ef83c5b71a463cbe2d2d5d467f806fc591a0f9a424ad6ff7fd3682f2924dd9cb8e1dc3db569d42a55080d18827980a
║  c6f9f15cd76d63b0c451e962e2a3ca0a49a1250eeff416e0be5078d5f6aeb901b583a225752f0dc145af9b6f5a5ecb21ca9ee671671e6c65978f9114e220edfb
║  3b54f776f8823e382e9909c49e7cb5abdc643b12e09c93734397defa00e02c7ea676a5baf750586b27572a1109ed4fc408985b808bf9c9fb7585a789dc7aefe7
║  d65632af3def6f5a40e180c6c9ecfb12b00c4e8aefe0b3a118ba733cbf03c51d50b7624f07c4f264659cf33598d99d6de8540c450b79121d0d52f2e500c7c0e4
║  6c4da867c4dd1692bab6115039545cb972f1f2dd3a71db57aae924e68fb7b42050617a47204a9ba14d141f180677032b154d2a2fc7a52b8863784101eea09ec5
║  230559bc65e1e1bbc274d7976a14a6dcbd9b315cba8990cf2b5f49eeede49f078b47d4ff80848e429ae1cfad42e5fcd707e24daac48d6e53f6db005d9c6f3a80
║  96d8771f6eec76d569e707224798ca6663c8a6821e2645ef78e852457ac106c8af785cfd68fd04460cc4c373b7ea4c955396072678911f6bca5aabb611ae461f
║  242d5cf27f82a38cc4284d56fb4ca485d02d461d76aac4e05903a1e765311ba71e57a9ba1f48a0d841b23ec3a4dcb7084b3218022da05a23435d1c6e6c247ac3
║  4ed001770d528be5bc9572098618825c65817ef01b01536151c53f215077da8b30eba8aef6d381240e23807f0798a1ed053b358cdcbe971081c77e0cf1f81332
║  756cc773117fe06c8bfe45092062c4ea629150363e5a0d97eb6b8d0255b4fc1b7888dc839c98971231b80b371220b918918c13dde9389644a7c57d6d80420daa
║  21e652715c1a413e78c3db5e0415b494f22647d75784e97f10d7dffdd613fefb0614922051cd89b0597a8bda4a84eda03c17cdab8daeb4362ead83e66ed85d29
║  6df7c11d5ab38e1ebb4483774970e0b3fb87b6ae405a6996b3c3f6a8af04d02132b9e213f9e3c567e12cd0b32a8f40f8694bff75dbaaa68ed356f4ef7be5621a
║  49f0bab3c4a77eb962b9a8f7b9b6175e14d6b4e1c47b9083e26ed8882c17b66a873f81eacffde89b314ad97d4f0d560690e06dd4848ca38871e3f56e51a8ac85
║  3f2917a780ec9cdf076a1fffde9ce6b386d55086711e889a344093288d0b7194fa7398d3bb497b5c7f37091d2af5b4c0cfe973e803488b4909e002a226a49687
║  0a797f8d01b86cb1c5e17a3c9f368411f259637d98c95a7b88da35f2f2bf92dde33ca9cfa6cd0aa93f57da8cb31a4cf7917442cbe387aeea275ec79cff26d976
║  0ad6f3e0e28013ba2c05fd9b33ddd0c9067e8225d75dbb7a479c02b1a425ff83cdec41660313aca4e9f8b16d2103539e7fc3dd490747e8b84a5f7c3c25871acc
║  f68852c16428246aded40d0d32a8220bc2bac6c626b31225d707f4bdb64d33f510ade0da23fed009872eff696cb132791192c01347b800bef5232e84f4a0487b
║  cc51b34236be2c1cfe9c0e8d5f50b73fef3be6be7b2a369088d11d92e68ca32284c5d4f39af44609f1c8454a47c779ad5d95ddf56d570879838cb75525949341
║  911de9b47dab52056f3163ec94c40a5496e5570e492ebd368128ffc5ee44efe32cfe73ea892214739e7eaa51663ab9e447fc7bc186d8d762099070759a5708b2
║  731fb1f0bb7d35fe65bc5cdc34acc51655f72b3ec6fc2ff1a7018fb5ca4f4d9a7a8c37f9074811a2135cb4d95033bf74ebdba38625577b519694bb1a9aeca4af
║  09502172a7363bb07fb4318778d01b453223e37cbf410ced40c5cea2c5046c90847744c4acf2a4fa838445e5d2d7eb6fee9e7edb55feaa56864d61d8b5c28e9a
║  7fb55f9980ed23a1c7730bc7c256d56a9b09b31528c7e1edd70564b02293085bc154a39d8ba207305dca235e322fa1374d4073363467c727109b9ff5037c2e23
║  8408dc9749cbae70defcad0db899a331d51b442f1b8ba9e4e2a1fba2d5dec77c01429ecd93bf0ffed59683810e6addeae4d0513e6c1f403593b13382427946d1
║  8d65115e6f2cf0d64ff511ef072ead60f9dd3d6c5b589c6844d4c55a651da2acd17615e09e02dcc77d0e11fa5bed128cad8bc9c9e6f39657edf551c3fe9f3973
║  269fa713cec44c76fb7abcea1a4a3e00ffabcde942caaff624c33428a8cbc5c33a1470f858a4989d5c49187cd0baa0e0e6164ab1805b2e11479edf1f1eb1a1ad
║  17344e5b98ccd74c515d9aa7ceef5a5c7284878cf5f91b457478959eadb6fb06187f094c58767f931f267da0f011518da4a8acafbc0000000000000000000000
║  0000000000000000000000070e161f22282d35
╚═══ 1 ═══╝
*/
