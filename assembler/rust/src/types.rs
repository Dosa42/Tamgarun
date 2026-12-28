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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0d1019c0b48e5eec8fd12ef9ba56cc59ee5f69ae1ba83af21065e8059211d15746932c5d64f551205642b67d218ba54ae1a5c3614dfa5575be729c527dc9cc0e
║
║  dfd950598508116e2350932f5819d804e5979f82e6ff72b819e6c2b1dc6f0806742d10ebd05fac4570b0a27486fc944b93f36c4f3fde10124a920d7ad02c41fd
║  7d4813e52413730ce7914719c0806abaf4f6d3c79903fdf8f62d5d1e0e9133ea697435c9cde7a03c0051c8e8835070c8c3652c31fa30d976330ef9d0a799ecf0
║  7cdb7ecbae950595b462148989e1cedd736464f01acb676ba64482f9434c36264046e822b20585c73244de01dfe51de7c2b2b69cbd9da56aa4bf2b7ad77528f8
║  cad68e1486afa59b33b5a3f348f68c11015477ee3b7ac3d74d9bb6550fbb92b547b8d48dd8a6735beb6d774d6202ae86fb97b3ece0724090a077f679d87cd6a2
║  050c8dc5cbad07c297da6a82999142ea0fdd4e090a6ac9cba5787c4a2e79096d8027a0baf65678939569f3b3b1f8a144f727fc4d8f117524fe43bb2408bb3202
║  fff61137a244e77e6b0911fc4d0c616a0ca56db8f9753aba48911c69d5b4cc341336cbdb856d39afd1273a35d68fa32faf0780746d560dd9059b40db4b742d6c
║  e4da49e3bc3e278dcbd322d395edc1fdd2e1452215a2d42813eb7d3001b5c03b02b28b275caf2d4a615370e6021f5ddb863a149a3d5344842ae18a4c3895a3d9
║  492fd67ea43ca71998745822e96581c1e2b55900415ad5df6d196b5312ac1f00d2726cb94524cfb6e9d5306bf3adbd9420bd3284d81d607cf9159c69a4d4eb3a
║  5f348630c981d5e996c3683a4bfe7f6fda431b1074bee6f1a20def017104d8c689b83a5c7f69341aebde8a8ca21ecf7792f4d75ab2a2a60e8725404d37ccc5f3
║  c7db3820e1ab5913d981a829efaaa73653484710e57a14922e2a5f813d738305169c3288a2419d4866ba761b8eaa6b811474ebd15b938c8a23e4ac022b0479a6
║  4edc9d5012accdcb100d13549d4c203b9a43c7bf34e714aff58ac603c5ab1447b546010e39761ea7b914a8d7281288939aca9a8a8d30d5977ada0a9b06c85cfe
║  d42c817c273a0ac5c9b296ea6acc3d00129f93ea56ce36f29d861b562f4aeddc5964421662d8d979e1797d8a5804cd008a526ee18c6b8b9ee3c1b4ec744e00c6
║  7aa40d1fa78abcb38fdc53e832662bcf821aa7334cc133f802d9003b080b10218221068393999662f3086f591f051da974cf3e6c3dfb5c9ed326a1f9887abffd
║  2fd66d8b4da0dbb7163eae26c7619dc8f1f775ed5403ddb50eb50a62077d990c8e47fc1b8cf9bc181c0de44d1fd210665c57915ad79fa23a222502c4b7280b75
║  f9fcb95e7137f96b08ec10a3a10346f524d8041f835de25fca59c6a56564a7eb5ec5a22c6dc5bedbfb8e6f3bfee960005f578b47ff2a6bd484d0b40eda237344
║  c99f4373d9ed1f5c5568140583549c50f4217b55586488abae8d7ad52b659a2966d3416abb58f0f7590ab4ea4fc90ae3a644db64482a6cd5529f7258e1692e7f
║  fad4401ac289ea95aa68b0c53723b4ee9ca2cc692454f7ca0f55bea51548bc51d5ffca6c1f8a4e9c4c81d31a02047bac9707dff59ab9fe60cccee04ac946674d
║  45bd927e1aa7c8847c5a4cf9b5ef8aaba79f37dff09d92cca04922a2a500b70017b403f3676bce4765ad7948f24452155e474b07be6b7606d11f7e603526bca9
║  1c3f2a0847fee9e514e4085ca3a3a683cc1c0f0892ce943dc75b0de387749d6d77f28afde0fbb5542e6d4a8041278b40504d43a8f181be971fbca39b6ace1321
║  95816ff924c3235ffbf17652f76ea3c42f1c7cc79682869b3160403c017cee3e9b2f0732610c9718009ba4c08470e18cd50518a9ae5df9fa1ef002079a97d06e
║  6c949a26e3cfcde7b46993e1d4e43bb2a58e033909d6a9c9a285b19da02b682db4863071c2b2a107f1f461654efc16edfb3ff0ea4cf15c746ad2da9558468adc
║  65ada564e99c69de29dd9668b1e5a8c9dc61e0b378bb886531dc4e8e75a012d74f9336ab4cc612a2a214b955abeaf71855b93d7c55b51a1eba3d21ed1bba2c7d
║  581749439a66637c27d34263d445c20033efeea071bb58d166c2f0ebe89eb06b5effc3de3ec0a35008967cd68f6a7693ceb2dc1a08d2df58553a3d54e02d6eae
║  9970fdcde25329f7f1a528b325b507e862f79d0d96cee8e0400fe6dc4280ade20f79579cfd578dca01f47d707e78843c63b482c780e2c4ea0a0834cf4fb26ca4
║  f7f0ffaf224bd9a105fb77dc943f9eab91933ad37caddd913d1155d2e558218b7f53ec6a471de648295439ba7b25f0e3fa10c4cd5e0b97e8344228a3d5686298
║  8fc0a56fbb9bf7e9714460a65be5de06678df3582ec3ae51f1ebd582cdd645c89ec3df733a09587318928c6978ee1a723da9ab8d2fd0411ed740ee377eef9e3b
║  b71542842bb8838e7e566827df4ef30a4059b246264bf0873bb17ad209de816fd9618a43a51c9c5fc3b457c69736ba655a0d7d6db2126f0d779af0059d53f18c
║  ffaba9068952d1d36d0a654f3bba139fbaf43b103594dd1cd97958e5716bfdda1ba94ba583f4051dc7467eea9c4defb65f8cff9221ea58493193dc5d4eacd69b
║  cf29657ed964692fe21834a86fdde74fd61e3560c22537a3e9ec1ab89452651c6ffb5bac3460ea61dde3de6600b893cc206a86bf62e6974f0359f9b95c52abe2
║  520f713122f579f431dc6f6ea540f2ecc2c9d0f14873c2ae676402dc4932de445e598eaab936b26adeaa898382d492571d5f08e5c0ffe7b0e21d96656dac3d58
║  02b5444532bd1a4c7a4228760f4730e6af711c313df5a8321741ba8f6062769fcfc124e69f3243729ec6ac1869e6b4c50f6b060f1087013222b6fe9d69f260b6
║  2639daf152ff7cd74a33f742a49539e0244314ee9d22373eb0bb6c7ed491c99e0883f3b2f4291d2745f97238ca6c640026d9b1f0e5f7b209973343a8aba17299
║  7ab0a531da1b16ae64345dc3804c0d653f5732aa7cb28e8a7229a4b8fc8bcdf21b27401c3b35ad97e4bbef4faf4889592e8aebecd2999f7347660620a738e3af
║  71cda54e34121ee141845bd5197e51991bb464accb04f19933a29c724ac459a8bf42f01a23075ab72a62f42eb4f7859e7cb4e95b854e5b4a98165a6ace136df4
║  dc0a25b2353c0b9f8d0d8f99f40ad92bd02d3a15d0d09f46008b935153f1f5f794a88bfc289163aeb77cc01d3907b178df47f1510003b07687c079d6583e39ef
║  007907fbe2bf08fb7cfc233d1de2aa368352e1f6c9c9f732fe68972610a672e58a8d22530918ec42939bf1152e3dc8c56291fbdd6e44d80bfd386bbeb817491a
║  5daba2ff89c62d7d793b57cbcac0370caa3bd385684feddb8dbc628fe1a1f88081bc6fe360746b92110f37e588fd4bf6b6fe222064ed33a858dd5b23c9856ab7
║  a3f162c8ab333733e78fc4b84c95302d1cd8a40dae3201702e5a60d79d78c300ec1c763026e3b550975427a7c3ec94aa06b26a19c50390dbea90b678f9690a76
║  72f49e37d6607bddb026ba8b03a7c60480d1b31dc97425f44bf445bb86fdcc721542a2597371c2364e91a12cdf9b85f317a4d8c1b2b66c670569671d2b03262b
║  8df5cea6a47e83545a45940dd817af0b76dc757878e1f2732f3d845c7126831ded46b645bb8cf6b71e50b9999d4ad43584cb4db73bb857dfb6b384483db31a81
║  20fb26860fe93277295b094013cbd55fcc891f35c6e34dddec1d8b0915905329e160b8ec3c0d68f230c1e2b9b058381012629b37061f291af86b115a527319f8
║  4ebcc9e89cd52d5785e5d6b43a6868a34677d5e429f582c0bb4fdf216247ca1a149c3af6c4d2a8076f4e12485afa1ae51e02ca4511eea88d44b20ea38453407d
║  c7feff76207ce77d89aff4b1c103b5794b1eea1e07b7028cc8f09c7fc424d38d5ddf2ae3c2f6a2dfbde3725c1b2be8ea629bc2d401f5a0379df82cfcfdd52a17
║  ad8cdcf3dd3964f74c0c3c4be89587913d7542e284db1282c6e5d96ad9fc1f3fd6c26149b066524b81997fa6be386807a06840df85de70ca3024c5331bf1e710
║  919412ce0759b0f313a6bca27e05777ee9a459bd513311315608a3a2b33f28a88da87cc86851201139291d94e345116aceba3e8d697b6468b00298a3916391d8
║  c387d3bc63df70c7eaa8ef2b8717d9cb0c4fc07eb8ee00d7b6b70c9b7a72b7ab16003bb493f79edf74a300cc0a4fdb3d98b815dabd36e8584fa66a12177b3e1d
║  eb122890e572035a9a305caee25beb31a3757e9faa0559b8b13dbc0096944b7a1e421f01d3107e388fff2d7c39a46a347e1d3f5d362cfc8647d9cfc007717cf7
║  5f8b916d40780aaf4464e3b477eecaee61e2d31a6f18c31d384940cbd69f049582c17386c6db488fc3f38b22a35ffb083df2a1a0d7ed69b90102119120b0a282
║  d69bbaa8e1cedb6e787cf4d0bb7f5e69594e699f8fe84e533e1cca400d871e2eb8d57cb8d776beaa13ce26803edb5e08c1cd844495244cd2249a84e82338221b
║  ea497a92e7dc3e3e9a42b5327626b33a42176eb07ab35c0432942785f9db63d78f79c1009bf11083db526f50d155622b23b356827dbbeb36378ee5ce23237ce2
║  0e04e06e8efe8ed48549825936ee563551a43bd8a31e6541052b81e491969252d3bbeb675f7192325499ca7bb00d4df99cff5e3bf8bf04295d707b9473644553
║  6f01a0ea0dbd197b9b0ae1d20bb94c8225aea9b067473175c331206eb7909d0b963155db06ce61e0f7b8f1c422e622fe6b49c59788e99ca00d090761586dfc12
║  f19492a2bcf8a03b70a88ce2126cf5a0325db33ca28258497486f6e94da011052f1c9b72dd4c89e831349f4a6b410cd122e7f650c5f278e2774ec6538549e962
║  51db8d3c4a98e3045e9d7ef6a74b7c2d82c47f2c71012b4f751fb33de364cdac4d478c7e9d779de0caa377c51f86bb0b708e5b9203adffd0f4a65ce4996ef61f
║  211986a86c13ffe755f95fe3f0ffe9c3e0a6b2a629ac12dec190c6f866f95d935d4e84db2fed480a4add6955f7432187d7f220a17eaf7f911a10d6dfeefe3cfa
║  549ab082aa21ebe399a62d049acbce0ae2b7e8f7a8325398ec35cecbb0cfe6dd3f53963f95d118d1b8ca7dfa114caf030c8cfc307ac09b1ab1d0ad11ffd50c6d
║  add052d106950573941531e0d9273178f952ef2c7c6f6351f4389f093b3fcbe3313ecabd7649e9d0b0a5aeacb9cffd2e08904123a9e5f5b20d29b6888c299e34
║  a56b06f164a2b9503c76a1f105d30930844a429d5734f5e881b93dcba714277392c5e2f181ed0079360246140e8d0e172cba0138c324b5c8e97290c5198aa33a
║  08541e99c4bd1933db5c014d72a10b2584d006773e1ab70afd6059b2de450bff5a5a26155618c80fe8c7872050e4bfc297ee4e491908536615a70ec04a69d016
║  3222d009dc87156235cfac450ae44905fb6f1522c63fe6bb8216e332a7641edebdf05f3a51ccf006f17ea181fa0cefd23089b9d8449988b0ad034c3246de5346
║  ecfe54f36cbbc9d26c1affd5596918597fd3a36a248ff28fc917765e08fb47cc920d0db8cd6cabacf10743dd44cdf7d91033e026b5b0b7cba052f1b68f419838
║  e3f4aef4c088a397ce0df7703e930be6ddeebc538a160e6f158a3bbd91f88351261aa87d4305f0dd5cf86874e619116b0ff73273277fe53318e8e47d208614a6
║  3b6e23282f03bf911c195f4658c4f67352a67d2991b158f1d7c2fd9e61ce5f5e7e7e67f7393b35f4d87e87ccbe46a78dde58df6eba16e8b33a2371487bb606b1
║  ea9ec112a978aa37bd4e0ba45af1aba879049af53544ac2ebf103f1e7ccbc816f2baff26b9e669992b1f04714b73582d00956d4e5ee6b98a4ebc089e755d7659
║  220fc2b008769d5cb0a5f9b901885e1e545bdc07d9d2e30622a9e869cd21c1ce2ae07121fccbd74c0501d649b16c9f552ddfe552713d6c6a5cbf747e86797ee3
║  8e53b3e89f8fe0c4ad459fb601a8c935f8e5b4d010c9a325973e0e3881f9b2555c6db2e4af8d133f6d04190699f3e5b56accdbca00fb2ace7848bab4572e67a5
║  f3023d8e47c2df7662cf03aaad01cd2cdfb7c11a528c1a5f8c3ddae54343f4c55685cd22e0dfbb450b7d3f220b764d7585cf4e485564f52b25a9f260db8235d5
║  b141e09694ec492ef5a0f5adab34d9566e05221fee9977828b96c4054107cbcaaf996a10e6fb79c1a47460b98d6f51c036b6ac29e05603a61ea266c1b008095f
║  06820173cb113f9e9cb8aef3e58ba88eedde534341e2e0fd7560edde6718487141dd793e2cbe1bea7133e90f87bd114da3d8261c76f0f6224beb285409b90530
║  6ab56dc7d5399cc8722a411b42c90daa0121030f24984c36bdb0280550fdf5abe37c40e0fbf01af943910753635371da8b9c2b497ba439ce2f99372f21838fac
║  2665bebd45a9e87c73231b3d3cfe6ae7e6932b35dcce72b4a80aacffd491ad8fe92d6bd81fb49ca4e3d251fcfc2f36e59e14bf4167543812adeda32d04d9645c
║  5b5f61a0a1aaaeb5f5ff0f3738448094cee6f11a374b556b787bafd0d8001e3f5a758b9bcacbe23c4f6a7d85c3cde3f56595a81f6683e72797a6a7abb9d00000
║  00000000000000000000000a131d273033373e
╚═══ 1 ═══╝
*/
