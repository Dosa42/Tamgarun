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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a700ee293e66d52f7dbca7388adf840b75d88f4806e436cf3815c99622ad3f2b49217e54bf77dd408bfcc5afa8796b85e82d25d51e760b0d844d1b614ad5ea0d
║
║  598ed62c960bd1534bc3530e1fd1c54ed177847caf8a86c25871cc01fa7508caf36ccd279a4059fab5a1358ce42659bb8c160a2bd9b1d43582b3cbc2c0403965
║  e8c5784aa2f145942d91aca2f24d0de264bdb040e130a0177c113a96cb19b7ba3f9165295fb24b1830b9c4da0aeffed6b864fe679a93aab9ba9622efdeed041d
║  3d5854d5f11b223471583e1982a8b63c32aab87f9ee410ddb797846a917bd867bc0d6788f942b67a9ea1f32b5d0af825c02f193fbae05864a890063fddb29f3b
║  1cb8ffa0f617e4b8929cf1d1e7a7433bb65e12e560311588194296950862953383be6e8cb22f027353e3213e22a915a4a07103119c7fb8d1a80ac81c625007d9
║  7e540a721dd5af0d062aa9180b01b37154212d1eb197481c8c545cf5fac1bae9aebed2d6043909f24326d7f938e5944ae55dd745f1eadc721b50d0deea3650ba
║  b53c88956b0f1364cce7c938871dbe0d928eab515cb8aee69c39ea8a076cbb10448d2bfc25f5343bb85d9f6832168dd1b938195c9f955adc2ca043d11736f83f
║  d9f6cb0432aa57f6bd10078c1382e862bdc3238f515a0fe5bc90d2be941cfd32b9f8de04f15b052309fa2b3591de44f9a7f5b66e4686423f73eca504b789e766
║  3dc484d60e97d41e3002a8465a5e72dec96bbd91ae68f98dc55caaf87a098176cb5e4541de5c3eb5dc88cf101e660268a12e46ccb2356a7dd82c4a722188be31
║  75a20f769820ce2c1c997b5f1dd087446d997221ed6a9a568af12a4068fcd5a05391926d09984db93a6430b927cfeae00692d8cbd41e15769c4574266fd179cc
║  06430812542108e3b7c4b5a53fe85564ae4c3b8b266cc88f994b5bdb542236ce2a19e634c767d065d4bb34c4b1cfdcc6635a8b25c902aa79e29c86fa2c5116a4
║  3fa86d332be00c071a41b782f16b18b66ba4032506fc38def5c74d7d63ea6b3f86975c20b1a2f58e33cfa18b2238997f309c5b35df78299b15336dd4c69eef91
║  56cb588298f3a0f4b54bc3e7cf8c9a0d7e4772cfad3731d9ef60504160153a412b772ac13fca31383f92fed9f87e7a19004d3a759ea0654dd4e565e3485897aa
║  a5517900e093863c1ec47b1be2ed095b7859aa9cfd004a0cfbb6abe2e54307a88af850b508ffc7d2bf525587f44df3fbce2b4abbfc35bc20c57f2d5dc17989ba
║  d5d236f3efb6085683d77a493e6065d526c130d3c4aef2b159ab644fb30529f0eb560f8db143e8fbf5ec2bc64c5b7f2cff910337003dd743f5dbb9d4d070056b
║  236ed54775b7a30d88c8f2a1a15f45fe90a17484258756d1815096ff901b4fa8f71b6964e65e9272a8cc11bf6797e228ddd7fce188f789c936c0f0629ffc9c83
║  30053689069080c50c35047c1f66ab27fa7aec9ee41726af1fa8c4b699e697aaa9321b9674ea2e074c027887040ba598a97f2041fd640090f3c16d07edc92848
║  4d2b46fd080cff8110365e791434e217e51796cf3e2f5f7f30d4c648f53e9414b411140f817f8550161228695fe789fb8d071b19b6e1a8458ab1edeaa0b8aae6
║  5ca463f49dd6866e0d282717cddc86270b3b60d8e82cc99c859d473549e08d2b860f3e75f5e75efac5174f62c088d35e7cd3993b8aa590cef955a7cdcd880121
║  84921d41d232349ec1f33c39b41614566bb6350196cd16554fabd88a1a83bce1a2ca5700fd01b05e28c64d35c972d30b3b26102b3f9c734deb6cf3166f994c08
║  889a34bf31d495c5cef5d488c6d0cd932b4c83753b155e6292faa69afc5912954395f098cde9690a0456c55d279ba01607a4ef6356f3d3de5d47a18c27c0c418
║  a0ba80873ee25315c8ad732b562b7d149c96db081b7e3e35ff4e0a5169da168e1ef7528a319f6a321c648e0021a18eee3471b4ace9b2df6b0e064e6b2d102c57
║  7132bd29a24981764e698c9e8b5751d7daf9b919ac3d13395879d5d7ef07a7269909a417d3b81f8c86e92f006d6463d9f89568f68df2c3694c60188c157363d9
║  5ce3985cf80157f960543d218d4559e277c35067c699cb5edce57db56c998754e845b6cf3ab1c3336f6bef081ac510716d077d7adca3b4c3f119c377b401e255
║  f014423b47f8d4bc7b6100de9ac7635f1f0581dbfe6005eb04fabd1daaf2e574ea1864a5b9174b7f4a9b041f24a121cd8b521a877270f4fca9d19ab30d237242
║  de4aa0dc57c4032dd541737c228911e861a0c9625b02e4c28a2b966d8fc4e4b471eb5ff4de19511843be2c06bb9135f7692ec21a578b99efcbef46b8ddb6da27
║  eb150215e78f192caf5ea8dbda4851125fcd4e6de4c9493b3308955ecdb1297848d3864cbb398b69316063df3b7fad1964bb4f1b92c4b254e11f9e88f74123ef
║  2e2b319e1bc46f59d9b07afec8a4fa18f139159b5ddca5592995630dedb69677cbadf569a88242188d1486e37b157b7ce830a1ed610c253ee2914173cdb75040
║  d4bfa8b61aeb8f5d64a10ee48f3e15ed9c52818bc66471eacd12de64b29032406409456517a2f7fd4bf45f9354ecd9631d329f8015c3d7e04c923bfc83173a7d
║  fecd0525995e807b6fa05716907630362c8077d8269bef3167151a78d957ed90df655c177b5238e9759b2b0277505746e5aa63a0306dc7082759183057010e89
║  4ef3c1206438f8c5f1f183ac14bca05c5589600d9fc136522a29b859627754b05df48caf1bb8d318071c50ceb268793d9b64d79303bf7f9b4ba41ae6a8aff5e7
║  1f16ef26b674e16139da649632f305ca510313d89b9eb85e2120b64b296bbea3e208e1d0da40a4b18ca0846179abb7cb64f0502dfd4235cced29087250fa131f
║  1484c88c31b6e2b4cd8d1a95b3c6a77eb24309bebe30b1fdab76c0f99fe093a556604699ba03594f62a206f7729536a6fba8586db86bcce1a351951243a034eb
║  159a83dce7168d875dc781c9388f27de66d654bdd3dcf08f0326545b40601247af06c75b0eb98aa85150ea284ea8a439003cb33a052383daa5c3de9d8cbc5d10
║  63ae58d6ccc2c71c8acaadf34bf9ce2912f34914ed392ca61e34bce821e57bbca7bef78dc606e9dc7f28c69477ea2208bd15bc30df35549297f0530c47a2fc10
║  d0b2e9b8d68216b6f8e2b2cca16128f4f448338beaee7fcb966905ea6da9d4c2ff65f59206eea8f93497ff1ea0a629b8bc41c43eb4ba4ab562e16c57b99a9e65
║  0dec7dadec87207429dfd415af19c5f6ce000ad3c6285c234e89892cd718b02560210f7c254b257e3a1cec9da0f4002cd93de33f091796f47a63250c24845cbe
║  de19246c6b8d2bfe0a35fc61cfdc77d68535b7728a92d3c9e219fc7696c5a2972f4312102f0ad739c270c0d11e904c7b559830daba41418b665491d1d7cc13bc
║  975f84691dd0d560e72ec4e9ad33639a6244674e2379ee04d9a0da9c9b498c01d072b75c7a01ec240217c59a9be716118105e93352513d100efda83343685611
║  3f0e26585c2f76b6a893a8975cf92c59e6ea64fb1ddc4f50edfd4fd5bfd450e30b4ac8bf666105d26369dead24a16547cdf408aa3c7a3d91a56fbbd31adfc41b
║  77e5934f35d33fc620f2f781c696a8040a189876c564ea0fef77c36d3f6f0b12e5893d3beabd78299bd73c32223130d55ddeb8a057c3181c268f4b0ae1c8928d
║  66f98acfbe63c5340dd4ab7489628b64adb49d934a87bbbf70fed4c75eddcfa092c98c76c1a0bd3b14cd1f9f9a819e427fb9dc6160819ba15a7bea23fcca05f8
║  d2a0caee6dd907c3233ef65449fc381f4a1d8705083b29258f40899177187bc1fee14632c16814cf2ed4d89da7376ba903b22c0662a6a6195c907427bc1619cb
║  6e40304660e77f30e3c05dc56cccc0c20f1378e59a9431d8ed5a870e7f1acbac849bf3a37bba32934f4d40c732f87226d9aabbbc1d320ce8f30c568e02d7be42
║  68f934a9fbd448a72b1bc772b4771f205f1ab1c793c6add3bfb445bf5c57b09c7d8d8e20f3690c960b92371366254bd73aa23397dc8fe014d5abff9a4a66897d
║  5eb8e0965c50b434d7bc997e4fba2fee6a0717bf26b1a19c094fefd4484e05dce8fef56a4015ac17f9c15efe6c92d0983045f33b3b1d413c3fafd3ab99b4b2aa
║  d81dd9abd66535a498155ae23905333315af912251cc011efb85850383306259f28a3d123ff48d48fdb39602472f0c3e56f9f9b06aa759649960acf45e3160b6
║  ae881ca9812000ca645b94e488a356f3985c04dca50fc82878aa64e11a5212844025dca1e2b2229cf3f9029edb57e0f3cd1585caa27034076e87ab5811040391
║  f460a357e1a409e9de092b0a821e48a5baf1955d391457499217527f5a981d3cbba304211b2bb521b26f2223ba0e00cc91fa1a22c4a6f4391dcbf27a32309766
║  be14a62b5442f585d7abffd4a180067291d41fa8ea890fb01b1ab0777f611cb4b7e0c078479936f24ffaade44e326e4fa7decf44ae678b21b95874261ed7ae03
║  d400863ad5fb27959bd3f8ebe6cd08dd7c1259dcaf35d6d666e8ef9d2d84690aaaafda18db99f56498b5e24d187f53617bc8c7111ff72bc56ef9ec23e4b58ff8
║  d8c6220bd80912f290d53ae9b48ea24cee5c7908f8fdf364942c90a7375fad375d8e58b04328471760b164a5aa4c4ac9a4d38e29231796f3586bc798479c61fe
║  582bfc9178067d9a2429e7b302285d232a25776b6be1bd1464cb3b4c609c7a626d76e8d1a3d2abb4f9f4a5592b967019aa7a97bc4d170902247182fa700cc0bb
║  be08252c91f38ef1c1a07e3fdd7cb40be34955bea8d22cbfd933fc4f557f6bc94fe1783ee474de96656fdc93da616f88a8ee5e2f5d516ec66a79ac8e19193c8f
║  8b32c8570834d4cee03f7c77b9cdea107a0cd519745db759d68586c9fdff432145bd9cac5e4531459f1e5a88548dc4f3a84f2080a64c9b8c037413d527d04036
║  11c1d6cc77550a7ed060604f0b99d6a8365b37d1ba08992872fc6e88befbecc8706fd613bd330b2e8d4b683fb961456fa2ae257e33018ff720952e600e49144b
║  6a4d68878825d59304c12e42628714b46c46cec27380d4510e8dfc44447296bac25f7b7429f45628d6597018c37c2e2ca26382f72a80b651492eeaf7bd325a14
║  e819779a559cb0657c378a20fdddf06b7d5214985a34ad222fcb5f7dcaa009b951a5a8f789071c1565745c4fb60921dbdb1d066d3ae5b1b2e45d75ad9c489569
║  a81d284253c82aea5eeaa9994125f827806fa35d2c00c499adb8e0821a8636815f5547483b6f08e228bb697682bc799065e9a19350f5d21abc30a69978f2eee9
║  5c8f416101e318c89816b0a59d60f1c254a39bcbc4f355c042af646ea1e933efaec1cbdc4b8d2bbf05f5d37071d82bad32361ca9bbdf799cdbc04e94bc4849fc
║  7976b97a33a4c2478fed9629b2b17b3c3dadad0aba0c8ed9468bd6a3411715fcefe9d0c0c9b0c09ecf4146bf7cb6203998ea38c950e746bf3a7d24efe5562b67
║  2c3d46cff33b1b45fc71c522fefa60c0f66f8b8d7f4db4da61553b1a9cf76927c1fb57cf011e3701726c61c73d90bfe1c46239f4be5decbe320f946a06c06f25
║  260d5d2ebd4d796f49df98a99870e818ec4acc7208f67805310a499b85cedaef6efa068f52fd15fa054eb5960ff979d47edaab7027fae027e4c081fa583c00aa
║  dafbbbdaa01923e1c7373c9561015d7fde6fad965d25644631bf04b863a2ac146f628ca55047f2aeb7e0e220f1cb4224f48f557dd98afce9d16c34f229cf217f
║  36dc088b47e2eedade6370dfbdcfdb04387a9f3b2fc26b3d1abed5f785ef7a2fbdf9c4353dc8dbff252f17e4886b9db2b98f0ba01eff2730dfa4e71bbf889043
║  888c1b5215a3c69d31e19248ff7f72e8bd7e7b29aca31342c9c7e228dbb9864bfd9a9918f036609700da3c11350c74b6e34a0421cc421c836b6990f9b8dae067
║  d0bddc16e84dbc1324aab6159eef5e3ea55622ac40cc9be31e5506256f8afef6ecbe4031f2362da6b294355dbb983c400c6f32d052bc9c5d75834983ab0d61fa
║  1ca02d5b668939751f5512daec0f3f353ad5c305e7512971ce670eae3fe505e0f46666ccd1e572f0ce034591deea6b8155d84e5f124857d4d911adf613bba9f1
║  f83aee67e499c9e85fe1d4d5a2d1b2e37dd2497eacc53f19974eecfde7b44cb3c34fa3d3b0cedbc969bcede0f169eaf867eba8d03f5b15e600a2a5e4931627f3
║  a3cb32d7cb3b24af9f95983fa0b97343c04c76ad7effbf2ae0cf39eea2def95987e4be9d9097fb6a82da829a5e37cd950d404ed3943fe980b45d0be2ed2322a3
║  feb843da5686e79b6b7382cff42ca1ad8742374bc795f335d2c99d185c5a1e34694e882a6572dec6665a2bd25dadb3e4b75eb4745d909d453c0b472d148f9333
║  db9ab1b5d8790a1ea138d9666361e4f54bfaf5f3c8eae5cc5d3bc822514592f34492ad0804e0c7a00f596b29861736bf61daca7a8d5cb4a6944768e2e9591252
║  19233c4f58819ea9dc20282a707cacc4c75c6b86979cbbc7fd0e5c96b7bfd1f8333498a0c50f3338566e98d2ebfc5cacaf05494b538e9da4d500000000000000
║  000000000000000000000009111920252e3139
╚═══ 1 ═══╝
*/
