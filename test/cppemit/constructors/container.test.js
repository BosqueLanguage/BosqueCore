"use strict";

import { checkTestEmitMainFunction } from "../../../bin/test/cppemit/cppemit_nf.js";
import { describe, it } from "node:test";

describe ("CPPEmit -- Container Constructor (List)", () => {
    it("should emit simple list constructors", function () {
        checkTestEmitMainFunction("public function main(): List<Int> { return List<Int>{}; }", "ListᐸIntᐳ Mainᕒmain() { return ListᐸIntᐳ{}; }");
        checkTestEmitMainFunction("public function main(x: Int): List<Int> { return List<Int>{x}; }", "ListᐸIntᐳ Mainᕒmain(Int x) { return ListᐸIntᐳ::mki({x}); }");
        checkTestEmitMainFunction("public function main(x: Int): List<Int> { return List<Int>{1i, x, 3i}; }", "ListᐸIntᐳ Mainᕒmain(Int x) { return ListᐸIntᐳ::mki({1_i, x, 3_i}); }");
    
        checkTestEmitMainFunction("public function main(): List<CString> { let s = 'ok'; return List<CString>{'a', s}; }", 'ListᐸCStringᐳ Mainᕒmain() { CString s = "ok"_cs; return ListᐸCStringᐳ::mki({"a"_cs, s}); }');
        checkTestEmitMainFunction("public function main(): List<CString> { return List<CString>{'a', 'b', 'c'}; }", 'ListᐸCStringᐳ Mainᕒmain() { return ListᐸCStringᐳ::mk({"a"_cs, "b"_cs, "c"_cs}); }');
    });

    it("should emit simple map constructors", function () {
        checkTestEmitMainFunction("public function main(): Map<Int, Nat> { return Map<Int, Nat>{}; }", 'MapᐸIntᐪNatᐳ Mainᕒmain() { return MapᐸIntᐪNatᐳ{}; }');
        checkTestEmitMainFunction("public function main(x: Int): Map<Int, Nat> { return Map<Int, Nat>{x => 2n}; }", 'MapᐸIntᐪNatᐳ Mainᕒmain(Int x) { return MapᐸIntᐪNatᐳ::mk({MapEntryᐸIntᐪNatᐳ{x, 2_n}}); }');
        checkTestEmitMainFunction("public function main(x: MapEntry<Int, Nat>): Map<Int, Nat> { return Map<Int, Nat>{1i => 2n, x}; }", 'MapᐸIntᐪNatᐳ Mainᕒmain(MapEntryᐸIntᐪNatᐳ x) { MapEntryᐸIntᐪNatᐳ ᐸtmp_0ᐳ = MapEntryᐸIntᐪNatᐳ{1_i, 2_n}; ᐸRuntimeᐳ::bsq_keyunique<Int, MapEntryᐸIntᐪNatᐳ>({ ᐸtmp_0ᐳ, x }, "test.bsq", 2, "IRMapConstructorKeyCollideCheckStatement", "Duplicate keys in Map constructor"); return MapᐸIntᐪNatᐳ::mk({ᐸtmp_0ᐳ, x}); }');
    
        checkTestEmitMainFunction("public function main(): Map<CString, Nat> { return Map<CString, Nat>{'a' => 1n, 'b' => 2n, 'c' => 3n}; }", 'MapᐸCStringᐪNatᐳ Mainᕒmain() { MapEntryᐸCStringᐪNatᐳ ᐸtmp_0ᐳ = MapEntryᐸCStringᐪNatᐳ{"a"_cs, 1_n}; MapEntryᐸCStringᐪNatᐳ ᐸtmp_1ᐳ = MapEntryᐸCStringᐪNatᐳ{"b"_cs, 2_n}; MapEntryᐸCStringᐪNatᐳ ᐸtmp_2ᐳ = MapEntryᐸCStringᐪNatᐳ{"c"_cs, 3_n}; ᐸRuntimeᐳ::bsq_keyunique<CString, MapEntryᐸCStringᐪNatᐳ>({ ᐸtmp_0ᐳ, ᐸtmp_1ᐳ, ᐸtmp_2ᐳ }, "test.bsq", 2, "IRMapConstructorKeyCollideCheckStatement", "Duplicate keys in Map constructor"); return MapᐸCStringᐪNatᐳ::mk({ᐸtmp_0ᐳ, ᐸtmp_1ᐳ, ᐸtmp_2ᐳ}); }');
    });

    it("should emit simple set constructors", function () {
        checkTestEmitMainFunction("public function main(): Set<Int> { return Set<Int>{}; }", "SetᐸIntᐳ Mainᕒmain() { return SetᐸIntᐳ{}; }");
        checkTestEmitMainFunction("public function main(x: Int): Set<Int> { return Set<Int>{x}; }", "SetᐸIntᐳ Mainᕒmain(Int x) { return SetᐸIntᐳ::mk({x}); }");
        checkTestEmitMainFunction("public function main(x: Int): Set<Int> { return Set<Int>{1i, x}; }", "SetᐸIntᐳ Mainᕒmain(Int x) { return SetᐸIntᐳ::mk({1_i, x}); }");
    
        checkTestEmitMainFunction("public function main(): Set<CString> { return Set<CString>{'a', 'b', 'c'}; }", 'SetᐸCStringᐳ Mainᕒmain() { return SetᐸCStringᐳ::mk({"a"_cs, "b"_cs, "c"_cs}); }');
    });
});
