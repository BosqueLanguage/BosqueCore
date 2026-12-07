"use strict";

import { checkTestEmitMainFunction } from "../../../bin/test/cppemit/cppemit_nf.js";
import { describe, it } from "node:test";

describe ("CPPEmit -- postfix updates", () => {
    it("should emit ref updates direct", function () {
        checkTestEmitMainFunction('entity Foo { field x: Int; } public function main(x: Int): Foo { let z = Foo{x}; return z.[x = 5i]; }', 'MainᕒFoo Mainᕒmain(Int x) { MainᕒFoo z = MainᕒFoo{x}; MainᕒFoo ᐸtmp_0ᐳ; { Int ᑯx = z.x; ᐸtmp_0ᐳ = MainᕒFoo{5_i}; } return ᐸtmp_0ᐳ; }');
        
        checkTestEmitMainFunction('entity Foo { field x: Int; } public function main(x: Int): Foo { let z = Foo{x}; return z.[x = $x + 1i]; }', 'MainᕒFoo Mainᕒmain(Int x) { MainᕒFoo z = MainᕒFoo{x}; MainᕒFoo ᐸtmp_0ᐳ; { Int ᑯx = z.x; ᐸRuntimeᐳ::XInt::checkOverflowAddition(ᑯx, 1_i, "test.bsq", 2); ᐸtmp_0ᐳ = MainᕒFoo{ᑯx + 1_i}; } return ᐸtmp_0ᐳ; }');

        checkTestEmitMainFunction('entity Foo { field x: Int; field y: Bool; } public function main(x: Int): Foo { let z = Foo{x, false}; return z.[x = 5i]; }', 'MainᕒFoo Mainᕒmain(Int x) { MainᕒFoo z = MainᕒFoo{x, FALSE}; MainᕒFoo ᐸtmp_0ᐳ; { Int ᑯx = z.x; ᐸtmp_0ᐳ = MainᕒFoo{5_i, z.y}; } return ᐸtmp_0ᐳ; }');
        checkTestEmitMainFunction('entity Foo { field x: Int; field y: Bool; } public function main(x: Int): Foo { let z = Foo{x, false}; return z.[y = true, x = 9i]; }', 'MainᕒFoo Mainᕒmain(Int x) { MainᕒFoo z = MainᕒFoo{x, FALSE}; MainᕒFoo ᐸtmp_0ᐳ; { Int ᑯx = z.x; Bool ᑯy = z.y; ᐸtmp_0ᐳ = MainᕒFoo{9_i, TRUE}; } return ᐸtmp_0ᐳ; }');
    });

    it("should emit postfix updates direct with inherits/template", function () {
        checkTestEmitMainFunction('concept Bar { field g: Bool; } entity Foo provides Bar { field x: Int; } public function main(x: Int): Foo { let z = Foo{true, x}; return z.[x = 5i]; }', 'MainᕒFoo Mainᕒmain(Int x) { MainᕒFoo z = MainᕒFoo{TRUE, x}; MainᕒFoo ᐸtmp_0ᐳ; { Int ᑯx = z.x; ᐸtmp_0ᐳ = MainᕒFoo{z.g, 5_i}; } return ᐸtmp_0ᐳ; }');
        checkTestEmitMainFunction('concept Bar { field g: Bool; } entity Foo provides Bar { field x: Int; } public function main(x: Int): Foo { let z = Foo{true, x}; return z.[g = false]; }', 'MainᕒFoo Mainᕒmain(Int x) { MainᕒFoo z = MainᕒFoo{TRUE, x}; MainᕒFoo ᐸtmp_0ᐳ; { Bool ᑯg = z.g; ᐸtmp_0ᐳ = MainᕒFoo{FALSE, z.x}; } return ᐸtmp_0ᐳ; }');

        checkTestEmitMainFunction('entity Foo<T> { field x: T; } public function main(x: Int): Int { let z = Foo<Int>{x}; return z.[x = 5i].x; }', 'Int Mainᕒmain(Int x) { MainᕒFooᐸIntᐳ z = MainᕒFooᐸIntᐳ{x}; MainᕒFooᐸIntᐳ ᐸtmp_0ᐳ; { Int ᑯx = z.x; ᐸtmp_0ᐳ = MainᕒFooᐸIntᐳ{5_i}; } return ᐸtmp_0ᐳ.x; }');

        checkTestEmitMainFunction('concept Bar<T> { field g: T; } entity Foo<T> provides Bar<T> { field x: Int; } public function main(x: Int): Int { let z = Foo<Bool>{true, x}; return z.[x = 5i].x; }', 'Int Mainᕒmain(Int x) { MainᕒFooᐸBoolᐳ z = MainᕒFooᐸBoolᐳ{TRUE, x}; MainᕒFooᐸBoolᐳ ᐸtmp_0ᐳ; { Int ᑯx = z.x; ᐸtmp_0ᐳ = MainᕒFooᐸBoolᐳ{z.g, 5_i}; } return ᐸtmp_0ᐳ.x; }');
        checkTestEmitMainFunction('concept Bar<T> { field g: T; } entity Foo<T> provides Bar<T> { field x: Int; } public function main(x: Int): Bool { let z = Foo<Bool>{true, x}; return z.[g = z.x == 0i].g; }', 'Bool Mainᕒmain(Int x) { MainᕒFooᐸBoolᐳ z = MainᕒFooᐸBoolᐳ{TRUE, x}; MainᕒFooᐸBoolᐳ ᐸtmp_0ᐳ; { Bool ᑯg = z.g; ᐸtmp_0ᐳ = MainᕒFooᐸBoolᐳ{z.x == 0_i, z.x}; } return ᐸtmp_0ᐳ.g; }');
    });

    it("should emit postfix updates direct with invariants", function () {
        checkTestEmitMainFunction('entity Foo { field x: Int; invariant $x < 5i; } public function main(x: Int): Foo { let z = Foo{x}; return z.[x = $x + 1i]; }', 'MainᕒFoo Mainᕒmain(Int x) { ᐸRuntimeᐳ::bsq_invariant((bool)(MainᕒFooᐤinvariant_0(x)), "test.bsq", 2, nullptr, "Failed Invariant"); MainᕒFoo z = MainᕒFoo{x}; MainᕒFoo ᐸtmp_1ᐳ; { Int ᑯx = z.x; ᐸRuntimeᐳ::XInt::checkOverflowAddition(ᑯx, 1_i, "test.bsq", 2); Int ᐸtmp_0ᐳ = ᑯx + 1_i; ᐸRuntimeᐳ::bsq_invariant((bool)(MainᕒFooᐤinvariant_0(ᐸtmp_0ᐳ)), "test.bsq", 2, nullptr, "Failed Invariant"); ᐸtmp_1ᐳ = MainᕒFoo{ᐸtmp_0ᐳ}; } return ᐸtmp_1ᐳ; }');
        checkTestEmitMainFunction('concept Bar { field g: Bool; invariant $g; } entity Foo provides Bar { field x: Int; } public function main(x: Int): Foo { var z = Foo{true, x}; return z.[g = z.x != 0i]; }', 'MainᕒFoo Mainᕒmain(Int x) { ᐸRuntimeᐳ::bsq_invariant((bool)(MainᕒBarᐤinvariant_0(TRUE)), "test.bsq", 2, nullptr, "Failed Invariant"); MainᕒFoo z = MainᕒFoo{TRUE, x}; MainᕒFoo ᐸtmp_2ᐳ; { Bool ᑯg = z.g; Bool ᐸtmp_0ᐳ = z.x != 0_i; Int ᐸtmp_1ᐳ = z.x; ᐸRuntimeᐳ::bsq_invariant((bool)(MainᕒBarᐤinvariant_0(ᐸtmp_0ᐳ)), "test.bsq", 2, nullptr, "Failed Invariant"); ᐸtmp_2ᐳ = MainᕒFoo{ᐸtmp_0ᐳ, ᐸtmp_1ᐳ}; } return ᐸtmp_2ᐳ; }');
    });
});
