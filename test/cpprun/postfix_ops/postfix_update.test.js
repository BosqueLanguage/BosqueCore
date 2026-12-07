"use strict";

import { runTestSet } from "../../../bin/test/cpprun/cpprun_nf.js";
import { describe, it } from "node:test";

describe ("CPPExec -- postfix updates", () => {
    it("should exec postfix updates direct", function () {
        runTestSet('entity Foo { field x: Int; } public function main(x: Int): Int { var z = Foo{x}; return z.[x = 5i].x; }', [['0i', '5i']], []);
        runTestSet('entity Foo { field x: Int; } public function main(x: Int): Int { let z = Foo{x}; return z.[x = $x + 1i].x; }', [['0i', '1i']], []);

        runTestSet('entity Foo { field x: Int; field y: Bool; } public function main(x: Int): Int { let z = Foo{x, false}; return z.[y = true, x = 9i].x; }', [['0i', '9i']], []);
    });

    it("should exec postfix updates direct with inherits/template", function () {
        runTestSet('concept Bar { field g: Bool; } entity Foo provides Bar { field x: Int; } public function main(x: Int): Int { var z = Foo{true, x}; return z.[x = 5i].x; }', [['0i', '5i']], []);
        runTestSet('concept Bar { field g: Bool; } entity Foo provides Bar { field x: Int; } public function main(x: Int): Bool { var z = Foo{true, x}; return z.[g = false].g; }', [['0i', 'false']], []);

        runTestSet('entity Foo<T> { field x: T; } public function main(x: Int): Int { var z = Foo<Int>{x}; return z.[x = 5i].x; }', [['0i', '5i']], []);

        runTestSet('concept Bar<T> { field g: T; } entity Foo<T> provides Bar<T> { field x: Int; } public function main(x: Int): Int { var z = Foo<Bool>{true, x}; return z.[x = 5i].x; }', [['0i', '5i']], []);
        runTestSet('concept Bar<T> { field g: T; } entity Foo<T> provides Bar<T> { field x: Int; } public function main(x: Int): Bool { var z = Foo<Bool>{true, x}; return z.[g = z.x == 0i].g; }', [['0i', 'true'], ['1i', 'false']], []);
    });

    it("should exec postfix updates direct with invariants", function () {
        runTestSet('entity Foo { field x: Int; invariant $x < 5i; } public function main(x: Int): Int { ref z = Foo{x}; return z.[x = $x + 1i].x; }', [['0i', '1i']], ['7i', '4i']);
        runTestSet('concept Bar { field g: Bool; invariant $g; } entity Foo provides Bar { field x: Int; } public function main(x: Int): Bool { var z = Foo{true, x}; return z.[g = z.x != 0i].g; }', [['1i', 'true']], ['0i']);
    });
});
