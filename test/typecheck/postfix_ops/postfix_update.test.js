"use strict";

import { checkTestFunctionInFile, checkTestFunctionInFileError } from "../../../bin/test/typecheck/typecheck_nf.js";
import { describe, it } from "node:test";

describe ("Checker -- postfix updates", () => {
    it("should check postfix updates direct", function () {
        checkTestFunctionInFile('entity Foo { field x: Int; } public function main(x: Int): Foo { var z = Foo{x}; return z.[x = 5i]; }');
        checkTestFunctionInFile('entity Foo { field x: Int; } public function main(x: Int): Foo { let z = Foo{x}; return z.[x = 5i]; }');

        checkTestFunctionInFile('entity Foo { field x: Int; } public function main(x: Int): Foo { ref z = Foo{x}; return z.[x = $x + 1i]; }');

        checkTestFunctionInFile('entity Foo { field x: Int; field y: Bool; } public function main(x: Int): Foo { let z = Foo{x, false}; return z.[x = 5i]; }');
        checkTestFunctionInFile('entity Foo { field x: Int; field y: Bool; } public function main(x: Int): Foo { let z = Foo{x, false}; return z.[y = true, x = 9i]; }');
    });

    it("should check postfix updates as params", function () {
        checkTestFunctionInFile('entity Foo { field x: Int; } public function main(z: Foo): Foo { return z.[x = 5i]; }');
        checkTestFunctionInFile('entity Foo { field x: Int; method f(): Foo { return this.[x = 0i]; } } public function main(): Foo { let z = Foo{3i}; return z.f(); }');
    });

    it("should fail postfix updates", function () {
        checkTestFunctionInFileError('entity Foo { field x: Int; } public function main(x: Int): Foo { var z = 5i; return z.[q = 3i]; }', 'Expression is not a directly updatable type (entity or datatype)');
        checkTestFunctionInFileError('entity Foo { field x: Int; field y: Bool; } public function main(x: Int): Foo { let z = Foo{x, false}; return z.[y = $x != 0i]; }', "Variable $x is not declared here");
        checkTestFunctionInFileError('entity Foo { field x: Int; } public function main(x: Int): Foo { var z = Foo{x}; return z.[q = 3i]; }', 'Field q is not a member of type Foo');
    });
});
