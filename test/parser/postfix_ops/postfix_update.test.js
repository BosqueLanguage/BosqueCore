"use strict";

import { parse } from "node:path";
import { parseTestFunctionInFile, parseTestFunctionInFileError } from "../../../bin/test/parser/parse_nf.js";
import { describe, it } from "node:test";

describe ("Parser -- postfix updates", () => {
    it("should parse ref updates", function () {
        parseTestFunctionInFile('entity Foo { field x: Int; } [FUNC]', 'function main(z: Foo): Int { let y = z.[x = 5i]; return this.x; }');
        parseTestFunctionInFile('entity Foo { field x: Int; } [FUNC]', 'function main(z: Foo): Int { let y = z.[x = $x + 1i]; return this.x; }');
    });

    it("should fail postfix updates", function () {
        parseTestFunctionInFileError('entity Foo { field x: Int; } function foo(z: Foo): Int { let y = z[x = 5i]; return this.x; }', 'Expected ";" but got "[" when parsing "line statement"');
        
        parseTestFunctionInFileError('entity Foo { field x: Int; } function foo(z: Foo): Int { let y = z.[x = 5i; return this.x; }', 'Expected "]" but got "[RECOVER]" when parsing "variable update list"');
        parseTestFunctionInFileError('entity Foo { field x: Int; } function foo(z: Foo): Int { let y = z[x = 5i]; return this.x; }', 'Expected ";" but got "[" when parsing "line statement"');

        parseTestFunctionInFileError('entity Foo { field x: Int; } function foo(z: Foo): Int { let y = z.[]; return this.x; }', 'Empty update list is not allowed');
        parseTestFunctionInFileError('entity Foo { field x: Int; } function foo(z: Foo): Int { let y = z.[x = 5i, x = 6i]; return this.x; }', 'Duplicate variable names in update list');
    });
});
