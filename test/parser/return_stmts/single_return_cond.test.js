"use strict";

import { parseTestFunctionInFile } from "../../../bin/test/parser/parse_nf.js";
import { describe, it } from "node:test";

describe ("Parser -- simple return", () => {
    it("should parse simple returns", function () {
        parseTestFunctionInFile('[FUNC]', 'function main(): Int { return true ?? 2i : 0i; }');
        parseTestFunctionInFile('[FUNC]', 'function main() { let Option<Int> x = some(3i); return (x)@some ?? $_ : 0i; }');
    });
});

describe ("Parser -- return with refs", () => {
    it("should parse return with refs", function () {
        parseTestFunctionInFile("function foo(out y: Int): Bool { y = 1i; return true; } [FUNC]", "function main(): Int { var y: Int; return foo(out y) ?? y : 3i; }", undefined);
        parseTestFunctionInFile("entity Foo { ref method foo(): Option<Int> { return some(0i); } } [FUNC]", "function main(): Int { let z = Foo{}; return (ref z.foo())@some ?? $_ : 0i; }", undefined);
    });
});
