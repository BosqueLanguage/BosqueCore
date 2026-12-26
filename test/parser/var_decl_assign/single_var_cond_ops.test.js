"use strict";

import { parseTestFunction, parseTestFunctionError, parseTestFunctionInFile } from "../../../bin/test/parser/parse_nf.js";
import { describe, it } from "node:test";

describe ("Parser -- simple declare-assign-cond only", () => {
    it("should parse simple cond declare-assign", function () {
        parseTestFunction("function main(): Int { var x: Int = false ?? 1i : 0i; return x; }", undefined);
        parseTestFunction("function main(): Int { let x: Int = false ?? 1i : 0i; return x; }", undefined);

        parseTestFunction("function main(): Int { let x: Int = some(3i).@<Option<Int>> ??@some $_ : 0i; return x; }", undefined);
    });
    
    it("should parse simple cond return declare-assign", function () {
        parseTestFunction("function main(): Option<Int> { let x: Int = some(3i) ?!@some; return some(x + 1i); }", undefined);
        parseTestFunction("function main(): Int { let x: Int = some(3i) ?@some : 0i; return x; }", undefined);
    });

    it("should fail declare-assign mixups", function () {
        parseTestFunctionError("function main(): Int { let x: Int = false ?? 1i 0i; return x; }", 'Expected ":" but got "0i" when parsing "conditional expression"');
        parseTestFunctionError("function main(): Int { let x: Int = ?? 1i : 0i; return x; }", "Unexpected token in expression -- ??");
        parseTestFunctionError("function main(): Int { let x: Int = false ?? 1i; return x; }", "kkk");

        parseTestFunctionError("function main(): Int { let x: Int = some(3i) ??@some : 0i; return x; }", "ddd");
        parseTestFunctionError("function main(): Int { let x: Int = some(3i) @@some : 0i; return x; }", "eee");
    });
});

describe ("Parser -- simple assign-cond", () => {
    it("should parse simple cond declare-assign", function () {
        parseTestFunction("function main(): Int { var x: Int; x = false ?? 1i : 0i; return x; }", undefined);
        parseTestFunction("function main(): Int { var x: Int; x = false ?? 1i : 0i; return x; }", undefined);

        parseTestFunction("function main(): Int { var x: Int; x = (some(3i).@<Option<Int>>)@some ?? $_ : 0i; return x; }", undefined);
    });
    
    it("should parse simple cond return declare-assign", function () {
        parseTestFunction("function main(): Option<Int> { var x: Int; x = some(3i) ?@some; return some(x + 1i); }", undefined);
        parseTestFunction("function main(): Int { var x: Int; x = some(3i) ?@some : 0i; return x; }", undefined);
    });
});

describe ("Parser -- declare-assign-cond with refs", () => {
    it("should parse declare-assign with refs", function () {
        parseTestFunctionInFile("function foo(out y: Int): Bool { y = 1i; return true; } [FUNC]", "function main(): Int { var y: Int; let x = foo(out y) ?? y : 0i; }", undefined);
        parseTestFunctionInFile("entity Foo { ref method foo(): Option<Int> { return some(0i); } } [FUNC]", "function main(): Int { let z = Foo{}; let x = ref z.foo() ?@some : 0i; return x; }", undefined);

        parseTestFunctionInFile("function foo(out y: Int): Int { y = 1i; return 5i; } [FUNC]", "function main(): Int { var y: Int; let x = true ?? foo(out y) : 0i; }", undefined);
        parseTestFunctionInFile("entity Foo { ref method foo(): Bool { return true; } } [FUNC]", "function main(): Int { let z = Foo{}; let x = ref z.foo() ?? 3i : 0i; return x; }", undefined);

        parseTestFunctionInFile("entity Foo { ref method foo(): Option<Int> { return some(0i); } } [FUNC]", "function main(): Int { let z = Foo{}; let x = (ref z.foo())@some ?? $_ : 0i; return x; }", undefined);
    });
});
