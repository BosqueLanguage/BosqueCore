"use strict";

import { runTestSet } from "../../../bin/test/cpprun/cpprun_nf.js";
import { describe, it } from "node:test";


describe ("CPPExec -- Entity Constructor", () => {
    it("should exec positional", function () {
        runTestSet('entity Foo { field f: Int; } public function main(v: Int): Foo { return Foo{v}; }', [['3i', 'Main::Foo{ 3i }'], ['0i', 'Main::Foo{ 0i }']], []);
        runTestSet('entity Foo { field f: Int; field g: Bool; } public function main(v: Int): Foo { return Foo{v, v == 0i}; }', [['3i', 'Main::Foo{ 3i, false }'], ['0i', 'Main::Foo{ 0i, true }']], []);
    });

    it("should exec nominal", function () {
        runTestSet('entity Foo { field f: Int; } public function main(v: Int): Foo { return Foo{f = v + 1i}; }', [['1i', 'Main::Foo{ 2i }'], ['5i', 'Main::Foo{ 6i }']], []);
        runTestSet('entity Foo { field f: Int; field g: Bool; } public function main(b: Bool): Foo { return Foo{f = 1i, g = !b}; }', [['true', 'Main::Foo{ 1i, false }'], ['false', 'Main::Foo{ 1i, true }']], []);
    });

    it("should exec default", function () {
        runTestSet('entity Foo { field f: Int = 0i; } public function main(v: Int): Foo { return Foo{}; }', [['3i', 'Main::Foo{ 0i }']], []);
        runTestSet('entity Foo { field f: Int = 0i; } public function main(v: Int): Foo { return Foo{v}; }', [['3i', 'Main::Foo{ 3i }']], []);

        runTestSet('entity Foo { field f: Int = 0i; field g: Bool = $f <= 0i; } public function main(): Foo { return Foo{}; }', [['', 'Main::Foo{ 0i, true }']], []);

        runTestSet('entity Foo { field f: Int; field g: Bool = $f == 0i; } public function main(v: Foo): Bool { return v.g; }', [['Main::Foo{2i}', 'false'], ['Main::Foo{0i}', 'true'], ['Main::Foo{2i, true}', 'true']], []);
        runTestSet('entity Foo<T> { field f: Int = 0i; field g: Bool = $f <= 0i; } public function main(x: Int): Bool { let v = Foo<Int>{x}; return v.g; }', [['2i', 'false'], ['0i', 'true']], []);

        runTestSet('type VInt = Int{10i, 100i}; entity Foo { field f: VInt = 10i<VInt> + 10i<VInt>; } public function main(): VInt { return Foo{}.f; }', [[undefined, '20i<Main::VInt>']], [])
    });

    it("should exec skip positions", function () {
        runTestSet('entity Foo { field f: Int; field g: Bool = true; field h: Int; } public function main(v: Int): Foo { return Foo{1i, _, h = v + v}; }', [['3i', 'Main::Foo{ 1i, true, 6i }']], []);
    });

    it("should exec nested and reference versions", function () {
        const bbar = 'entity Bar { field p: Int; field q: Int; field r: Int; }';
        const sbfoo = 'entity Foo { field a: Bar; field b: Bar; }';
        const lbfoo = 'entity Foo { field x: Int; field y: Int; field z: Int; field a: Bar; field b: Bar; }';
     
        runTestSet(`${bbar} ${sbfoo} public function main(v: Int): Foo { return Foo{a = Bar{1i, 2i, 3i}, b = Bar{4i, 5i, v}}; }`, [['3i', 'Main::Foo{ Main::Bar{ 1i, 2i, 3i }, Main::Bar{ 4i, 5i, 3i } }']], []);
        runTestSet(`${bbar} ${lbfoo} public function main(v: Int): Foo { return Foo{1i, v, 3i, Bar{4i, 5i, v}, Bar{6i, 7i, v}}; }`, [['5i', 'Main::Foo{ 1i, 5i, 3i, Main::Bar{ 4i, 5i, 5i }, Main::Bar{ 6i, 7i, 5i } }']], []); 
    });

    it("should parse fields after a reference and evaluate an inherited default", function () {
        const code = `entity Big { field a: Int; field b: Int; field c: Int; field d: Int; field e: Int; field f: Int; } concept First { field payload: Big; } concept Second { field base: ChkInt; field next: ChkInt = $base + 1I; } entity Foo provides First, Second { } public function main(v: Foo): Foo { return v; }`;
        runTestSet(code, [['Main::Foo{Main::Big{1i, 2i, 3i, 4i, 5i, 6i}, 17I}', 'Main::Foo{ Main::Big{ 1i, 2i, 3i, 4i, 5i, 6i }, 17I, 18I }']], []);
    });
});

describe ("CPPExec -- Entity w/ Invariant Constructor", () => {
    it("should exec positional", function () {
        runTestSet('entity Foo { field f: Int; invariant $f > 3i; } public function main(v: Int): Foo { return Foo{v}; }', [['4i', 'Main::Foo{ 4i }']], ['0i']);
        runTestSet('entity Foo { field f: Int; field g: Bool; invariant $g ==> $f > 3i; } public function main(v: Int): Foo { return Foo{v, true}; }', [['4i', 'Main::Foo{ 4i, true }']], ['1i']);

        runTestSet('entity Foo { field f: Int; field g: Bool; invariant !$g; invariant $f != 0i; } public function main(v: Int): Foo { return Foo{v, false}; }', [['1i', 'Main::Foo{ 1i, false }']], ['0i']);
    });

    it("should exec default", function () {
        runTestSet('entity Foo { field f: Int = 0i; invariant $f != 3i; } public function main(v: Int): Foo { return Foo{}; }', [['3i', 'Main::Foo{ 0i }']], []);
    });

    it("should exec inherits single", function () {
        runTestSet('concept Bar { field g: Bool; invariant $g; } entity Foo provides Bar { field x: Int; } public function main(x: Int): Foo { return Foo{true, x}; }', [['0i', 'Main::Foo{ true, 0i }']], []);
        runTestSet('concept Bar { field g: Bool; } entity Foo provides Bar { field x: Int; invariant $x != 0i; } public function main(x: Int): Foo { return Foo{true, x}; }', [['1i', 'Main::Foo{ true, 1i }']], ['0i']);
        runTestSet('concept Bar { field g: Bool; invariant $g; } entity Foo provides Bar { field x: Int; invariant $x != 0i; } public function main(x: Int): Foo { return Foo{true, x}; }', [['1i', 'Main::Foo{ true, 1i }']], ['0i']);
    });

    it("should exec inherits multiple", function () {
        runTestSet('concept Bar { field g: Bool; invariant $g; } concept Baz { field k: Int; invariant $k != 0i; } entity Foo provides Bar, Baz { field x: Int; invariant $x != 0i; } public function main(x: Int): Foo { return Foo{true, 1i, x}; }', [['1i', 'Main::Foo{ true, 1i, 1i }']], []);
        runTestSet('concept Bar { field g: Bool; invariant $g; } concept Baz { field k: Int; invariant $k != 0i; } entity Foo provides Bar, Baz { field x: Int; invariant $x + $k != 0i; } public function main(x: Int): Foo { return Foo{true, 1i, x}; }', [['1i', 'Main::Foo{ true, 1i, 1i }']], []);
    });
});
