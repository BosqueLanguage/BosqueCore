"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("List -- mapreduce op", () => {
    it("should mapreduce list", function () {
        runTestSet(`public function main(z: Int): Bool { return List<Int>{}.mapreduce<Bool>(fn(v: Int) => v >= 1i, fn(acc: Bool, v: Bool) => acc & v, true); }`, [['1i', 'true']], []);  
        runTestSet(`public function main(z: Int): Bool { return List<Int>{1i, z, 3i}.mapreduce<Bool>(fn(v: Int) => v >= 1i, fn(acc: Bool, v: Bool) => acc & v, true); }`, [['1i', 'true'], ['0i', 'false']], []);  
    });

    it("should mapreduce index list", function () {
        runTestSet(`public function main(): Bool { return List<Nat>{}.mapreduceIndex<Bool>(fn(v: Nat, n: Nat) => v >= n, fn(acc: Bool, v: Bool) => acc & v, true); }`, [[undefined, 'true']], []);  
        runTestSet(`public function main(z: Nat): Bool { return List<Nat>{1n, z, 3n}.mapreduceIndex<Bool>(fn(v: Nat, n: Nat) => v <= n, fn(acc: Bool, v: Bool) => acc | v, false); }`, [['0n', 'true'], ['2n', 'false']], []);  
    });
}); 

describe ("List -- flatmap basic", () => {
    it("should do simple flatmap", function () {
        runTestSet('public function main(z: Int): List<Bool> { return List<Int>{1i, z, 5i}.flatmap<Bool>(fn(x) => List<Bool>{ x == 1i, x >= 0i }); }', [['1i', 'List<Bool>{ true, true, true, true, false, true }'], ['-1i', 'List<Bool>{ true, true, false, false, false, true }']], []);
    });

    it("should do simple flatmapIdx", function () {
        runTestSet('public function main(z: Nat): List<Nat> { return List<Nat>{1n, z, 5n}.flatmapIdx<Nat>(fn(x, i) => List<Nat>{ x, i, x + i }); }', [['3n', 'List<Nat>{ 1n, 0n, 1n, 3n, 1n, 4n, 5n, 2n, 7n }']], []);
    });
});

describe ("List -- unionmap basic", () => {
    it("should do simple unionmap", function () {
        runTestSet('public function main(z: Int): Set<Int> { return List<Int>{1i, z, 5i}.unionmap<Int>(fn(x) => Set<Int>{ x }); }', [['1i', 'Set<Int>{ 1i, 5i }'], ['3i', 'Set<Int>{ 1i, 3i, 5i }']], []);
    });
});

describe ("List -- intersectmap basic", () => {
    it("should do simple intersectmap", function () {
        runTestSet('public function main(z: Int): Set<Int> { return List<Int>{1i, z}.intersectmap<Int>(fn(x) => Set<Int>{ x }); }', [['1i', 'Set<Int>{ 1i }'], ['3i', 'Set<Int>{ }']], []);
    });
});

describe ("List -- disjointunionmap basic", () => {
    it("should do simple disjointunionmap", function () {
        runTestSet('public function main(z: Int): Map<Int, Int> { return List<Int>{1i, z, 5i}.disjointunionmap<Int, Int>(fn(x) => Map<Int, Int>{ x => x + 1i }); }', [['3i', 'Map<Int, Int>{ 1i => 2i, 3i => 4i, 5i => 6i }']], ['1i']);
    });
});

describe ("List -- mergemap basic", () => {
    it("should do simple mergemap", function () {
        runTestSet('public function main(z: Int): Map<Int, Int> { return List<Int>{1i, z, 5i}.mergemap<Int, Int>(fn(x) => Map<Int, Int>{ x => x + 1i }); }', [['1i', 'Map<Int, Int>{ 1i => 2i, 5i => 6i }'], ['3i', 'Map<Int, Int>{ 1i => 2i, 3i => 4i, 5i => 6i }']], []);
    });
});

const foo = 'entity Foo{ field f: Bool; function meld(a: Foo, b: Foo): Foo { return Foo{a.f & b.f}; } }';

describe ("List -- meldmap basic", () => {
    it("should do simple meldmap", function () {
        runTestSet(`${foo} public function main(s: Map<Int, Foo>): Map<Int, Foo> { return List<Foo>{ Foo{true}, Foo{true} }.meldmap<Int, Foo>(fn(x) => Map<Int, Foo>{ 1i => x }); }`, [['Map<Int, Main::Foo>{ 1i => Main::Foo{ true } }', 'Map<Int, Main::Foo>{ 1i => Main::Foo{ true } }']], []);
    });
});
