"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

const foo = 'entity Foo{ field: Bool; function meld(a: Foo, b: Foo): Foo { return a.f & b.f; } }';

describe ("Map -- meld", () => {
    it("should meld", function () {
        runTestSet('public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>{}.meld(Map<Int, Bool>{z => true}); }', [['10i', 'Map<Int, Foo>{ 10i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>{1i => true, 4i => true, 5i => true}.meld(Map<Int, Foo>{z => true, z => true, z => true}); }', [['11i', 'Map<Int, Foo>{ 1i => true, 4i => true, 5i => true, 11i => false }'], ['2i', 'Map<Int, Bool>{ 1i => true, 2i => false, 4i => true, 5i => true }']], ['1i']);
    });

    it("should ref meld", function () {
        runTestSet('public function main(z: Int): Map<Int, Foo> { var s = Map<Int, Foo>{}; ref s.meld(Map<Int, Bool>{z => true}); return s; }', [['10i', 'Map<Int, Bool>{ 10i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Foo> { var s = Map<Int, Foo>{1i => true, 4i => true, 5i => true}; ref s.meld(Map<Int, Bool>{z => true, z => true, z => false}); return s; }', [['11i', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true, 11i => false }'], ['2i', 'Map<Int, Bool>{ 1i => true, 2i => false, 4i => true, 5i => true }']], ['5i']);
    });

    it("should meld", function () {
        runTestSet('public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Bool>{}, Map<Int, Bool>{z => true}); }', [['10i', 'Map<Int, Bool>{ 10i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Bool>{}, Map<Int, Bool>{}, Map<Int, Bool>{}, Map<Int, Bool>{}); }', [['10i', 'Map<Int, Bool>{ }']], []);
        runTestSet('public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Bool>{0i => true, 1i => true, 2i => true, 3i => true}, Map<Int, Bool>{4i => true, 2i => true, 5i => true, 6i => true}, Map<Int, Bool>{10i => true, 7i => true, 8i => true, 9i => true}, Map<Int, Bool>{11i => true, 12i => true}); }', [['10i', 'Map<Int, Bool>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], []);

        runTestSet('public function main(s: Map<Int, Foo>): Map<Int, Foo> { return Map<Int, Bool>::meld(Map<Int, Bool>{1i => true, 4i => true, 5i => true}, s); }', [['Map<Int, Bool>{}', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true }'], ['Map<Int, Bool>{ 0i => true, 2i => true, 3i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }', 'Map<Int, Bool>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], ['Map<Int, Bool>{ 5i => false, 1i => false }']);
    });

    it("should meldAll", function () {
        runTestSet('public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meldAll(List<Map<Int, Bool>>{Map<Int, Bool>{0i => true, 1i => true, 2i => true, 3i => true}, Map<Int, Bool>{4i => true, 5i => true, 3i => true, 6i => true}, Map<Int, Bool>{10i => true, 7i => true, 8i => true, 9i => true}, Map<Int, Bool>{11i => true, 12i => true}}); }', [['10i', 'Map<Int, Bool>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], []);
    });
});
