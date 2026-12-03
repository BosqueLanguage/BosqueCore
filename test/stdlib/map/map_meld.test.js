"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

const foo = 'entity Foo{ field: Bool; function meld(a: Foo, b: Foo): Foo { return a.f & b.f; } }';

describe ("Map -- meld", () => {
    it("should meld", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>{}.meld(Map<Int, Foo>{z => Foo{true}}); }`, [['10i', 'Map<Int, Foo>{ 10i => Main::Foo{ true } }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>{1i => Foo{true}, 4i => Foo{true}, 5i => Foo{true}}.meld(Map<Int, Foo>{z => Foo{false}}); }`, [['11i', 'Map<Int, Foo>{ 1i => Main::Foo{ true }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true }, 11i => Main::Foo{ false } }'], ['2i', 'Map<Int, Foo>{ 1i => Main::Foo{ true }, 2i => Main::Foo{ false }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true } }']], []);
    });

    it("should ref meld", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { var s = Map<Int, Foo>{}; ref s.meld(Map<Int, Foo>{z => Foo{true}}); return s; }`, [['10i', 'Map<Int, Foo>{ 10i => Main::Foo{ true } }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { var s = Map<Int, Foo>{1i => Foo{true}, 4i => Foo{true}, 5i => Foo{true}}; ref s.meld(Map<Int, Foo>{z => Foo{false}}); return s; }`, [['11i', 'Map<Int, Foo>{ 1i => Main::Foo{ true }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true }, 11i => Main::Foo{ false } }'], ['2i', 'Map<Int, Foo>{ 1i => Main::Foo{ true }, 2i => Main::Foo{ false }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true } }']], []);
    });

    it("should meld", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Foo>{}, Map<Int, Foo>{z => Foo{true}}); }`, [['10i', 'Map<Int, Foo>{ 10i => Main::Foo{ true } }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Foo>{}, Map<Int, Foo>{}, Map<Int, Foo>{}, Map<Int, Foo>{}); }`, [['10i', 'Map<Int, Foo>{ }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Foo>{0i => Foo{true}, 1i => Foo{true}, 2i => Foo{true}, 3i => Foo{true}}, Map<Int, Foo>{4i => Foo{true}, 2i => Foo{true}, 5i => Foo{true}, 6i => Foo{true}}, Map<Int, Foo>{10i => Foo{true}, 7i => Foo{true}, 8i => Foo{true}, 9i => Foo{true}}, Map<Int, Foo>{11i => Foo{true}, 12i => Foo{true}}); }`, [['10i', 'Map<Int, Foo>{ 0i => Main::Foo{ true }, 1i => Main::Foo{ true }, 2i => Main::Foo{ true }, 3i => Main::Foo{ true }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true }, 6i => Main::Foo{ true }, 7i => Main::Foo{ true }, 8i => Main::Foo{ true }, 9i => Main::Foo{ true }, 10i => Main::Foo{ true }, 11i => Main::Foo{ true }, 12i => Main::Foo{ true } }']], []);

        runTestSet(`${foo} public function main(s: Map<Int, Foo>): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Foo>{1i => Foo{true}, 4i => Foo{true}, 5i => Foo{true}}, s); }`, [['Map<Int, Foo>{}', 'Map<Int, Foo>{ 1i => true, 4i => true, 5i => true }'], ['Map<Int, Foo>{ 0i => true, 2i => true, 3i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }', 'Map<Int, Foo>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], ['Map<Int, Foo>{ 5i => false, 1i => false }']);
    });

    it("should meldAll", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meldAll(List<Map<Int, Foo>>{Map<Int, Foo>{0i => Foo{true}, 1i => Foo{true}, 2i => Foo{true}, 3i => Foo{true}}, Map<Int, Foo>{4i => Foo{true}, 5i => Foo{true}, 3i => Foo{true}, 6i => Foo{true}}, Map<Int, Foo>{10i => Foo{true}, 7i => Foo{true}, 8i => Foo{true}, 9i => Foo{true}}, Map<Int, Foo>{11i => Foo{true}, 12i => Foo{true}}}); }`, [['10i', 'Map<Int, Foo>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], []);
    });
});
