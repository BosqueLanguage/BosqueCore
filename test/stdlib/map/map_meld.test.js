"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

const foo = 'entity Foo{ field f: Bool; function meld(a: Foo, b: Foo): Foo { return Foo{a.f & b.f}; } }';

describe ("Map -- meld", () => {
    it("should meld", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>{}.meld(Map<Int, Foo>{z => Foo{true}}); }`, [['10i', 'Map<Int, Main::Foo>{ 10i => Main::Foo{ true } }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>{1i => Foo{true}, 4i => Foo{true}, 5i => Foo{true}}.meld(Map<Int, Foo>{z => Foo{false}}); }`, [['11i', 'Map<Int, Main::Foo>{ 1i => Main::Foo{ true }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true }, 11i => Main::Foo{ false } }'], ['2i', 'Map<Int, Main::Foo>{ 1i => Main::Foo{ true }, 2i => Main::Foo{ false }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true } }']], []);
    });

    it("should ref meld", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { var s = Map<Int, Foo>{}; ref s.meld(Map<Int, Foo>{z => Foo{true}}); return s; }`, [['10i', 'Map<Int, Main::Foo>{ 10i => Main::Foo{ true } }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { var s = Map<Int, Foo>{1i => Foo{true}, 4i => Foo{true}, 5i => Foo{true}}; ref s.meld(Map<Int, Foo>{z => Foo{false}}); return s; }`, [['11i', 'Map<Int, Main::Foo>{ 1i => Main::Foo{ true }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true }, 11i => Main::Foo{ false } }'], ['2i', 'Map<Int, Main::Foo>{ 1i => Main::Foo{ true }, 2i => Main::Foo{ false }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true } }']], []);
    });

    it("should meld", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Foo>{}, Map<Int, Foo>{z => Foo{true}}); }`, [['10i', 'Map<Int, Main::Foo>{ 10i => Main::Foo{ true } }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Foo>{}, Map<Int, Foo>{}, Map<Int, Foo>{}, Map<Int, Foo>{}); }`, [['10i', 'Map<Int, Main::Foo>{ }']], []);
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meld(Map<Int, Foo>{0i => Foo{true}, 1i => Foo{true}, 2i => Foo{true}, 3i => Foo{true}}, Map<Int, Foo>{4i => Foo{true}, 2i => Foo{true}, 5i => Foo{true}, 6i => Foo{true}}, Map<Int, Foo>{10i => Foo{true}, 7i => Foo{true}, 8i => Foo{true}, 9i => Foo{true}}, Map<Int, Foo>{11i => Foo{true}, 12i => Foo{true}}); }`, [['10i', 'Map<Int, Main::Foo>{ 0i => Main::Foo{ true }, 1i => Main::Foo{ true }, 2i => Main::Foo{ true }, 3i => Main::Foo{ true }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true }, 6i => Main::Foo{ true }, 7i => Main::Foo{ true }, 8i => Main::Foo{ true }, 9i => Main::Foo{ true }, 10i => Main::Foo{ true }, 11i => Main::Foo{ true }, 12i => Main::Foo{ true } }']], []);
    });

    it("should meldAll", function () {
        runTestSet(`${foo} public function main(z: Int): Map<Int, Foo> { return Map<Int, Foo>::meldAll(List<Map<Int, Foo>>{Map<Int, Foo>{0i => Foo{true}, 1i => Foo{true}, 2i => Foo{true}, 3i => Foo{true}}, Map<Int, Foo>{4i => Foo{true}, 5i => Foo{true}, 3i => Foo{true}, 6i => Foo{true}}, Map<Int, Foo>{10i => Foo{true}, 7i => Foo{true}, 8i => Foo{true}, 9i => Foo{true}}, Map<Int, Foo>{11i => Foo{true}, 12i => Foo{true}}}); }`, [['10i', 'Map<Int, Main::Foo>{ 0i => Main::Foo{ true }, 1i => Main::Foo{ true }, 2i => Main::Foo{ true }, 3i => Main::Foo{ true }, 4i => Main::Foo{ true }, 5i => Main::Foo{ true }, 6i => Main::Foo{ true }, 7i => Main::Foo{ true }, 8i => Main::Foo{ true }, 9i => Main::Foo{ true }, 10i => Main::Foo{ true }, 11i => Main::Foo{ true }, 12i => Main::Foo{ true } }']], []);
    });
});
