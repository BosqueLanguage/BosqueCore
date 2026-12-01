"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it, run } from "node:test";

describe ("Set -- intersection", () => {
    it("should ref intersection", function () {
        runTestSet('public function main(z: Int): Set<Int> { var s = Set<Int>{}; ref s.intersection(Set<Int>{z}); return s; }', [['10i', 'Set<Int>{ }']], []);
        runTestSet('public function main(z: Int): Set<Int> { var s = Set<Int>{1i, 4i, 5i}; ref s.intersection(Set<Int>{z, z, z}); return s; }', [['1i', 'Set<Int>{ 1i }'], ['11i', 'Set<Int>{ }'], ['2i', 'Set<Int>{ }']], []);
    });

    it("should intersection", function () {
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::intersection(Set<Int>{}, Set<Int>{z}); }', [['10i', 'Set<Int>{ }']], []);
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::intersection(Set<Int>{}, Set<Int>{}, Set<Int>{}, Set<Int>{}); }', [['10i', 'Set<Int>{ }']], []);
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::intersection(Set<Int>{0i, 1i, 2i, 3i}, Set<Int>{2i, 4i, 1i, 5i, 6i}, Set<Int>{10i, 7i, 1i, 2i, 9i}, Set<Int>{10i, 11i, 2i, 1i}); }', [['10i', 'Set<Int>{ 1i, 2i }']], []);

        runTestSet('public function main(s: Set<Int>): Set<Int> { return Set<Int>::intersection(Set<Int>{1i, 4i, 5i}, s); }', [['Set<Int>{}', 'Set<Int>{ }'], ['Set<Int>{ 0i, 1i, 2i, 3i, 5i, 6i, 7i, 8i, 9i, 10i, 11i, 12i }', 'Set<Int>{ 1i, 5i }']], []);
    });

    it("should intersectionAll", function () {
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::intersectionAll(List<Set<Int>>{Set<Int>{0i, 1i, 2i, 3i}, Set<Int>{2i, 4i, 1i, 5i, 6i}, Set<Int>{10i, 7i, 1i, 2i, 9i}, Set<Int>{10i, 11i, 2i, 1i}}); }', [['10i', 'Set<Int>{ 1i, 2i }']], []);
    });
});
