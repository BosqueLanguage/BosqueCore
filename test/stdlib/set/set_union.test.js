"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it, run } from "node:test";

describe ("Set -- union", () => {
    it("should union", function () {
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>{}.union(Set<Int>{z}); }', [['10i', 'Set<Int>{ 10i }']], []);
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>{1i, 4i, 5i}.union(Set<Int>{z, z, z}); }', [['1i', 'Set<Int>{ 1i, 4i, 5i }'], ['11i', 'Set<Int>{ 1i, 4i, 5i, 11i }'], ['2i', 'Set<Int>{ 1i, 2i, 4i, 5i }']], []);
    });

    it("should ref union", function () {
        runTestSet('public function main(z: Int): Set<Int> { var s = Set<Int>{}; ref s.union(Set<Int>{z}); return s; }', [['10i', 'Set<Int>{ 10i }']], []);
        runTestSet('public function main(z: Int): Set<Int> { var s = Set<Int>{1i, 4i, 5i}; ref s.union(Set<Int>{z, z, z}); return s; }', [['1i', 'Set<Int>{ 1i, 4i, 5i }'], ['11i', 'Set<Int>{ 1i, 4i, 5i, 11i }'], ['2i', 'Set<Int>{ 1i, 2i, 4i, 5i }']], []);
    });

    it("should union", function () {
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::union(Set<Int>{}, Set<Int>{z}); }', [['10i', 'Set<Int>{ 10i }']], []);
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::union(Set<Int>{}, Set<Int>{}, Set<Int>{}, Set<Int>{}); }', [['10i', 'Set<Int>{ }']], []);
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::union(Set<Int>{0i, 1i, 2i, 3i}, Set<Int>{2i, 4i, 5i, 6i}, Set<Int>{10i, 7i, 8i, 9i}, Set<Int>{10i, 11i, 12i}); }', [['10i', 'Set<Int>{ 0i, 1i, 2i, 3i, 4i, 5i, 6i, 7i, 8i, 9i, 10i, 11i, 12i }']], []);

        runTestSet('public function main(s: Set<Int>): Set<Int> { return Set<Int>::union(Set<Int>{1i, 4i, 5i}, s); }', [['Set<Int>{}', 'Set<Int>{ 1i, 4i, 5i }'], ['Set<Int>{ 0i, 1i, 2i, 3i, 5i, 6i, 7i, 8i, 9i, 10i, 11i, 12i }', 'Set<Int>{ 0i, 1i, 2i, 3i, 4i, 5i, 6i, 7i, 8i, 9i, 10i, 11i, 12i }']], []);
    });

    it("should unionAll", function () {
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::unionAll(List<Set<Int>>{Set<Int>{0i, 1i, 2i, 3i}, Set<Int>{2i, 4i, 5i, 6i}, Set<Int>{10i, 7i, 8i, 9i}, Set<Int>{10i, 11i, 12i}}); }', [['10i', 'Set<Int>{ 0i, 1i, 2i, 3i, 4i, 5i, 6i, 7i, 8i, 9i, 10i, 11i, 12i }']], []);
    });
});
