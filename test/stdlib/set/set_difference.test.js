"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it, run } from "node:test";

describe ("Set -- difference", () => {
    it("should ref difference", function () {
        runTestSet('public function main(z: Int): Set<Int> { var s = Set<Int>{}; ref s.difference(Set<Int>{z}); return s; }', [['10i', 'Set<Int>{ }']], []);
        runTestSet('public function main(z: Int): Set<Int> { var s = Set<Int>{1i, 4i, 5i}; ref s.difference(Set<Int>{z, z, z}); return s; }', [['1i', 'Set<Int>{ 4i, 5i }'], ['11i', 'Set<Int>{ 1i, 4i, 5i }']], []);
    });

    it("should difference", function () {
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::difference(Set<Int>{3i, 4i, 5i}, Set<Int>{z, z}); }', [['10i', 'Set<Int>{ 3i, 4i, 5i }'], ['3i', 'Set<Int>{ 4i, 5i }']], []);
        runTestSet('public function main(z: Int): Set<Int> { return Set<Int>::difference(Set<Int>{1i, 4i, 5i}, Set<Int>{5i, z, 1i}); }', [['1i', 'Set<Int>{ 4i }'], ['4i', 'Set<Int>{ }']], []);
    });
});
