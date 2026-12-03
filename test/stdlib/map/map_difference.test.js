"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("Map -- difference", () => {
    it("should ref difference", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { var m = Map<Int, Bool>{}; ref m.difference(Set<Int>{z}); return m; }', [['10i', 'Map<Int, Bool>{ }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { var m = Map<Int, Bool>{1i => true, 4i => true, 5i => true}; ref m.difference(Set<Int>{z, z, z}); return m; }', [['1i', 'Map<Int, Bool>{ 4i => true, 5i => true }'], ['11i', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true }']], []);
    });

    it("should difference", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Set<Int>{3i, 4i, 5i}.difference(Set<Int>{z, z}); }', [['10i', 'Set<Int>{ 3i, 4i, 5i }'], ['3i', 'Set<Int>{ 4i, 5i }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Set<Int>{1i, 4i, 5i}.difference(Set<Int>{5i, z, 1i}); }', [['1i', 'Set<Int>{ 4i }'], ['4i', 'Set<Int>{ }']], []);
    });
});
