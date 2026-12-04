"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("Map -- difference", () => {
    it("should ref difference", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { var m = Map<Int, Bool>{}; ref m.difference(Set<Int>{z}); return m; }', [['10i', 'Map<Int, Bool>{ }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { var m = Map<Int, Bool>{1i => true, 4i => true, 5i => true}; ref m.difference(Set<Int>{z, z, z}); return m; }', [['1i', 'Map<Int, Bool>{ 4i => true, 5i => true }'], ['11i', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true }']], []);
    });

    it("should difference", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>{3i => true, 4i => true, 5i => true}.difference(Set<Int>{z, z}); }', [['10i', 'Map<Int, Bool>{ 3i => true, 4i => true, 5i => true }'], ['3i', 'Map<Int, Bool>{ 4i => true, 5i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>{1i => true, 4i => true, 5i => true}.difference(Set<Int>{5i, z, 1i}); }', [['1i', 'Map<Int, Bool>{ 4i => true }'], ['4i', 'Map<Int, Bool>{ }']], []);
    });
});
