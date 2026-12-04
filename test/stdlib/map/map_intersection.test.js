"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("Map -- intersection", () => {
    it("should ref intersection", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { var m = Map<Int, Bool>{}; ref m.intersection(Set<Int>{z}); return m; }', [['10i', 'Map<Int, Bool>{ }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { var m = Map<Int, Bool>{1i => true, 4i => true, 5i => true}; ref m.intersection(Set<Int>{z, z, 1i}); return m; }', [['1i', 'Map<Int, Bool>{ 1i => true }'], ['5i', 'Map<Int, Bool>{ 1i => true, 5i => true }'], ['11i', 'Map<Int, Bool>{ 1i => true }']], []);
    });

    it("should intersection", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>{3i => true, 4i => true, 5i => true}.intersection(Set<Int>{z, z}); }', [['10i', 'Map<Int, Bool>{ }'], ['3i', 'Map<Int, Bool>{ 3i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>{1i => true, 4i => true, 5i => true}.intersection(Set<Int>{5i, z, 1i}); }', [['1i', 'Map<Int, Bool>{ 1i => true, 5i => true }'], ['4i', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true }']], []);
    });
});
