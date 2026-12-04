"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("Map -- disjointunion", () => {
    it("should disjointunion", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>{}.disjointunion(Map<Int, Bool>{z => true}); }', [['10i', 'Map<Int, Bool>{ 10i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>{1i => true, 4i => true, 5i => true}.disjointunion(Map<Int, Bool>{z => true, z => true, z => true}); }', [['11i', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true, 11i => true }'], ['2i', 'Map<Int, Bool>{ 1i => true, 2i => true, 4i => true, 5i => true }']], ['1i']);
    });

    it("should ref disjointunion", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { var s = Map<Int, Bool>{}; ref s.disjointunion(Map<Int, Bool>{z => true}); return s; }', [['10i', 'Map<Int, Bool>{ 10i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { var s = Map<Int, Bool>{1i => true, 4i => true, 5i => true}; ref s.disjointunion(Map<Int, Bool>{z => true, z => true, z => true}); return s; }', [['11i', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true, 11i => true }'], ['2i', 'Map<Int, Bool>{ 1i => true, 2i => true, 4i => true, 5i => true }']], ['5i']);
    });

    it("should disjointunion", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>::disjointunion(Map<Int, Bool>{}, Map<Int, Bool>{z => true}); }', [['10i', 'Map<Int, Bool>{ 10i => true }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>::disjointunion(Map<Int, Bool>{}, Map<Int, Bool>{}, Map<Int, Bool>{}, Map<Int, Bool>{}); }', [['10i', 'Map<Int, Bool>{ }']], []);
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>::disjointunion(Map<Int, Bool>{0i => true, 1i => true, 2i => true, 3i => true}, Map<Int, Bool>{4i => true, 5i => true, 6i => true}, Map<Int, Bool>{10i => true, 7i => true, 8i => true, 9i => true}, Map<Int, Bool>{11i => true, 12i => true}); }', [['10i', 'Map<Int, Bool>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], []);

        runTestSet('public function main(s: Map<Int, Bool>): Map<Int, Bool> { return Map<Int, Bool>::disjointunion(Map<Int, Bool>{1i => true, 4i => true, 5i => true}, s); }', [['Map<Int, Bool>{}', 'Map<Int, Bool>{ 1i => true, 4i => true, 5i => true }'], ['Map<Int, Bool>{ 0i => true, 2i => true, 3i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }', 'Map<Int, Bool>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], ['Map<Int, Bool>{1i => true, 4i => true}']);
    });

    it("should disjointunionAll", function () {
        runTestSet('public function main(z: Int): Map<Int, Bool> { return Map<Int, Bool>::disjointunionAll(List<Map<Int, Bool>>{Map<Int, Bool>{0i => true, 1i => true, 2i => true, 3i => true}, Map<Int, Bool>{4i => true, 5i => true, 6i => true}, Map<Int, Bool>{10i => true, 7i => true, 8i => true, 9i => true}, Map<Int, Bool>{11i => true, 12i => true}}); }', [['10i', 'Map<Int, Bool>{ 0i => true, 1i => true, 2i => true, 3i => true, 4i => true, 5i => true, 6i => true, 7i => true, 8i => true, 9i => true, 10i => true, 11i => true, 12i => true }']], []);
    });
});
