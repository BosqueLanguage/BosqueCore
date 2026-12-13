"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("Set overlaps", () => {
    it("should do simple overlaps", function () {
        runTestSet('public function main(s: Set<Int>): Bool { return Set<Int>::overlaps(s, Set<Int>{3i, 4i}); }', [['Set<Int>{}', 'false'], ['Set<Int>{3i}', 'true']], []); 
        runTestSet('public function main(s: Set<Int>): Bool { return Set<Int>::overlaps(s, Set<Int>{1i, 2i, 7i}); }', [['Set<Int>{1i}', 'true'], ['Set<Int>{0i, 5i}', 'false'], ['Set<Int>{0i, 9i, 7i}', 'true']], []);
    });
});

describe ("Set disjoint", () => {
    it("should do simple disjoint", function () {
        runTestSet('public function main(s: Set<Int>): Bool { return Set<Int>::disjoint(s, Set<Int>{3i, 4i}); }', [['Set<Int>{}', 'true'], ['Set<Int>{3i}', 'false']], []); 
        runTestSet('public function main(s: Set<Int>): Bool { return Set<Int>::disjoint(s, Set<Int>{1i, 2i, 7i}); }', [['Set<Int>{1i}', 'false'], ['Set<Int>{0i, 5i}', 'true'], ['Set<Int>{0i, 9i, 7i}', 'false']], []);
    });
});

