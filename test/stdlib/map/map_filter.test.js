"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("Map -- filter", () => {
    it("should filter simple map", function () {
        runTestSet('public function main(m: Map<Int, Bool>): Map<Int, Bool> { return m.filter(pred(kv) => kv.value); }', [['Map<Int, Bool>{}', 'Map<Int, Bool>{ }'], ['Map<Int, Bool>{0i => false, 1i => true}', 'Map<Int, Bool>{ 1i => true }'], ['Map<Int, Bool>{0i => false, 1i => true, 2i => false}', 'Map<Int, Bool>{ 1i => true }']], []); 
        runTestSet('public function main(m: Map<Int, Bool>): Map<Int, Bool> { return m.filter(pred(kv) => kv.key > 1i | !kv.value); }', [['Map<Int, Bool>{}', 'Map<Int, Bool>{ }'], ['Map<Int, Bool>{0i => false, 1i => true}', 'Map<Int, Bool>{ 0i => false }'], ['Map<Int, Bool>{0i => false, 1i => true, 2i => false}', 'Map<Int, Bool>{ 0i => false, 2i => false }']], []); 
    });
});

describe ("Map -- ref filter", () => {
    it("should filter simple map", function () {
        runTestSet('public function main(): Map<Int, Bool> { ref m = Map<Int, Bool>{0i => false, 1i => true, 2i => false}; ref m.filter(pred(kv) => kv.key > 1i | !kv.value); return m; }', [[undefined, 'Map<Int, Bool>{ 0i => false, 2i => false }']], []); 
    });
});


