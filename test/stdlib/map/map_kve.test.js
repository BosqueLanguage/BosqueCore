"use strict";

import { runTestSet } from "../../../bin/test/stdlib/stdlib_nf.js";
import { describe, it } from "node:test";

describe ("Map -- keys, values, entries", () => {
    it("should keys list", function () {
        runTestSet('public function main(m: Map<Int, Bool>): List<Int> { return m.keyList(); }', [['Map<Int, Bool>{}', 'List<Int>{ }'], ['Map<Int, Bool>{ 1i => true }', 'List<Int>{ 1i }'], ['Map<Int, Bool>{ 2i => true, 1i => true, 3i => false }', 'List<Int>{ 1i, 2i, 3i }']], []);
    });

    it("should keys set", function () {
        runTestSet('public function main(m: Map<Int, Bool>): Set<Int> { return m.keySet(); }', [['Map<Int, Bool>{}', 'Set<Int>{ }'], ['Map<Int, Bool>{ 1i => true }', 'Set<Int>{ 1i }'], ['Map<Int, Bool>{ 2i => true, 1i => true, 3i => false }', 'Set<Int>{ 1i, 2i, 3i }']], []);
    });

    it("should values", function () {
        runTestSet('public function main(m: Map<Int, Bool>): List<Bool> { return m.values(); }', [['Map<Int, Bool>{}', 'List<Bool>{ }'], ['Map<Int, Bool>{ 1i => true }', 'List<Bool>{ true }'], ['Map<Int, Bool>{ 2i => false, 1i => true, 3i => false }', 'List<Bool>{ true, false, false }']], []);
    });

    it("should entries", function () {
        runTestSet('public function main(m: Map<Int, Bool>): List<MapEntry<Int, Bool>> { return m.entries(); }', [['Map<Int, Bool>{}', 'List<MapEntry<Int, Bool>>{ }'], ['Map<Int, Bool>{ 1i => true }', 'List<MapEntry<Int, Bool>>{ MapEntry<Int, Bool>{ 1i, true } }'], ['Map<Int, Bool>{ 2i => false, 1i => true, 3i => false }', 'List<MapEntry<Int, Bool>>{ MapEntry<Int, Bool>{ 1i, true }, MapEntry<Int, Bool>{ 2i, false }, MapEntry<Int, Bool>{ 3i, false } }']], []);
    });
});
