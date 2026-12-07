/* node test.js: checks core.js against the examples of the guide. */
'use strict';
const assert = require('assert');
const B = require('./core.js');

/* Example 3 of chapter 1: A, n, A[n] */
const expansions = [
  ['(0,0)(1,1)', 2, '(0)(1)(2)'],
  ['(0,0)(1,1)', 1, '(0)(1)'],
  ['(0,0,0)(1,1,1)', 2, '(0,0)(1,1)(2,2)'],
  ['(0,0)(1,1)(2,2)', 2, '(0,0)(1,1)(2,1)(3,1)'],
  ['(0,0)(1,1)(2,1)', 2, '(0,0)(1,1)(2,0)(3,1)(4,0)(5,1)'],
  ['(0)(1)(1)', 3, '(0)(1)(0)(1)(0)(1)(0)(1)'],
  ['(0)(1)', 3, '()()()()'],
  ['(0,0,0)(1,1,1)(2,2,1)(3,1,0)', 2, '(0,0,0)(1,1,1)(2,2,1)(3,0,0)(4,1,1)(5,2,1)(6,0,0)(7,1,1)(8,2,1)'],
];
for (const [a, n, want] of expansions) {
  assert.strictEqual(B.format(B.expand(B.parse(a), n)), want, `${a}[${n}]`);
}

/* Example 2 of chapter 1: the parents of (0,0,0)(1,1,1)(2,2,1)(3,1,0) */
assert.deepStrictEqual(B.parents(B.parse('(0,0,0)(1,1,1)(2,2,1)(3,1,0)')), [
  [-1, 0, 1, 2],
  [-1, 0, 1, 0],
  [-1, 0, 0, -1],
]);

/* Example 4 of chapter 1: E_{h+1}[1] = E_h */
for (let h = 0; h < 5; h++) {
  assert.ok(B.equal(B.expand(B.seed(h + 1), 1), B.seed(h)));
}

/* Example 1 of chapter 1: trim */
assert.strictEqual(B.format(B.trim(B.parse('(0,0)(1,0)(2,0)'))), '(0)(1)(2)');
assert.strictEqual(B.format(B.trim(B.parse('(0)(0)(0)'))), '()()()');

/* the numbers are a bijection */
for (let n = 0n; n < 2000n; n++) {
  const { h1, path } = B.decodeNumber(n);
  assert.strictEqual(B.encodePath(h1, path), n);
}

/* generated and not generated arrays */
const generated = ['∅', '()', '()()', '(0)(1)(1)', '(0,0)(1,1)(2,0)(1,1)', '(0,0,0)(1,1,1)(2,0,0)(1,1,1)', '(0,0,0)(1,1,1)'];
for (const a of generated) assert.strictEqual(B.convert(a).search.found, true, a);
const notGenerated = ['(1)', '(0)(2)', '(0,0)(1,2)', '(0,0)(0,1)'];
for (const a of notGenerated) assert.strictEqual(B.convert(a).search.found, false, a);

console.log('ok');
