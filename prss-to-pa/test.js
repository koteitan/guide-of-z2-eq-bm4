/* node test.js: checks core.js against the examples of the PA and PrSS guide. */
'use strict';
const assert = require('assert');
const P = require('./core.js');

/* Example 1 of chapter 1: A, n, A[n] */
const expansions = [
  ['(0)(1)(2)', 2, '(0)(1)(1)(1)'],
  ['(0)(1)(1)', 2, '(0)(1)(0)(1)(0)(1)'],
  ['(0)(1)', 3, '(0)(0)(0)(0)'],
  ['(0)(1)(2)(3)', 1, '(0)(1)(2)(2)'],
  ['(0)(1)(2)(2)', 2, '(0)(1)(2)(1)(2)(1)(2)'],
  ['(0)(0)(0)', 5, '(0)(0)'],
];
for (const [a, n, want] of expansions) {
  assert.strictEqual(P.format(P.expand(P.parse(a), n)), want, `${a}[${n}]`);
}

/* Example 2 of chapter 1: T_{m+1}[0] = T_m */
for (let m = 0; m < 6; m++) assert.ok(P.equal(P.expand(P.seed(m + 1), 0), P.seed(m)));

/* input forms */
for (const s of ['(0)(1)(2)(1)', ' (0) (1)(2) (1) ', '(0,1,2,1)', '0,1,2,1', '0 1 2 1', ' ( 0 , 1 , 2 , 1 ) ']) {
  assert.strictEqual(P.format(P.parse(s)), '(0)(1)(2)(1)', s);
}
assert.strictEqual(P.format(P.parse('(5)')), '(5)');
for (const s of ['∅', '()', '']) assert.strictEqual(P.format(P.parse(s)), '∅', s);
for (const [s, term] of [['(0)(a)(2)', 2], ['(0)(1)x(2)', 3], ['(0)(1,2)', 2]]) {
  assert.throws(() => P.parse(s), (e) => e.key === 'syntax' && e.info.term === term, s);
}

/* the numbers are a bijection */
for (let n = 0n; n < 2000n; n++) {
  const { m, path } = P.decodeNumber(n);
  assert.strictEqual(P.encodePath(m, path), n);
}

/* generated and not generated sequences */
for (const a of ['∅', '(0)', '(0)(0)(0)', '(0)(1)(2)(1)', '(0)(1)(1)', '(0)(1)(1)(0)', '(0)(1)(2)(3)(0)(1)(2)']) {
  assert.strictEqual(P.convert(a).search.found, true, a);
}
for (const a of ['(1)', '(0)(2)', '(0)(1)(3)', '(1)(0)', '(0)(1)(2)(0)(1)(2)(3)']) {
  assert.strictEqual(P.convert(a).search.found, false, a);
}

/* the certificate of (0)(1)(1)(0) */
const r = P.convert('(0)(1)(1)(0)');
assert.deepStrictEqual([r.search.m, r.search.path.join(',')], [2, '2,1,0,0']);

console.log('ok');
