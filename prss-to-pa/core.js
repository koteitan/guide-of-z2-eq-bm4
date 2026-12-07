/* core.js: from a sequence of PrSS to the sentence WF_A of PA.
 *
 * The sequences, the expansion and the seeds follow chapter 1 of the PA and PrSS guide.
 * The sentence follows the shape of φ_h of chapters 7 and 10 of the main guide,
 * moved to PA and PrSS. The guides do not contain this construction.
 * Works in a browser (globalThis.PrssToPa) and in Node (module.exports).
 */
(function (root) {
  'use strict';

  class InputError extends Error {
    constructor(key, info) {
      super(key);
      this.key = key;
      this.info = info || {};
    }
  }

  /* ---------- sequences (chapter 1, section 1.1) ---------- */

  /* Accepts (0)(1)(2)(1), and also (0,1,2,1), 0,1,2,1 and 0 1 2 1.
   * The empty sequence is ∅, () or nothing. */
  function parse(text) {
    const s = text.trim();
    if (s === '' || s === '∅' || /^\(\s*\)$/.test(s)) return [];
    let parts;
    if (/\)\s*\(/.test(s)) {
      /* (a)(b)(c): one term in each pair of parentheses */
      parts = [];
      for (const tok of s.match(/\([^()]*\)|[^()\s]+|[()]/g)) {
        if (!/^\(.*\)$/.test(tok)) throw new InputError('syntax', { term: parts.length + 1 });
        parts.push(tok.slice(1, -1).trim());
      }
    } else {
      let t = s;
      if (t.startsWith('(') && t.endsWith(')')) t = t.slice(1, -1).trim();
      parts = t.split(/\s*,\s*|\s+/);
    }
    return parts.map((x, i) => {
      if (!/^[0-9]+$/.test(x)) throw new InputError('syntax', { term: i + 1 });
      const v = Number(x);
      if (!Number.isSafeInteger(v) || v > 1e6) throw new InputError('big', {});
      return v;
    });
  }

  /* (a_0, a_1, ..., a_{l-1}) is written (a_0)(a_1)...(a_{l-1}); the empty sequence is ∅. */
  function format(A) {
    if (A.length === 0) return '∅';
    return A.map((x) => '(' + x + ')').join('');
  }

  function equal(A, B) {
    if (A.length !== B.length) return false;
    for (let i = 0; i < A.length; i++) if (A[i] !== B[i]) return false;
    return true;
  }

  /* par(i) (Definition 2), or -1 */
  function parent(A, i) {
    for (let j = i - 1; j >= 0; j--) if (A[j] < A[i]) return j;
    return -1;
  }

  /* ---------- expansion (Definition 3) ---------- */

  function expand(A, n) {
    if (A.length === 0) return [];
    const c = A.length - 1;
    const b = parent(A, c);
    if (b < 0) return A.slice(0, c);
    const out = A.slice(0, b);
    const B0 = A.slice(b, c);
    for (let q = 0; q <= n; q++) for (const x of B0) out.push(x);
    return out;
  }

  /* ---------- seeds and generated sequences (section 1.2) ---------- */

  /* T_m = (0, 1, ..., m) */
  function seed(m) {
    return Array.from({ length: m + 1 }, (_, i) => i);
  }

  function lexCompare(A, B) {
    const l = Math.min(A.length, B.length);
    for (let i = 0; i < l; i++) if (A[i] !== B[i]) return A[i] < B[i] ? -1 : 1;
    if (A.length === B.length) return 0;
    return A.length < B.length ? -1 : 1;
  }

  function firstDiff(A, B) {
    const l = Math.min(A.length, B.length);
    for (let i = 0; i < l; i++) if (A[i] !== B[i]) return i;
    return l;
  }

  /* Search for T_m[s_0][s_1]...[s_{k-1}] = A with m = (the largest term of A) + 1,
   * and m = 0 for the empty sequence. The search is the same as in bms-to-z2:
   * the least index n with X[n] >= A (lexicographic), then cut X after the
   * first term where X differs from A (by expansions with index 0).
   *
   * found: true  -> the path is a certificate; it is replayed by convert().
   * found: false -> A is not generated, if (1) the PrSS relation and the
   *                 lexicographic order agree on generated sequences and
   *                 (2) every generated sequence with largest term M is below T_{M+1}.
   * found: null  -> the step limit was reached. */
  function findPath(A, maxSteps) {
    const limit = maxSteps || 200000;
    const m = A.length === 0 ? 0 : Math.max(...A) + 1;
    let X = seed(m);
    const path = [];
    let steps = 0;
    for (;;) {
      if (equal(X, A)) return { found: true, m, path, steps };
      if (lexCompare(X, A) <= 0) return { found: false, steps };
      const hasParent = X.length > 0 && parent(X, X.length - 1) >= 0;
      let chosen = null;
      for (let n = 0; ; n++) {
        if (++steps > limit) return { found: null, steps };
        const Y = expand(X, n);
        if (lexCompare(Y, A) >= 0) {
          chosen = { n, Y };
          break;
        }
        if (!hasParent) break;
        if (firstDiff(Y, A) < Y.length) break;
      }
      if (!chosen) return { found: false, steps };
      path.push(chosen.n);
      X = chosen.Y;
      const j = firstDiff(X, A);
      while (X.length > j + 1) {
        if (++steps > limit) return { found: null, steps };
        X = expand(X, 0);
        path.push(0);
      }
    }
  }

  function replay(m, path) {
    let X = seed(m);
    for (const n of path) X = expand(X, n);
    return X;
  }

  /* ---------- numbers ---------- */

  function pair(x, y) {
    const s = x + y;
    return (s * (s + 1n)) / 2n + y;
  }

  function unpair(z) {
    let lo = 0n;
    let hi = 1n;
    while ((hi * (hi + 1n)) / 2n <= z) hi *= 2n;
    while (lo < hi) {
      const mid = (lo + hi + 1n) / 2n;
      if ((mid * (mid + 1n)) / 2n <= z) lo = mid;
      else hi = mid - 1n;
    }
    const y = z - (lo * (lo + 1n)) / 2n;
    return [lo - y, y];
  }

  function seqCode(s) {
    let t = -1n;
    let code = 0n;
    for (const x of s) {
      t += BigInt(x) + 1n;
      code += 1n << t;
    }
    return code;
  }

  function seqDecode(code) {
    const s = [];
    let prev = -1;
    let t = 0;
    let z = code;
    while (z > 0n) {
      if (z & 1n) {
        s.push(t - prev - 1);
        prev = t;
      }
      z >>= 1n;
      t++;
    }
    return s;
  }

  /* n = π(m, ⟨s⟩) ↦ dec(n) = T_m[s_0][s_1]... */
  function encodePath(m, path) {
    return pair(BigInt(m), seqCode(path));
  }

  function decodeNumber(n) {
    const [x, y] = unpair(n);
    return { m: Number(x), path: seqDecode(y) };
  }

  /* ---------- terms and formulas ---------- */

  const SUB = '₀₁₂₃₄₅₆₇₈₉';
  function sub(n) {
    return String(n).replace(/[0-9]/g, (d) => SUB[d]);
  }

  function numeral(n) {
    if (n <= 6n) return 'S'.repeat(Number(n)) + '0';
    const t = '(SS0·' + numeral(n >> 1n) + ')';
    return (n & 1n) ? 'S' + t : t;
  }

  function isAtomicTerm(t) {
    return /^S*0$/.test(t) || /^[A-Za-z][A-Za-z0-9₀-₉]*$/.test(t);
  }

  function succ(t) {
    return isAtomicTerm(t) ? 'S' + t : 'S(' + t + ')';
  }

  const ORDER = ['lt', 'pair', 'beta', 'act', 'raw', 'path', 'phi', 'norm'];
  const PARAMS = {
    lt: ['x', 'y'],
    pair: ['u', 'v', 'd'],
    beta: ['c', 'i', 'v'],
    act: ['x'],
    raw: ['y', 'x'],
    path: ['y', 'x'],
    phi: ['y', 'x'],
    norm: ['m', 'a'],
  };
  const ATOMIC = new Set(['act', 'norm']);

  function generator(inline) {
    let counter = 0;
    const fv = (base) => base + sub(++counter);

    const REF = {
      lt: (x, y) => `${x} < ${y}`,
      pair: (u, v, d) => `⟨${u}, ${v}⟩ = ${d}`,
      beta: (c, i, v) => `β(${c}, ${i}) = ${v}`,
      act: (x) => `act(${x})`,
      raw: (y, x) => `raw(${y}, ${x})`,
      path: (y, x) => `Path(${y}, ${x})`,
      phi: (y, x) => `φ(${y}, ${x})`,
      norm: (m, a) => `Norm(${m}, ${a})`,
    };

    function call(name, ...args) {
      if (!inline) return REF[name](...args);
      const body = DEF[name](...args);
      return ATOMIC.has(name) ? body : '(' + body + ')';
    }

    const forallLt = (v, bound, body) => `∀${v} (${call('lt', v, bound)} → ${body})`;

    const DEF = {
      /* x < y abbreviates ∃d (x + Sd = y) (section 2.1) */
      lt: (x, y) => {
        const d = fv('d');
        return `∃${d} (${x} + ${succ(d)} = ${y})`;
      },
      pair: (u, v, d) => `SS0·${d} = (${u} + ${v})·S(${u} + ${v}) + SS0·${v}`,
      beta: (c, i, v) => {
        const c1 = fv('c');
        const c2 = fv('c');
        const q = fv('q');
        const m = `S(${succ(i)}·${c2})`;
        return `∃${c1} ∃${c2} ∃${q} (${call('pair', c1, c2, c)} ∧ ${c1} = ${q}·${m} + ${v} ∧ ${call('lt', v, m)})`;
      },
      /* x is active: norm(x) = x */
      act: (x) => `γ_norm(${x}, ${x})`,
      /* dec(y) = dec(x)[k] ≠ dec(x) for some k */
      raw: (y, x) => {
        const k = fv('k');
        return `∃${k} γ_exp(${y}, ${x}, ${k}, S0)`;
      },
      path: (y, x) => {
        const n = fv('n');
        const c = fv('c');
        const i = fv('i');
        const v = fv('v');
        const v2 = fv('v');
        return (
          `∃${n} ∃${c} (¬ ${n} = 0 ∧ ${call('beta', c, '0', y)} ∧ ${call('beta', c, n, x)} ∧ ` +
          forallLt(i, n, `∃${v} ∃${v2} (${call('beta', c, i, v)} ∧ ${call('beta', c, succ(i), v2)} ∧ ${call('raw', v, v2)})`) +
          ')'
        );
      },
      phi: (y, x) =>
        `(¬${call('act', y)} ∧ ¬${call('act', x)} ∧ ${call('lt', y, x)}) ∨ ` +
        `(¬${call('act', y)} ∧ ${call('act', x)}) ∨ ` +
        `(${call('act', y)} ∧ ${call('act', x)} ∧ ${call('path', y, x)})`,
      norm: (m, a) => `γ_norm(${m}, ${a})`,
    };

    /* WF_A: ∀a (norm(n₀) = a → (the minimum principle for P below a)) */
    function sentence(n0) {
      const N = inline ? numeral(n0) : 'n̄₀';
      return (
        `∀a (${call('norm', N, 'a')} → (∃n (n ∈ P ∧ ${call('phi', 'n', 'a')}) → ` +
        `∃x (x ∈ P ∧ ${call('phi', 'x', 'a')} ∧ ∀y ((${call('phi', 'y', 'x')} ∧ ${call('phi', 'y', 'a')}) → ¬ y ∈ P))))`
      );
    }

    function definitions() {
      return ORDER.map((name) => {
        counter = 0;
        return { name, head: REF[name](...PARAMS[name]), body: DEF[name](...PARAMS[name]) };
      });
    }

    /* Min(φ) of Definition 6 of chapter 2; WF_A restricts it to the elements before a */
    function minimum() {
      return {
        head: 'Min(φ)',
        body: `∃n (n ∈ P) → ∃x (x ∈ P ∧ ∀y (${call('phi', 'y', 'x')} → ¬ y ∈ P))`,
      };
    }

    return { sentence, definitions, minimum };
  }

  /* ---------- the whole conversion ---------- */

  function convert(text, maxSteps) {
    const A = parse(text);
    const search = findPath(A, maxSteps);
    const result = { A, search };
    if (search.found !== true) return result;
    if (!equal(replay(search.m, search.path), A)) throw new Error('certificate check failed');
    const n0 = encodePath(search.m, search.path);
    const back = decodeNumber(n0);
    if (back.m !== search.m || back.path.join() !== search.path.join()) throw new Error('number check failed');
    const refGen = generator(false);
    Object.assign(result, {
      n0,
      n0Term: numeral(n0),
      definitions: refGen.definitions(),
      sentenceDefs: refGen.sentence(n0),
      sentenceInline: generator(true).sentence(n0),
      minimum: refGen.minimum(),
    });
    return result;
  }

  const api = {
    InputError,
    parse,
    format,
    equal,
    parent,
    expand,
    seed,
    lexCompare,
    findPath,
    replay,
    pair,
    unpair,
    seqCode,
    seqDecode,
    encodePath,
    decodeNumber,
    numeral,
    sub,
    generator,
    convert,
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.PrssToPa = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
