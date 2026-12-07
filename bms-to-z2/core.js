/* core.js: from an array of BM4 to the sentence WF_A of Z2.
 *
 * The arrays, the expansion and the seeds follow chapter 1 of the guide.
 * The sentence uses the presentation phi_h of chapter 10 (Definitions 3 and 4).
 * Works in a browser (globalThis.BmToZ2) and in Node (module.exports).
 */
(function (root) {
  'use strict';

  /* ---------- arrays (chapter 1, section 1.1) ---------- */

  class InputError extends Error {
    constructor(key, info) {
      super(key);
      this.key = key;
      this.info = info || {};
    }
  }

  /* An array is a list of columns. A column is a list of numbers (its rows). */
  function parse(text) {
    const s = text.replace(/\s+/g, '');
    if (s === '' || s === '∅') return [];
    const re = /\(([0-9,]*)\)/y;
    const cols = [];
    let pos = 0;
    while (pos < s.length) {
      re.lastIndex = pos;
      const m = re.exec(s);
      if (!m) throw new InputError('syntax', { pos: pos + 1 });
      const body = m[1];
      let col = [];
      if (body !== '') {
        col = body.split(',').map((x) => {
          if (!/^[0-9]+$/.test(x)) throw new InputError('syntax', { pos: pos + 1 });
          const v = Number(x);
          if (!Number.isSafeInteger(v) || v > 1e6) throw new InputError('big', {});
          return v;
        });
      }
      cols.push(col);
      pos = re.lastIndex;
    }
    const r = cols[0].length;
    if (cols.some((c) => c.length !== r)) throw new InputError('rect', {});
    return cols;
  }

  function format(A) {
    if (A.length === 0) return '∅';
    return A.map((c) => '(' + c.join(',') + ')').join('');
  }

  function height(A) {
    return A.length === 0 ? 0 : A[0].length;
  }

  /* trim (Definition 2): cut every column to the largest support. */
  function trim(A) {
    let th = 0;
    for (const c of A) {
      for (let k = c.length - 1; k >= 0; k--) {
        if (c[k] !== 0) {
          if (k + 1 > th) th = k + 1;
          break;
        }
      }
    }
    return A.map((c) => c.slice(0, th));
  }

  function equal(A, B) {
    if (A.length !== B.length) return false;
    for (let i = 0; i < A.length; i++) {
      const a = A[i];
      const b = B[i];
      if (a.length !== b.length) return false;
      for (let k = 0; k < a.length; k++) if (a[k] !== b[k]) return false;
    }
    return true;
  }

  /* ---------- parents and ancestors (Definition 3) ---------- */

  /* par[k][i] is par_k(i), or -1 when column i has no parent in row k. */
  function parents(A) {
    const l = A.length;
    const r = height(A);
    const par = [];
    for (let k = 0; k < r; k++) {
      const row = new Array(l).fill(-1);
      for (let i = 0; i < l; i++) {
        if (k === 0) {
          for (let j = i - 1; j >= 0; j--) {
            if (A[j][0] < A[i][0]) {
              row[i] = j;
              break;
            }
          }
        } else {
          /* the largest j with j ≺_{k-1} i and A_j[k] < A_i[k] */
          for (let j = par[k - 1][i]; j >= 0; j = par[k - 1][j]) {
            if (A[j][k] < A[i][k]) {
              row[i] = j;
              break;
            }
          }
        }
      }
      par.push(row);
    }
    return par;
  }

  /* j ≺_k i */
  function isAncestor(par, k, j, i) {
    for (let x = par[k][i]; x >= 0; x = par[k][x]) {
      if (x === j) return true;
      if (x < j) return false;
    }
    return false;
  }

  /* ---------- expansion (Definition 4) ---------- */

  function expand(A, n) {
    const l = A.length;
    if (l === 0) return [];
    const c = l - 1;
    const r = height(A);
    const par = parents(A);
    let m0 = -1;
    for (let k = 0; k < r; k++) if (par[k][c] >= 0) m0 = k;
    if (m0 < 0) return A.slice(0, c).map((col) => col.slice());
    const p = par[m0][c];
    const delta = [];
    for (let k = 0; k < m0; k++) delta.push(A[c][k] - A[p][k]);
    const width = c - p;
    const asc = [];
    for (let u = 0; u < width; u++) {
      const row = [];
      for (let k = 0; k < r; k++) {
        row.push(k < m0 && (u === 0 || isAncestor(par, k, p, p + u)));
      }
      asc.push(row);
    }
    const out = A.slice(0, p).map((col) => col.slice());
    for (let q = 0; q <= n; q++) {
      for (let u = 0; u < width; u++) {
        const col = A[p + u].slice();
        for (let k = 0; k < m0; k++) if (asc[u][k]) col[k] += q * delta[k];
        out.push(col);
      }
    }
    return trim(out);
  }

  function lastHasParent(A) {
    if (A.length === 0) return false;
    const par = parents(A);
    const c = A.length - 1;
    return par.some((row) => row[c] >= 0);
  }

  /* ---------- seeds and generated arrays (section 1.4) ---------- */

  function seed(h) {
    return [new Array(h).fill(0), new Array(h).fill(1)];
  }

  function columnCompare(a, b) {
    const r = Math.max(a.length, b.length);
    for (let k = 0; k < r; k++) {
      const x = k < a.length ? a[k] : 0;
      const y = k < b.length ? b[k] : 0;
      if (x !== y) return x < y ? -1 : 1;
    }
    return 0;
  }

  /* The lexicographic order: columns from the left, rows from row 0,
   * missing rows read as 0, and a proper prefix is smaller. */
  function lexCompare(A, B) {
    const l = Math.min(A.length, B.length);
    for (let i = 0; i < l; i++) {
      const c = columnCompare(A[i], B[i]);
      if (c !== 0) return c;
    }
    if (A.length === B.length) return 0;
    return A.length < B.length ? -1 : 1;
  }

  /* The first column where A and B differ, or the shorter length. */
  function firstDiff(A, B) {
    const l = Math.min(A.length, B.length);
    for (let i = 0; i < l; i++) if (columnCompare(A[i], B[i]) !== 0) return i;
    return l;
  }

  /* Search for E_{h'}[s_0][s_1]...[s_{k-1}] = A with h' = ht(A) + 1.
   * At each step it takes the least index n with X[n] >= A (lexicographic),
   * then removes the columns after the first column where X differs from A
   * (by expansions with index 0).
   *
   * found: true  -> the path is a certificate; it is replayed by verify().
   * found: false -> A is not generated, if the BM4 order and the
   *                 lexicographic order agree on generated arrays.
   * found: null  -> the step limit was reached. */
  function findPath(A, maxSteps) {
    const limit = maxSteps || 200000;
    const h1 = height(A) + 1;
    let X = seed(h1);
    const path = [];
    let steps = 0;
    for (;;) {
      if (equal(X, A)) return { found: true, h1, path, steps };
      if (lexCompare(X, A) <= 0) return { found: false, steps };
      const hasParent = lastHasParent(X);
      let chosen = null;
      for (let n = 0; ; n++) {
        if (++steps > limit) return { found: null, steps };
        const Y = expand(X, n);
        const c = lexCompare(Y, A);
        if (c >= 0) {
          chosen = { n, Y };
          break;
        }
        if (!hasParent) break;
        /* Y < A and Y is not a prefix of A: every X[n'] with n' > n extends Y */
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

  /* Replay E_{h1}[path_0][path_1]... */
  function replay(h1, path) {
    let X = seed(h1);
    for (const n of path) X = expand(X, n);
    return X;
  }

  /* ---------- numbers (section 7.1) ---------- */

  /* Cantor pairing π(x, y) = (x+y)(x+y+1)/2 + y */
  function pair(x, y) {
    const s = x + y;
    return (s * (s + 1n)) / 2n + y;
  }

  function unpair(z) {
    /* the largest w with w(w+1)/2 <= z */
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

  /* ⟨s_0, ..., s_{k-1}⟩ = Σ_{i<k} 2^{s_0 + ... + s_i + i}, a bijection onto ℕ */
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

  /* n ↦ (h', s) = (x, seqDecode(y)) with π(x, y) = n is the surjection of Definition 1 of chapter 7 */
  function encodePath(h1, path) {
    return pair(BigInt(h1), seqCode(path));
  }

  function decodeNumber(n) {
    const [x, y] = unpair(n);
    return { h1: Number(x), path: seqDecode(y) };
  }

  /* ---------- terms and formulas (sections 2.1, 10.4) ---------- */

  const SUB = '₀₁₂₃₄₅₆₇₈₉';
  function sub(n) {
    return String(n).replace(/[0-9]/g, (d) => SUB[d]);
  }

  /* A closed term with value n: binary Horner form with SS0. */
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

  /* The parts of φ_h in the order of Definition 3 of chapter 10. */
  const ORDER = ['lt', 'pair', 'beta', 'mark', 'good', 'raw', 'cand', 'canon', 'act', 'step', 'path', 'phi', 'norm'];
  const PARAMS = {
    lt: ['x', 'y'],
    pair: ['u', 'v', 'd'],
    beta: ['c', 'i', 'v'],
    mark: ['e', 'k', 'i', 'j'],
    good: ['x'],
    raw: ['y', 'x'],
    cand: ['x', 'd'],
    canon: ['x', 'd'],
    act: ['x'],
    step: ['y', 'x'],
    path: ['y', 'x'],
    phi: ['y', 'x'],
    norm: ['m', 'a'],
  };
  const ATOMIC = new Set(['good', 'norm']);

  /* inline = false: the parts are written by name (the definitions view).
   * inline = true: every part is replaced by its definition. */
  function generator(h, inline) {
    let counter = 0;
    const fv = (base) => base + sub(++counter);
    const H = inline ? numeral(BigInt(h)) : 'h̄';
    const ph = 'φ' + sub(h);

    const REF = {
      lt: (x, y) => `${x} < ${y}`,
      pair: (u, v, d) => `⟨${u}, ${v}⟩ = ${d}`,
      beta: (c, i, v) => `β(${c}, ${i}) = ${v}`,
      mark: (e, k, i, j) => `Mark(${e}, ${k}, ${i}, ${j})`,
      good: (x) => `good(${x})`,
      raw: (y, x) => `raw(${y}, ${x})`,
      cand: (x, d) => `cand(${x}, ${d})`,
      canon: (x, d) => `canon(${x}, ${d})`,
      act: (x) => `act(${x})`,
      step: (y, x) => `step(${y}, ${x})`,
      path: (y, x) => `Path(${y}, ${x})`,
      phi: (y, x) => `${ph}(${y}, ${x})`,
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
      /* ⟨u, v⟩ = d with the Cantor pairing */
      pair: (u, v, d) => `SS0·${d} = (${u} + ${v})·S(${u} + ${v}) + SS0·${v}`,
      /* Gödel's β: β(c, i) = c₁ mod (1 + (i+1)·c₂), c = ⟨c₁, c₂⟩ */
      beta: (c, i, v) => {
        const c1 = fv('c');
        const c2 = fv('c');
        const q = fv('q');
        const m = `S(${succ(i)}·${c2})`;
        return `∃${c1} ∃${c2} ∃${q} (${call('pair', c1, c2, c)} ∧ ${c1} = ${q}·${m} + ${v} ∧ ${call('lt', v, m)})`;
      },
      /* Mark(e, k, i, j) :⟺ β(e, ⟨k, ⟨i, j⟩⟩) = 1 (Definition 1 of chapter 9) */
      mark: (e, k, i, j) => {
        const t = fv('t');
        const t2 = fv('t');
        return `∃${t} ∃${t2} (${call('pair', i, j, t)} ∧ ${call('pair', k, t, t2)} ∧ ${call('beta', e, t2, 'S0')})`;
      },
      good: (x) => `γ_Act(${H}, ${x}, S0)`,
      raw: (y, x) => {
        const k = fv('k');
        return `${call('good', x)} ∧ ∃${k} γ_exp(${y}, ${x}, ${k}, S0)`;
      },
      cand: (x, d) => {
        const w = fv('w');
        const e = fv('e');
        const k = fv('k');
        const i = fv('i');
        const j = fv('j');
        const inner =
          `(${call('mark', e, k, i, j)} → ${call('lt', i, j)}) ∧ ` +
          `(${call('mark', e, k, i, j)} ↔ γ_anc(${x}, ${k}, ${i}, ${j}, S0))`;
        return (
          `∃${w} ∃${e} (${call('pair', w, e, d)} ∧ γ_len(${x}, ${w}) ∧ ` +
          forallLt(k, H, forallLt(i, w, forallLt(j, w, '(' + inner + ')'))) +
          ')'
        );
      },
      canon: (x, d) => {
        const c = fv('c');
        return `${call('cand', x, d)} ∧ ` + forallLt(c, d, `¬${call('cand', x, c)}`);
      },
      act: (x) => {
        const d = fv('d');
        return `${call('good', x)} ∧ ∃${d} ${call('canon', x, d)}`;
      },
      step: (y, x) => {
        const dy = fv('d');
        const dx = fv('d');
        const w = fv('w');
        const e = fv('e');
        const u = fv('u');
        const f = fv('f');
        return (
          `${call('raw', y, x)} ∧ ∃${dy} ∃${dx} ∃${w} ∃${e} ∃${u} ∃${f} (` +
          `${call('canon', y, dy)} ∧ ${call('canon', x, dx)} ∧ ` +
          `${call('pair', w, e, dx)} ∧ ${call('pair', u, f, dy)} ∧ ` +
          `Acc(${H}; ${w}, ${e}; ${u}, ${f}))`
        );
      },
      path: (y, x) => {
        const n = fv('n');
        const c = fv('c');
        const i = fv('i');
        const v = fv('v');
        const v2 = fv('v');
        return (
          `∃${n} ∃${c} (¬ ${n} = 0 ∧ ${call('beta', c, '0', y)} ∧ ${call('beta', c, n, x)} ∧ ` +
          forallLt(i, n, `∃${v} ∃${v2} (${call('beta', c, i, v)} ∧ ${call('beta', c, succ(i), v2)} ∧ ${call('step', v, v2)})`) +
          ')'
        );
      },
      /* Definition 4 of chapter 10 */
      phi: (y, x) =>
        `(¬${call('act', y)} ∧ ¬${call('act', x)} ∧ ${call('lt', y, x)}) ∨ ` +
        `(¬${call('act', y)} ∧ ${call('act', x)}) ∨ ` +
        `(${call('act', y)} ∧ ${call('act', x)} ∧ ${call('path', y, x)})`,
      norm: (m, a) => `γ_norm(${m}, ${a})`,
    };

    /* WF_A: ∀a (norm(n₀) = a → (the minimum principle below a)) */
    function sentence(n0) {
      const N = inline ? numeral(n0) : 'n̄₀';
      return (
        `∀a (${call('norm', N, 'a')} → ∀X (∃n (n ∈ X ∧ ${call('phi', 'n', 'a')}) → ` +
        `∃x (x ∈ X ∧ ${call('phi', 'x', 'a')} ∧ ∀y ((${call('phi', 'y', 'x')} ∧ ${call('phi', 'y', 'a')}) → ¬ y ∈ X))))`
      );
    }

    function definitions() {
      return ORDER.map((name) => {
        counter = 0;
        return { name, head: REF[name](...PARAMS[name]), body: DEF[name](...PARAMS[name]) };
      });
    }

    /* Min(φ_h) of section 2.5 of chapter 2; WF_A restricts it to the elements before a */
    function minimum() {
      return {
        head: `Min(${ph})`,
        body: `∀X (∃n (n ∈ X) → ∃x (x ∈ X ∧ ∀y (${call('phi', 'y', 'x')} → ¬ y ∈ X)))`,
      };
    }

    return { sentence, definitions, minimum };
  }

  /* ---------- the whole conversion ---------- */

  function convert(text, maxSteps) {
    const parsed = parse(text);
    const A = trim(parsed);
    const trimmed = !equal(A, parsed);
    const h = height(A);
    const search = findPath(A, maxSteps);
    const result = { input: parsed, A, trimmed, h, search };
    if (search.found !== true) return result;
    if (!equal(replay(search.h1, search.path), A)) throw new Error('certificate check failed');
    const n0 = encodePath(search.h1, search.path);
    const back = decodeNumber(n0);
    if (back.h1 !== search.h1 || back.path.join() !== search.path.join()) throw new Error('number check failed');
    const refGen = generator(h, false);
    const definitions = refGen.definitions();
    const sentenceDefs = refGen.sentence(n0);
    const sentenceInline = generator(h, true).sentence(n0);
    Object.assign(result, {
      n0,
      n0Term: numeral(n0),
      hTerm: numeral(BigInt(h)),
      definitions,
      sentenceDefs,
      sentenceInline,
      minimum: refGen.minimum(),
    });
    return result;
  }

  const api = {
    InputError,
    parse,
    format,
    height,
    trim,
    equal,
    parents,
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
  else root.BmToZ2 = api;
})(typeof globalThis !== 'undefined' ? globalThis : this);
