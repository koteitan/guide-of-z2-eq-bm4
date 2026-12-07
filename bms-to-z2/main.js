/* main.js: the page. The conversion itself is in core.js. */
(function () {
  'use strict';
  const B = window.BmToZ2;
  const KEY = 'bms-to-z2';
  const REPO = 'https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/';
  const EXAMPLES = ['(0,0,0)(1,1,1)(2,0,0)(1,1,1)', '(0,0)(1,1)', '(0)(1)(1)', '(0,0,0)(1,1,1)(2,2,1)(3,1,0)', '(0,0)(1,2)'];

  function detectLang() {
    const l = (navigator.language || '').toLowerCase();
    if (l.startsWith('ja')) return 'ja';
    if (l.startsWith('zh')) return /hant|tw|hk|mo/.test(l) ? 'zh-Hant' : 'zh-Hans';
    return 'en';
  }

  const state = JSON.parse(localStorage.getItem(KEY) || '{}');
  if (state.dark === undefined) state.dark = true;
  if (!state.input) state.input = EXAMPLES[0];
  if (!state.tab) state.tab = 'defs';
  function save(patch) {
    Object.assign(state, patch);
    localStorage.setItem(KEY, JSON.stringify(state));
  }

  const ch = (lang, file, label) => `<a href="${REPO}${lang}/${file}" target="_blank" rel="noopener">${label}</a>`;

  const T = {
    ja: {
      title: 'BM4 の配列から Z₂ の論理式へ',
      dark: 'ダークモード',
      lang: '言語',
      convert: '変換',
      examples: '例：',
      tabDefs: '定義の形',
      tabInline: '1 本の論理式',
      where: 'ここで、各部品は次のとおりです（第 10 章の定義 3、定義 4）。',
      minInfo:
        'WF_A と並べて、解説の最小原理の文 Min(φ_h) を下に書きます（' + ch('ja', '02-z2.md', '第 2 章') + 'の 2.5 節）。Z₂ ⊢ Min(φ_h) は' + ch('ja', '11-bm4-upper-assembly.md', '第 11 章') + 'の定理 2 です。WF_A は解説には無く、このページが作った文です。Min(φ_h) の X を X ∩ {n | φ_h(n, a)} に替え、a を code(A) に決めたものです。',
      copy: 'コピー',
      intro:
        'BM4 の配列 A を入力すると、Z₂ の文 WF_A を作ります。WF_A は「BM4 の順序で A より下が整礎である」という文で、Z₂ で証明できます。' +
        '作り方は、解説の' + ch('ja', '07-bm4-upper-order.md', '第 7 章') + 'と' + ch('ja', '10-bm4-upper-soundness.md', '第 10 章') + 'の提示 φ_h によります。',
      syntax: (i) => `${i.pos} 文字目の書き方が正しくありません。配列は (0,0,0)(1,1,1) のように書きます。`,
      rect: () => '列の行数がそろっていません。',
      big: () => '成分が大きすぎます（上限 1000000）。',
      input: '入力',
      trimmed: 'すべて 0 の最下行を除きました（第 1 章の定義 2 の trim）。',
      array: '配列 A',
      height: '高さ h',
      verdict: '判定',
      generated: '生成された配列です。',
      notGenerated: '生成された配列ではありません。WF_A は作りません。',
      undecided: (n) => `展開 ${n} 回の上限までに判定できませんでした。`,
      cert: '証明書',
      certNote: (k) => `h' = h + 1 です。添字は ${k} 個です。この展開を計算して、結果が A と一致することを確かめました。`,
      n0: "n₀ = π(h', ⟨s⟩)",
      hTerm: 'h̄（h を表す項）',
      n0Term: 'n̄₀（n₀ を表す項）',
      inlineInfo: (n) =>
        `すべての部品を定義で置き換えた 1 本の論理式です（${n} 文字）。γ_… と Acc は記号のまま残します。束縛変数には添字を付けて、名前が重ならないようにしています。`,
      notes: [
        '<b>文の意味.</b> ℕ では、Norm(n̄₀, a) を満たす a は code(A) だけです（' + ch('ja', '07-bm4-upper-order.md', '第 7 章') + 'の定義 1）。' +
          'WF_A は、「⊏_h で a より前にある元を含む集合には、a より前にある元のうちで極小な元がある」という文です。' +
          'a より前にあるのは、活きていない数と、BM4 の順序で A より下にある高さ h 以下の配列の番号です（第 7 章の定義 3）。',
        '<b>証明.</b> ' + ch('ja', '11-bm4-upper-assembly.md', '第 11 章') + 'の定理 2 から、Z₂ ⊢ Min(φ_h) です。' +
          'X ごとに、内包公理で Y := {n | n ∈ X ∧ φ_h(n, a)} を作り、Y に Min(φ_h) を使います。',
        '<b>A によって変わるもの.</b> 文の形はどの A でも同じです。変わるのは h̄ と n̄₀ だけです。',
        '<b>展開しない記号.</b> γ_Act、γ_len、γ_exp、γ_anc、γ_norm は、原始再帰的な関数のグラフを表す論理式です（第 7 章の性質 2）。' +
          'Acc は' + ch('ja', '09-bm4-upper-certificate.md', '第 9 章') + 'の定義 10 の論理式です。' +
          '解説は、これらが数の量化子だけを持つ論理式で書けることだけを示し、具体的な形を決めていません。そのため、このページはこれらを記号のまま残します。' +
          '<ul>' +
          '<li>γ_Act(h, n, v)：v = χ(Act_h(n))</li>' +
          '<li>γ_len(n, w)：w = |dec(n)|（列の数）</li>' +
          '<li>γ_exp(m, n, k, v)：v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '<li>γ_anc(c, k, i, j, v)：v = χ(dec(c) で列 i は列 j の k-先祖)</li>' +
          '<li>γ_norm(m, a)：a = norm(m)</li>' +
          '</ul>',
        '<b>このページが固定した符号.</b> 解説が「1 つ固定する」としているものを、次のように決めました。' +
          '<ul>' +
          '<li>対：⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v（Cantor の対）。</li>' +
          '<li>有限列：⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i)。これは有限列の全体から ℕ への全単射です。</li>' +
          "<li>第 7 章の定義 1 の全射：π(h', ⟨s⟩) ↦ (h', s)。よって dec(n₀) = E_{h'}[s₀][s₁]⋯ = A です。</li>" +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂)、c = ⟨c₁, c₂⟩（Gödel の β 関数）。</li>' +
          '</ul>',
        '<b>記法.</b> x < y は ∃d (x + Sd = y) の略です（' + ch('ja', '02-z2.md', '第 2 章') + '）。S は直後の項だけにかかります。· は + より強く結びつきます。数の項は、SS0 を使った 2 進の形で書きます。',
        '<b>判定.</b> 「生成された配列である」という判定は、証明書の展開を計算して確かめています。' +
          '「生成された配列ではない」という判定は、次の 2 つを前提にしています。(1) 生成された配列の上で、BM4 の順序と辞書式の順序が一致する。(2) 高さ h の生成された配列は、どれも E_{h+1} より下にある。',
      ],
    },
    en: {
      title: 'From an array of BM4 to a formula of Z₂',
      dark: 'Dark mode',
      lang: 'Language',
      convert: 'Convert',
      examples: 'Examples:',
      tabDefs: 'With definitions',
      tabInline: 'One formula',
      where: 'where the parts are as follows (Definitions 3 and 4 of chapter 10).',
      minInfo:
        'Next to WF_A, the minimum principle sentence Min(φ_h) of the guide is written below (section 2.5 of ' + ch('en', '02-z2.md', 'chapter 2') + '). Z₂ ⊢ Min(φ_h) is Theorem 2 of ' + ch('en', '11-bm4-upper-assembly.md', 'chapter 11') + '. WF_A is not in the guide; this page made it. It replaces X in Min(φ_h) with X ∩ {n | φ_h(n, a)} and fixes a to code(A).',
      copy: 'Copy',
      intro:
        'Enter an array A of BM4. The page writes the sentence WF_A of Z₂. WF_A says that the BM4 order below A is well-founded, and Z₂ proves it. ' +
        'The construction is the presentation φ_h of ' + ch('en', '07-bm4-upper-order.md', 'chapter 7') + ' and ' + ch('en', '10-bm4-upper-soundness.md', 'chapter 10') + ' of the guide.',
      syntax: (i) => `Syntax error at character ${i.pos}. Write an array like (0,0,0)(1,1,1).`,
      rect: () => 'The columns do not have the same number of rows.',
      big: () => 'An entry is too large (the limit is 1000000).',
      input: 'Input',
      trimmed: 'The bottom rows of zeros were removed (trim, Definition 2 of chapter 1).',
      array: 'Array A',
      height: 'Height h',
      verdict: 'Verdict',
      generated: 'A is a generated array.',
      notGenerated: 'A is not a generated array. WF_A is not written.',
      undecided: (n) => `No verdict within the limit of ${n} expansions.`,
      cert: 'Certificate',
      certNote: (k) => `h' = h + 1. There are ${k} indices. The page computed these expansions and checked that the result is A.`,
      n0: "n₀ = π(h', ⟨s⟩)",
      hTerm: 'h̄ (a term for h)',
      n0Term: 'n̄₀ (a term for n₀)',
      inlineInfo: (n) =>
        `The formula with every part replaced by its definition (${n} characters). γ_… and Acc stay as symbols. Bound variables have subscripts, so that no two of them have the same name.`,
      notes: [
        '<b>Meaning.</b> In ℕ, the only a with Norm(n̄₀, a) is code(A) (Definition 1 of ' + ch('en', '07-bm4-upper-order.md', 'chapter 7') + '). ' +
          'WF_A says: every set that contains an element before a in ⊏_h has an element that is minimal among its elements before a. ' +
          'The elements before a are the numbers that are not active and the numbers of the arrays of height at most h below A in the BM4 order (Definition 3 of chapter 7).',
        '<b>Proof.</b> By Theorem 2 of ' + ch('en', '11-bm4-upper-assembly.md', 'chapter 11') + ', Z₂ ⊢ Min(φ_h). ' +
          'For each X, comprehension gives Y := {n | n ∈ X ∧ φ_h(n, a)}, and Min(φ_h) applies to Y.',
        '<b>What depends on A.</b> The shape of the sentence is the same for every A. Only h̄ and n̄₀ change.',
        '<b>Symbols that are not expanded.</b> γ_Act, γ_len, γ_exp, γ_anc and γ_norm are the formulas for the graphs of primitive recursive functions (Property 2 of chapter 7). ' +
          'Acc is the formula of Definition 10 of ' + ch('en', '09-bm4-upper-certificate.md', 'chapter 9') + '. ' +
          'The guide shows only that they can be written with number quantifiers only; it does not fix their form. So the page keeps them as symbols.' +
          '<ul>' +
          '<li>γ_Act(h, n, v): v = χ(Act_h(n))</li>' +
          '<li>γ_len(n, w): w = |dec(n)| (the number of columns)</li>' +
          '<li>γ_exp(m, n, k, v): v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '<li>γ_anc(c, k, i, j, v): v = χ(column i is a k-ancestor of column j in dec(c))</li>' +
          '<li>γ_norm(m, a): a = norm(m)</li>' +
          '</ul>',
        '<b>The codes fixed by this page.</b> Where the guide says "fix one", the page uses the following.' +
          '<ul>' +
          '<li>Pairs: ⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v (the Cantor pairing).</li>' +
          '<li>Finite sequences: ⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i). This is a bijection from the finite sequences onto ℕ.</li>' +
          "<li>The surjection of Definition 1 of chapter 7: π(h', ⟨s⟩) ↦ (h', s). So dec(n₀) = E_{h'}[s₀][s₁]⋯ = A.</li>" +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂), c = ⟨c₁, c₂⟩ (Gödel’s β function).</li>' +
          '</ul>',
        '<b>Notation.</b> x < y abbreviates ∃d (x + Sd = y) (' + ch('en', '02-z2.md', 'chapter 2') + '). S applies to the next term only. · binds more tightly than +. A number is written as a term in binary form with SS0.',
        '<b>Verdict.</b> The verdict "generated" is checked by computing the expansions of the certificate. ' +
          'The verdict "not generated" assumes two facts: (1) the BM4 order and the lexicographic order agree on generated arrays; (2) every generated array of height h is below E_{h+1}.',
      ],
    },
    'zh-Hans': {
      title: '从 BM4 的阵列到 Z₂ 的公式',
      dark: '深色模式',
      lang: '语言',
      convert: '转换',
      examples: '示例：',
      tabDefs: '带定义的形式',
      tabInline: '单一公式',
      where: '其中各部分如下（第 10 章的定义 3、定义 4）。',
      minInfo:
        '与 WF_A 并列，下面写出讲解中的最小原理语句 Min(φ_h)（' + ch('en', '02-z2.md', '第 2 章') + '的 2.5 节）。Z₂ ⊢ Min(φ_h) 是' + ch('en', '11-bm4-upper-assembly.md', '第 11 章') + '的定理 2。WF_A 不在讲解中，是本页构造的语句：把 Min(φ_h) 中的 X 换成 X ∩ {n | φ_h(n, a)}，并把 a 定为 code(A)。',
      copy: '复制',
      intro:
        '输入 BM4 的阵列 A，本页写出 Z₂ 的语句 WF_A。WF_A 表示"在 BM4 的序中，A 以下是良基的"，并且 Z₂ 可以证明它。' +
        '构造方法依据讲解' + ch('en', '07-bm4-upper-order.md', '第 7 章') + '与' + ch('en', '10-bm4-upper-soundness.md', '第 10 章') + '的表示 φ_h。' +
        '（讲解只有英文版与日文版。）',
      syntax: (i) => `第 ${i.pos} 个字符的写法不正确。阵列写成 (0,0,0)(1,1,1) 的形式。`,
      rect: () => '各列的行数不一致。',
      big: () => '分量过大（上限为 1000000）。',
      input: '输入',
      trimmed: '已删除全为 0 的最下行（第 1 章定义 2 的 trim）。',
      array: '阵列 A',
      height: '高度 h',
      verdict: '判定',
      generated: 'A 是生成的阵列。',
      notGenerated: 'A 不是生成的阵列。不写出 WF_A。',
      undecided: (n) => `在展开 ${n} 次的上限内未能判定。`,
      cert: '证书',
      certNote: (k) => `h' = h + 1。共有 ${k} 个下标。本页计算了这些展开，并确认结果与 A 一致。`,
      n0: "n₀ = π(h', ⟨s⟩)",
      hTerm: 'h̄（表示 h 的项）',
      n0Term: 'n̄₀（表示 n₀ 的项）',
      inlineInfo: (n) =>
        `把所有部分都替换为其定义后的单一公式（${n} 个字符）。γ_… 与 Acc 保留为符号。约束变量带有下标，以免名字重复。`,
      notes: [
        '<b>语句的含义.</b> 在 ℕ 中，满足 Norm(n̄₀, a) 的 a 只有 code(A)（' + ch('en', '07-bm4-upper-order.md', '第 7 章') + '的定义 1）。' +
          'WF_A 表示："凡是含有在 ⊏_h 中位于 a 之前的元素的集合，在其位于 a 之前的元素中都有极小元。"' +
          '位于 a 之前的是：不活跃的数，以及在 BM4 的序中位于 A 以下、高度不超过 h 的阵列的编号（第 7 章的定义 3）。',
        '<b>证明.</b> 由' + ch('en', '11-bm4-upper-assembly.md', '第 11 章') + '的定理 2，Z₂ ⊢ Min(φ_h)。' +
          '对每个 X，用概括公理作出 Y := {n | n ∈ X ∧ φ_h(n, a)}，再对 Y 使用 Min(φ_h)。',
        '<b>随 A 改变的部分.</b> 语句的形状对所有 A 都相同。改变的只有 h̄ 与 n̄₀。',
        '<b>不展开的符号.</b> γ_Act、γ_len、γ_exp、γ_anc、γ_norm 是表示原始递归函数之图的公式（第 7 章的性质 2）。' +
          'Acc 是' + ch('en', '09-bm4-upper-certificate.md', '第 9 章') + '定义 10 的公式。' +
          '讲解只说明它们可以写成只含关于数的量词的公式，没有确定其具体形式。因此本页把它们保留为符号。' +
          '<ul>' +
          '<li>γ_Act(h, n, v)：v = χ(Act_h(n))</li>' +
          '<li>γ_len(n, w)：w = |dec(n)|（列的个数）</li>' +
          '<li>γ_exp(m, n, k, v)：v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '<li>γ_anc(c, k, i, j, v)：v = χ(在 dec(c) 中列 i 是列 j 的 k-祖先)</li>' +
          '<li>γ_norm(m, a)：a = norm(m)</li>' +
          '</ul>',
        '<b>本页固定的编码.</b> 对于讲解中说"固定一个"的地方，本页采用如下选择。' +
          '<ul>' +
          '<li>对：⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v（康托尔配对函数）。</li>' +
          '<li>有限序列：⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i)。这是从有限序列全体到 ℕ 的双射。</li>' +
          "<li>第 7 章定义 1 的满射：π(h', ⟨s⟩) ↦ (h', s)。因此 dec(n₀) = E_{h'}[s₀][s₁]⋯ = A。</li>" +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂)，c = ⟨c₁, c₂⟩（哥德尔的 β 函数）。</li>' +
          '</ul>',
        '<b>记法.</b> x < y 是 ∃d (x + Sd = y) 的缩写（' + ch('en', '02-z2.md', '第 2 章') + '）。S 只作用于紧随其后的项。· 比 + 结合得更紧。数用 SS0 写成二进制形式的项。',
        '<b>判定.</b> "是生成的阵列"这一判定，是通过计算证书中的展开来确认的。' +
          '"不是生成的阵列"这一判定以下面两点为前提：(1) 在生成的阵列上，BM4 的序与字典序一致；(2) 高度为 h 的生成的阵列都在 E_{h+1} 以下。',
      ],
    },
    'zh-Hant': {
      title: '從 BM4 的陣列到 Z₂ 的公式',
      dark: '深色模式',
      lang: '語言',
      convert: '轉換',
      examples: '範例：',
      tabDefs: '附定義的形式',
      tabInline: '單一公式',
      where: '其中各部分如下（第 10 章的定義 3、定義 4）。',
      minInfo:
        '與 WF_A 並列，下面寫出講解中的最小原理語句 Min(φ_h)（' + ch('en', '02-z2.md', '第 2 章') + '的 2.5 節）。Z₂ ⊢ Min(φ_h) 是' + ch('en', '11-bm4-upper-assembly.md', '第 11 章') + '的定理 2。WF_A 不在講解中，是本頁構造的語句：把 Min(φ_h) 中的 X 換成 X ∩ {n | φ_h(n, a)}，並把 a 定為 code(A)。',
      copy: '複製',
      intro:
        '輸入 BM4 的陣列 A，本頁寫出 Z₂ 的語句 WF_A。WF_A 表示「在 BM4 的序中，A 以下是良基的」，並且 Z₂ 可以證明它。' +
        '構造方法依據講解' + ch('en', '07-bm4-upper-order.md', '第 7 章') + '與' + ch('en', '10-bm4-upper-soundness.md', '第 10 章') + '的表示 φ_h。' +
        '（講解只有英文版與日文版。）',
      syntax: (i) => `第 ${i.pos} 個字元的寫法不正確。陣列寫成 (0,0,0)(1,1,1) 的形式。`,
      rect: () => '各列的行數不一致。',
      big: () => '分量過大（上限為 1000000）。',
      input: '輸入',
      trimmed: '已刪除全為 0 的最下行（第 1 章定義 2 的 trim）。',
      array: '陣列 A',
      height: '高度 h',
      verdict: '判定',
      generated: 'A 是生成的陣列。',
      notGenerated: 'A 不是生成的陣列。不寫出 WF_A。',
      undecided: (n) => `在展開 ${n} 次的上限內未能判定。`,
      cert: '證書',
      certNote: (k) => `h' = h + 1。共有 ${k} 個下標。本頁計算了這些展開，並確認結果與 A 一致。`,
      n0: "n₀ = π(h', ⟨s⟩)",
      hTerm: 'h̄（表示 h 的項）',
      n0Term: 'n̄₀（表示 n₀ 的項）',
      inlineInfo: (n) =>
        `把所有部分都替換為其定義後的單一公式（${n} 個字元）。γ_… 與 Acc 保留為符號。約束變數帶有下標，以免名字重複。`,
      notes: [
        '<b>語句的含義.</b> 在 ℕ 中，滿足 Norm(n̄₀, a) 的 a 只有 code(A)（' + ch('en', '07-bm4-upper-order.md', '第 7 章') + '的定義 1）。' +
          'WF_A 表示：「凡是含有在 ⊏_h 中位於 a 之前的元素的集合，在其位於 a 之前的元素中都有極小元。」' +
          '位於 a 之前的是：不活躍的數，以及在 BM4 的序中位於 A 以下、高度不超過 h 的陣列的編號（第 7 章的定義 3）。',
        '<b>證明.</b> 由' + ch('en', '11-bm4-upper-assembly.md', '第 11 章') + '的定理 2，Z₂ ⊢ Min(φ_h)。' +
          '對每個 X，用概括公理作出 Y := {n | n ∈ X ∧ φ_h(n, a)}，再對 Y 使用 Min(φ_h)。',
        '<b>隨 A 改變的部分.</b> 語句的形狀對所有 A 都相同。改變的只有 h̄ 與 n̄₀。',
        '<b>不展開的符號.</b> γ_Act、γ_len、γ_exp、γ_anc、γ_norm 是表示原始遞迴函數之圖形的公式（第 7 章的性質 2）。' +
          'Acc 是' + ch('en', '09-bm4-upper-certificate.md', '第 9 章') + '定義 10 的公式。' +
          '講解只說明它們可以寫成只含關於數的量詞的公式，沒有確定其具體形式。因此本頁把它們保留為符號。' +
          '<ul>' +
          '<li>γ_Act(h, n, v)：v = χ(Act_h(n))</li>' +
          '<li>γ_len(n, w)：w = |dec(n)|（列的個數）</li>' +
          '<li>γ_exp(m, n, k, v)：v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '<li>γ_anc(c, k, i, j, v)：v = χ(在 dec(c) 中列 i 是列 j 的 k-祖先)</li>' +
          '<li>γ_norm(m, a)：a = norm(m)</li>' +
          '</ul>',
        '<b>本頁固定的編碼.</b> 對於講解中說「固定一個」的地方，本頁採用如下選擇。' +
          '<ul>' +
          '<li>對：⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v（康托爾配對函數）。</li>' +
          '<li>有限序列：⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i)。這是從有限序列全體到 ℕ 的雙射。</li>' +
          "<li>第 7 章定義 1 的滿射：π(h', ⟨s⟩) ↦ (h', s)。因此 dec(n₀) = E_{h'}[s₀][s₁]⋯ = A。</li>" +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂)，c = ⟨c₁, c₂⟩（哥德爾的 β 函數）。</li>' +
          '</ul>',
        '<b>記法.</b> x < y 是 ∃d (x + Sd = y) 的縮寫（' + ch('en', '02-z2.md', '第 2 章') + '）。S 只作用於緊隨其後的項。· 比 + 結合得更緊。數用 SS0 寫成二進位形式的項。',
        '<b>判定.</b> 「是生成的陣列」這一判定，是透過計算證書中的展開來確認的。' +
          '「不是生成的陣列」這一判定以下面兩點為前提：(1) 在生成的陣列上，BM4 的序與字典序一致；(2) 高度為 h 的生成的陣列都在 E_{h+1} 以下。',
      ],
    },
  };

  if (!T[state.lang]) state.lang = detectLang();

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  let last = null;

  function applyTheme() {
    document.documentElement.classList.toggle('light', !state.dark);
    $('darkChk').checked = state.dark;
  }

  function applyLang() {
    const t = T[state.lang];
    document.documentElement.lang = state.lang;
    document.querySelectorAll('[data-i18n]').forEach((el) => {
      el.textContent = t[el.dataset.i18n];
    });
    $('intro').innerHTML = t.intro;
    $('notes').innerHTML = '<ul>' + t.notes.map((n) => '<li>' + n + '</li>').join('') + '</ul>';
    $('langSel').value = state.lang;
    render();
  }

  function applyTab() {
    document.querySelectorAll('.tabs button').forEach((b) => b.classList.toggle('active', b.dataset.tab === state.tab));
    $('tabDefs').hidden = state.tab !== 'defs';
    $('tabInline').hidden = state.tab !== 'inline';
  }

  function row(label, value, cls) {
    return `<tr><td>${esc(label)}</td><td${cls ? ` class="${cls}"` : ''}>${value}</td></tr>`;
  }

  function convert() {
    const text = $('bmInput').value;
    save({ input: text });
    try {
      last = { ok: true, r: B.convert(text) };
    } catch (e) {
      if (e instanceof B.InputError) last = { ok: false, e };
      else throw e;
    }
    render();
  }

  function render() {
    if (!last) return;
    const t = T[state.lang];
    if (!last.ok) {
      $('status').innerHTML = `<p class="bad">${esc(t[last.e.key](last.e.info))}</p>`;
      $('output').hidden = true;
      return;
    }
    const r = last.r;
    let html = '<table>';
    html += row(t.input, esc(B.format(r.input)));
    if (r.trimmed) html += row('', esc(t.trimmed));
    html += row(t.array, esc(B.format(r.A)));
    html += row(t.height, String(r.h));
    if (r.search.found === true) {
      html += row(t.verdict, esc(t.generated), 'good');
      const cert = 'E' + B.sub(r.search.h1) + r.search.path.map((n) => '[' + n + ']').join('') + ' = A';
      html += row(t.cert, esc(cert) + '<br>' + esc(t.certNote(r.search.path.length)));
      html += row(t.n0, esc(r.n0.toString()));
      html += row(t.hTerm, esc(r.hTerm));
      html += row(t.n0Term, esc(r.n0Term));
    } else if (r.search.found === false) {
      html += row(t.verdict, esc(t.notGenerated), 'bad');
    } else {
      html += row(t.verdict, esc(t.undecided(r.search.steps - 1)), 'bad');
    }
    html += '</table>';
    $('status').innerHTML = html;
    if (r.search.found !== true) {
      $('output').hidden = true;
      return;
    }
    $('output').hidden = false;
    $('sentenceDefs').textContent = 'WF_A :≡ ' + r.sentenceDefs;
    $('minInfo').innerHTML = t.minInfo;
    $('minDefs').textContent = r.minimum.head + ' :≡ ' + r.minimum.body;
    let defs = row('h̄', esc(r.hTerm)) + row('n̄₀', esc(r.n0Term));
    for (const d of r.definitions) defs += `<tr><td>${esc(d.head)}</td><td>:≡ ${esc(d.body)}</td></tr>`;
    $('defTable').innerHTML = defs;
    $('inlineInfo').textContent = t.inlineInfo(r.sentenceInline.length);
    $('sentenceInline').textContent = r.sentenceInline;
    applyTab();
  }

  function copyText(kind) {
    const r = last && last.ok ? last.r : null;
    if (!r || r.search.found !== true) return;
    let text;
    if (kind === 'inline') {
      text = r.sentenceInline;
    } else {
      const lines = ['WF_A :≡ ' + r.sentenceDefs, r.minimum.head + ' :≡ ' + r.minimum.body, '', 'h̄ :≡ ' + r.hTerm, 'n̄₀ :≡ ' + r.n0Term];
      for (const d of r.definitions) lines.push(d.head + ' :≡ ' + d.body);
      text = lines.join('\n');
    }
    navigator.clipboard.writeText(text);
  }

  /* events */
  $('menuBtn').addEventListener('click', () => {
    $('menuPanel').hidden = !$('menuPanel').hidden;
  });
  document.addEventListener('click', (ev) => {
    if (!$('menu').contains(ev.target)) $('menuPanel').hidden = true;
  });
  $('darkChk').addEventListener('change', (ev) => {
    save({ dark: ev.target.checked });
    applyTheme();
  });
  $('langSel').addEventListener('change', (ev) => {
    save({ lang: ev.target.value });
    applyLang();
  });
  $('convertBtn').addEventListener('click', convert);
  $('bmInput').addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') convert();
  });
  document.querySelectorAll('.tabs button').forEach((b) =>
    b.addEventListener('click', () => {
      save({ tab: b.dataset.tab });
      applyTab();
    })
  );
  document.querySelectorAll('button.copy').forEach((b) => b.addEventListener('click', () => copyText(b.dataset.copy)));
  for (const ex of EXAMPLES) {
    const b = document.createElement('button');
    b.textContent = ex;
    b.addEventListener('click', () => {
      $('bmInput').value = ex;
      convert();
    });
    $('examples').appendChild(b);
  }

  /* restore */
  $('bmInput').value = state.input;
  applyTheme();
  applyLang();
  convert();
})();
