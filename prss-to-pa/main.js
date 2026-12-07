/* main.js: the page. The conversion itself is in core.js. */
(function () {
  'use strict';
  const C = window.PrssToPa;
  const KEY = 'prss-to-pa';
  const REPO = 'https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/';
  const EXAMPLES = ['(0)(1)(2)(1)', '(0)(1)(1)(0)', '(0)(1)(2)(3)(2)', '(0)(0)(0)', '(0)(1)(2)(0)(1)(2)(3)'];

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

  const link = (path, label) => `<a href="${REPO}${path}" target="_blank" rel="noopener">${label}</a>`;
  /* the PA and PrSS guide, and the main guide */
  const pa = (lang, file, label) => link(`misc/pa-leq-prss/${lang}/${file}`, label);
  const mg = (lang, file, label) => link(`${lang}/${file}`, label);

  const T = {
    ja: {
      title: 'PrSS の数列から PA の論理式へ',
      dark: 'ダークモード',
      lang: '言語',
      convert: '変換',
      examples: '例：',
      tabDefs: '定義の形',
      tabInline: '1 本の論理式',
      where: 'ここで、各部品は次のとおりです（本編の第 10 章の定義 3、定義 4 にあたります）。',
      minInfo:
        'WF_A と並べて、PA と PrSS の資料の最小原理の文 Min(φ) を下に書きます（' + pa('ja', '02-pa.md', '第 2 章') + 'の定義 6）。WF_A は資料には無く、このページが作った文です。Min(φ) の t ∈ P を t ∈ P ∧ φ(t, a) に替え、a を code(A) に決めたものです。' + 'PA ⊢ Min(φ) は成り立たないはずです。PA で Min が証明できる再帰的な順序の型はどれも ε₀ より小さく（Gentzen）、⊏ の型は ε₀ だからです。この 2 つは知られた事実で、このリポジトリでは示していません。',
      copy: 'コピー',
      intro:
        'PrSS の数列 A を入力すると、PA の文 WF_A を作ります。WF_A は「PrSS の関係で A より下が整礎である」という文です。' +
        '作り方と、PA で証明できるかどうかは、下の注を見てください。',
      syntax: (i) => `${i.term} 番目の項の書き方が正しくありません。数列は (0)(1)(2)(1) のように書きます。`,
      big: () => '項が大きすぎます（上限 1000000）。',
      input: '数列 A',
      verdict: '判定',
      generated: '生成された数列です。',
      notGenerated: '生成された数列ではありません。WF_A は作りません。',
      undecided: (n) => `展開 ${n} 回の上限までに判定できませんでした。`,
      cert: '証明書',
      certNote: (k) =>
        `m は A の最大の項に 1 を足した数です（A が空なら 0）。添字は ${k} 個です。この展開を計算して、結果が A と一致することを確かめました。`,
      n0: 'n₀ = π(m, ⟨s⟩)',
      n0Term: 'n̄₀（n₀ を表す項）',
      inlineInfo: (n) =>
        `すべての部品を定義で置き換えた 1 本の論理式です（${n} 文字）。γ_… は記号のまま残します。束縛変数には添字を付けて、名前が重ならないようにしています。`,
      notes: [
        '<b>作り方.</b> PA と PrSS の資料には、この作り方はありません。' +
          '本編の' + mg('ja', '07-bm4-upper-order.md', '第 7 章') + 'と' + mg('ja', '10-bm4-upper-soundness.md', '第 10 章') + 'の φ_h の形を、PA と PrSS に移しました。' +
          '本編の canon と Acc は除きました。これらは、Z₂ のモデルの中で最小元の原理を示すための部品です。' +
          '本編の ∀X の代わりに、PA の述語記号 P を使います（PA と PrSS の資料の' + pa('ja', '02-pa.md', '第 2 章') + 'の定義 6）。',
        '<b>文の意味.</b> code(A) は dec(n) = A を満たす最小の n、norm(n) := code(dec(n)) です。ℕ では、Norm(n̄₀, a) を満たす a は code(A) だけです。' +
          'norm(x) = x を満たす x を活きた数と呼びます。⊏ は、活きていない数を数の大小で並べ、その後に活きた数を PrSS の関係で並べた順序です（本編の第 7 章の定義 3 から高さの条件を除いたもの）。' +
          'WF_A は、「P が ⊏ で a より前にある元を含むなら、P の a より前にある元のうちで極小な元がある」という文です。',
        '<b>ℕ で真であること.</b> PrSS の関係は整列順序です（PA と PrSS の資料の' + pa('ja', '01-prss.md', '第 1 章') + 'の定理 1）。よって、どの標準モデル ℕ_Y でも WF_A は真です。',
        '<b>PA で証明できるか.</b> このリポジトリは示していません。‖PrSS‖ ≤ ‖PA‖ は、PA と PrSS の資料が示さない向きです。' +
          '‖PrSS‖ = ε₀ = ‖PA‖ は知られた事実です。しかし、それだけでは、このページの φ について PA ⊢ WF_A は出ません。PA が整礎性を証明できるかどうかは、順序の書き方によるからです。',
        '<b>A によって変わるもの.</b> 文の形はどの A でも同じです。変わるのは n̄₀ だけです。',
        '<b>展開しない記号.</b> 次の 2 つは、原始再帰的な関数のグラフを表す、数の量化子だけを持つ論理式です（本編の第 7 章の性質 2 と同じ作り方）。' +
          'dec、norm、展開が原始再帰的であることは、本編の第 7 章の性質 1 と同じ議論によります。具体的な形は決めていないので、記号のまま残します。' +
          '<ul>' +
          '<li>γ_norm(m, a)：a = norm(m)</li>' +
          '<li>γ_exp(m, n, k, v)：v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '</ul>',
        '<b>このページが固定した符号.</b>' +
          '<ul>' +
          '<li>対：⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v（Cantor の対）。</li>' +
          '<li>有限列：⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i)。これは有限列の全体から ℕ への全単射です。</li>' +
          '<li>番号：n = π(m, ⟨s⟩) について dec(n) := T_m[s₀][s₁]⋯。T_m = (0)(1)⋯(m) は PA と PrSS の資料の第 1 章の定義 4 の種です。</li>' +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂)、c = ⟨c₁, c₂⟩（Gödel の β 関数）。</li>' +
          '</ul>',
        '<b>記法.</b> このページでは、数列 (a₀, a₁, …, a_{ℓ−1}) を (a₀)(a₁)⋯(a_{ℓ−1}) と書きます。長さ 0 の数列（資料の ()）は ∅ と書きます。入力は (0,1,2,1) の形でも受け付けます。x < y は ∃d (x + Sd = y) の略です。t ∈ P は原子論理式 P(t) です（PA と PrSS の資料の第 2 章）。S は直後の項だけにかかります。· は + より強く結びつきます。数の項は、SS0 を使った 2 進の形で書きます。',
        '<b>判定.</b> 「生成された数列である」という判定は、証明書の展開を計算して確かめています。' +
          '「生成された数列ではない」という判定は、次の 2 つを前提にしています。(1) 生成された数列の上で、PrSS の関係と辞書式の順序が一致する。(2) 最大の項が M の生成された数列は、どれも T_{M+1} より下にある。',
      ],
    },
    en: {
      title: 'From a sequence of PrSS to a formula of PA',
      dark: 'Dark mode',
      lang: 'Language',
      convert: 'Convert',
      examples: 'Examples:',
      tabDefs: 'With definitions',
      tabInline: 'One formula',
      where: 'where the parts are as follows (they correspond to Definitions 3 and 4 of chapter 10 of the main guide).',
      minInfo:
        'Next to WF_A, the minimum principle sentence Min(φ) of the PA and PrSS guide is written below (Definition 6 of ' + pa('en', '02-pa.md', 'chapter 2') + '). WF_A is not in the guide; this page made it. It replaces t ∈ P in Min(φ) with t ∈ P ∧ φ(t, a) and fixes a to code(A). ' + 'PA ⊢ Min(φ) should fail: every recursive order whose Min is provable in PA has a type below ε₀ (Gentzen), and the type of ⊏ is ε₀. These two facts are known; this repository does not prove them.',
      copy: 'Copy',
      intro:
        'Enter a sequence A of PrSS. The page writes the sentence WF_A of PA. WF_A says that the PrSS relation below A is well-founded. ' +
        'See the notes below for the construction and for whether PA proves it.',
      syntax: (i) => `Term ${i.term} is not well written. Write a sequence like (0)(1)(2)(1).`,
      big: () => 'A term is too large (the limit is 1000000).',
      input: 'Sequence A',
      verdict: 'Verdict',
      generated: 'A is a generated sequence.',
      notGenerated: 'A is not a generated sequence. WF_A is not written.',
      undecided: (n) => `No verdict within the limit of ${n} expansions.`,
      cert: 'Certificate',
      certNote: (k) =>
        `m is the largest term of A plus 1 (0 if A is empty). There are ${k} indices. The page computed these expansions and checked that the result is A.`,
      n0: 'n₀ = π(m, ⟨s⟩)',
      n0Term: 'n̄₀ (a term for n₀)',
      inlineInfo: (n) =>
        `The formula with every part replaced by its definition (${n} characters). γ_… stay as symbols. Bound variables have subscripts, so that no two of them have the same name.`,
      notes: [
        '<b>Construction.</b> The PA and PrSS guide does not contain this construction. ' +
          'The page moves the shape of φ_h of ' + mg('en', '07-bm4-upper-order.md', 'chapter 7') + ' and ' + mg('en', '10-bm4-upper-soundness.md', 'chapter 10') + ' of the main guide to PA and PrSS. ' +
          'It drops canon and Acc of the main guide. They are the parts for proving the minimum principle inside models of Z₂. ' +
          'In place of ∀X of the main guide, it uses the predicate symbol P of PA (Definition 6 of ' + pa('en', '02-pa.md', 'chapter 2') + ' of the PA and PrSS guide).',
        '<b>Meaning.</b> code(A) is the least n with dec(n) = A, and norm(n) := code(dec(n)). In ℕ, the only a with Norm(n̄₀, a) is code(A). ' +
          'A number x with norm(x) = x is called active. ⊏ puts the numbers that are not active first, in their numeric order, and then the active numbers in the PrSS relation (Definition 3 of chapter 7 of the main guide without the condition on the height). ' +
          'WF_A says: if P contains an element before a in ⊏, then P has an element that is minimal among its elements before a.',
        '<b>Truth in ℕ.</b> The PrSS relation is a well-order (Theorem 1 of ' + pa('en', '01-prss.md', 'chapter 1') + ' of the PA and PrSS guide). So WF_A is true in every standard model ℕ_Y.',
        '<b>Does PA prove it?</b> This repository does not show it. ‖PrSS‖ ≤ ‖PA‖ is the direction that the PA and PrSS guide does not show. ' +
          '‖PrSS‖ = ε₀ = ‖PA‖ is known. But this alone does not give PA ⊢ WF_A for the φ of this page, because whether PA proves a well-foundedness depends on how the order is written.',
        '<b>What depends on A.</b> The shape of the sentence is the same for every A. Only n̄₀ changes.',
        '<b>Symbols that are not expanded.</b> The following two are formulas with number quantifiers only for the graphs of primitive recursive functions (built as in Property 2 of chapter 7 of the main guide). ' +
          'dec, norm and the expansion are primitive recursive by the argument of Property 1 of chapter 7 of the main guide. Their form is not fixed, so the page keeps them as symbols.' +
          '<ul>' +
          '<li>γ_norm(m, a): a = norm(m)</li>' +
          '<li>γ_exp(m, n, k, v): v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '</ul>',
        '<b>The codes fixed by this page.</b>' +
          '<ul>' +
          '<li>Pairs: ⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v (the Cantor pairing).</li>' +
          '<li>Finite sequences: ⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i). This is a bijection from the finite sequences onto ℕ.</li>' +
          '<li>Numbers: for n = π(m, ⟨s⟩), dec(n) := T_m[s₀][s₁]⋯. T_m = (0)(1)⋯(m) is the seed of Definition 4 of chapter 1 of the PA and PrSS guide.</li>' +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂), c = ⟨c₁, c₂⟩ (Gödel’s β function).</li>' +
          '</ul>',
        '<b>Notation.</b> This page writes a sequence (a₀, a₁, …, a_{ℓ−1}) as (a₀)(a₁)⋯(a_{ℓ−1}), and the sequence of length 0 (written () in the guide) as ∅. The input may also be written like (0,1,2,1). x < y abbreviates ∃d (x + Sd = y). t ∈ P is the atomic formula P(t) (chapter 2 of the PA and PrSS guide). S applies to the next term only. · binds more tightly than +. A number is written as a term in binary form with SS0.',
        '<b>Verdict.</b> The verdict "generated" is checked by computing the expansions of the certificate. ' +
          'The verdict "not generated" assumes two facts: (1) the PrSS relation and the lexicographic order agree on generated sequences; (2) every generated sequence with largest term M is below T_{M+1}.',
      ],
    },
    'zh-Hans': {
      title: '从 PrSS 的数列到 PA 的公式',
      dark: '深色模式',
      lang: '语言',
      convert: '转换',
      examples: '示例：',
      tabDefs: '带定义的形式',
      tabInline: '单一公式',
      where: '其中各部分如下（相当于主讲解第 10 章的定义 3、定义 4）。',
      minInfo:
        '与 WF_A 并列，下面写出 PA 与 PrSS 的讲解中的最小原理语句 Min(φ)（' + pa('en', '02-pa.md', '第 2 章') + '的定义 6）。WF_A 不在讲解中，是本页构造的语句：把 Min(φ) 中的 t ∈ P 换成 t ∈ P ∧ φ(t, a)，并把 a 定为 code(A)。' + 'PA ⊢ Min(φ) 应当不成立：PA 能证明其 Min 的递归序的序型都小于 ε₀（Gentzen），而 ⊏ 的序型是 ε₀。这两点是已知的事实，本仓库没有证明。',
      copy: '复制',
      intro:
        '输入 PrSS 的数列 A，本页写出 PA 的语句 WF_A。WF_A 表示"在 PrSS 的关系中，A 以下是良基的"。' +
        '构造方法以及 PA 能否证明它，请看下面的注。（讲解只有英文版与日文版。）',
      syntax: (i) => `第 ${i.term} 项的写法不正确。数列写成 (0)(1)(2)(1) 的形式。`,
      big: () => '项过大（上限为 1000000）。',
      input: '数列 A',
      verdict: '判定',
      generated: 'A 是生成的数列。',
      notGenerated: 'A 不是生成的数列。不写出 WF_A。',
      undecided: (n) => `在展开 ${n} 次的上限内未能判定。`,
      cert: '证书',
      certNote: (k) => `m 是 A 的最大项加 1（A 为空时为 0）。共有 ${k} 个下标。本页计算了这些展开，并确认结果与 A 一致。`,
      n0: 'n₀ = π(m, ⟨s⟩)',
      n0Term: 'n̄₀（表示 n₀ 的项）',
      inlineInfo: (n) =>
        `把所有部分都替换为其定义后的单一公式（${n} 个字符）。γ_… 保留为符号。约束变量带有下标，以免名字重复。`,
      notes: [
        '<b>构造.</b> PA 与 PrSS 的讲解中没有这个构造。' +
          '本页把主讲解' + mg('en', '07-bm4-upper-order.md', '第 7 章') + '与' + mg('en', '10-bm4-upper-soundness.md', '第 10 章') + '中 φ_h 的形状移到 PA 与 PrSS 上。' +
          '去掉了主讲解中的 canon 与 Acc。它们是在 Z₂ 的模型中证明最小元原理所用的部分。' +
          '用 PA 的谓词符号 P 代替主讲解中的 ∀X（PA 与 PrSS 的讲解' + pa('en', '02-pa.md', '第 2 章') + '的定义 6）。',
        '<b>语句的含义.</b> code(A) 是满足 dec(n) = A 的最小的 n，norm(n) := code(dec(n))。在 ℕ 中，满足 Norm(n̄₀, a) 的 a 只有 code(A)。' +
          '满足 norm(x) = x 的 x 称为活跃的数。⊏ 先按数的大小排列不活跃的数，再按 PrSS 的关系排列活跃的数（即主讲解第 7 章定义 3 去掉高度条件）。' +
          'WF_A 表示："若 P 含有在 ⊏ 中位于 a 之前的元素，则在 P 的位于 a 之前的元素中有极小元。"',
        '<b>在 ℕ 中为真.</b> PrSS 的关系是良序（PA 与 PrSS 的讲解' + pa('en', '01-prss.md', '第 1 章') + '的定理 1）。因此在任何标准模型 ℕ_Y 中 WF_A 都为真。',
        '<b>PA 能否证明.</b> 本仓库没有证明。‖PrSS‖ ≤ ‖PA‖ 是 PA 与 PrSS 的讲解没有证明的方向。' +
          '‖PrSS‖ = ε₀ = ‖PA‖ 是已知的事实。但仅凭这一点，不能对本页的 φ 得出 PA ⊢ WF_A，因为 PA 能否证明良基性取决于序的写法。',
        '<b>随 A 改变的部分.</b> 语句的形状对所有 A 都相同。改变的只有 n̄₀。',
        '<b>不展开的符号.</b> 下面两个是表示原始递归函数之图、只含关于数的量词的公式（构造方法同主讲解第 7 章的性质 2）。' +
          'dec、norm 与展开是原始递归的，理由同主讲解第 7 章的性质 1。其具体形式没有确定，因此保留为符号。' +
          '<ul>' +
          '<li>γ_norm(m, a)：a = norm(m)</li>' +
          '<li>γ_exp(m, n, k, v)：v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '</ul>',
        '<b>本页固定的编码.</b>' +
          '<ul>' +
          '<li>对：⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v（康托尔配对函数）。</li>' +
          '<li>有限序列：⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i)。这是从有限序列全体到 ℕ 的双射。</li>' +
          '<li>编号：对 n = π(m, ⟨s⟩)，dec(n) := T_m[s₀][s₁]⋯。T_m = (0)(1)⋯(m) 是 PA 与 PrSS 的讲解第 1 章定义 4 的种子。</li>' +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂)，c = ⟨c₁, c₂⟩（哥德尔的 β 函数）。</li>' +
          '</ul>',
        '<b>记法.</b> 本页把数列 (a₀, a₁, …, a_{ℓ−1}) 写成 (a₀)(a₁)⋯(a_{ℓ−1})，把长度为 0 的数列（讲解中的 ()）写成 ∅。输入也可以写成 (0,1,2,1) 的形式。x < y 是 ∃d (x + Sd = y) 的缩写。t ∈ P 是原子公式 P(t)（PA 与 PrSS 的讲解第 2 章）。S 只作用于紧随其后的项。· 比 + 结合得更紧。数用 SS0 写成二进制形式的项。',
        '<b>判定.</b> "是生成的数列"这一判定，是通过计算证书中的展开来确认的。' +
          '"不是生成的数列"这一判定以下面两点为前提：(1) 在生成的数列上，PrSS 的关系与字典序一致；(2) 最大项为 M 的生成的数列都在 T_{M+1} 以下。',
      ],
    },
    'zh-Hant': {
      title: '從 PrSS 的數列到 PA 的公式',
      dark: '深色模式',
      lang: '語言',
      convert: '轉換',
      examples: '範例：',
      tabDefs: '附定義的形式',
      tabInline: '單一公式',
      where: '其中各部分如下（相當於主講解第 10 章的定義 3、定義 4）。',
      minInfo:
        '與 WF_A 並列，下面寫出 PA 與 PrSS 的講解中的最小原理語句 Min(φ)（' + pa('en', '02-pa.md', '第 2 章') + '的定義 6）。WF_A 不在講解中，是本頁構造的語句：把 Min(φ) 中的 t ∈ P 換成 t ∈ P ∧ φ(t, a)，並把 a 定為 code(A)。' + 'PA ⊢ Min(φ) 應當不成立：PA 能證明其 Min 的遞迴序的序型都小於 ε₀（Gentzen），而 ⊏ 的序型是 ε₀。這兩點是已知的事實，本儲存庫沒有證明。',
      copy: '複製',
      intro:
        '輸入 PrSS 的數列 A，本頁寫出 PA 的語句 WF_A。WF_A 表示「在 PrSS 的關係中，A 以下是良基的」。' +
        '構造方法以及 PA 能否證明它，請看下面的註。（講解只有英文版與日文版。）',
      syntax: (i) => `第 ${i.term} 項的寫法不正確。數列寫成 (0)(1)(2)(1) 的形式。`,
      big: () => '項過大（上限為 1000000）。',
      input: '數列 A',
      verdict: '判定',
      generated: 'A 是生成的數列。',
      notGenerated: 'A 不是生成的數列。不寫出 WF_A。',
      undecided: (n) => `在展開 ${n} 次的上限內未能判定。`,
      cert: '證書',
      certNote: (k) => `m 是 A 的最大項加 1（A 為空時為 0）。共有 ${k} 個下標。本頁計算了這些展開，並確認結果與 A 一致。`,
      n0: 'n₀ = π(m, ⟨s⟩)',
      n0Term: 'n̄₀（表示 n₀ 的項）',
      inlineInfo: (n) =>
        `把所有部分都替換為其定義後的單一公式（${n} 個字元）。γ_… 保留為符號。約束變數帶有下標，以免名字重複。`,
      notes: [
        '<b>構造.</b> PA 與 PrSS 的講解中沒有這個構造。' +
          '本頁把主講解' + mg('en', '07-bm4-upper-order.md', '第 7 章') + '與' + mg('en', '10-bm4-upper-soundness.md', '第 10 章') + '中 φ_h 的形狀移到 PA 與 PrSS 上。' +
          '去掉了主講解中的 canon 與 Acc。它們是在 Z₂ 的模型中證明最小元原理所用的部分。' +
          '用 PA 的謂詞符號 P 代替主講解中的 ∀X（PA 與 PrSS 的講解' + pa('en', '02-pa.md', '第 2 章') + '的定義 6）。',
        '<b>語句的含義.</b> code(A) 是滿足 dec(n) = A 的最小的 n，norm(n) := code(dec(n))。在 ℕ 中，滿足 Norm(n̄₀, a) 的 a 只有 code(A)。' +
          '滿足 norm(x) = x 的 x 稱為活躍的數。⊏ 先按數的大小排列不活躍的數，再按 PrSS 的關係排列活躍的數（即主講解第 7 章定義 3 去掉高度條件）。' +
          'WF_A 表示：「若 P 含有在 ⊏ 中位於 a 之前的元素，則在 P 的位於 a 之前的元素中有極小元。」',
        '<b>在 ℕ 中為真.</b> PrSS 的關係是良序（PA 與 PrSS 的講解' + pa('en', '01-prss.md', '第 1 章') + '的定理 1）。因此在任何標準模型 ℕ_Y 中 WF_A 都為真。',
        '<b>PA 能否證明.</b> 本儲存庫沒有證明。‖PrSS‖ ≤ ‖PA‖ 是 PA 與 PrSS 的講解沒有證明的方向。' +
          '‖PrSS‖ = ε₀ = ‖PA‖ 是已知的事實。但僅憑這一點，不能對本頁的 φ 得出 PA ⊢ WF_A，因為 PA 能否證明良基性取決於序的寫法。',
        '<b>隨 A 改變的部分.</b> 語句的形狀對所有 A 都相同。改變的只有 n̄₀。',
        '<b>不展開的符號.</b> 下面兩個是表示原始遞迴函數之圖形、只含關於數的量詞的公式（構造方法同主講解第 7 章的性質 2）。' +
          'dec、norm 與展開是原始遞迴的，理由同主講解第 7 章的性質 1。其具體形式沒有確定，因此保留為符號。' +
          '<ul>' +
          '<li>γ_norm(m, a)：a = norm(m)</li>' +
          '<li>γ_exp(m, n, k, v)：v = χ(dec(m) = dec(n)[k] ≠ dec(n))</li>' +
          '</ul>',
        '<b>本頁固定的編碼.</b>' +
          '<ul>' +
          '<li>對：⟨u, v⟩ = π(u, v) = (u+v)(u+v+1)/2 + v（康托爾配對函數）。</li>' +
          '<li>有限序列：⟨s₀, …, s_{k−1}⟩ = Σ_{i<k} 2^(s₀+⋯+s_i+i)。這是從有限序列全體到 ℕ 的雙射。</li>' +
          '<li>編號：對 n = π(m, ⟨s⟩)，dec(n) := T_m[s₀][s₁]⋯。T_m = (0)(1)⋯(m) 是 PA 與 PrSS 的講解第 1 章定義 4 的種子。</li>' +
          '<li>β(c, i) = c₁ mod (1 + (i+1)·c₂)，c = ⟨c₁, c₂⟩（哥德爾的 β 函數）。</li>' +
          '</ul>',
        '<b>記法.</b> 本頁把數列 (a₀, a₁, …, a_{ℓ−1}) 寫成 (a₀)(a₁)⋯(a_{ℓ−1})，把長度為 0 的數列（講解中的 ()）寫成 ∅。輸入也可以寫成 (0,1,2,1) 的形式。x < y 是 ∃d (x + Sd = y) 的縮寫。t ∈ P 是原子公式 P(t)（PA 與 PrSS 的講解第 2 章）。S 只作用於緊隨其後的項。· 比 + 結合得更緊。數用 SS0 寫成二進位形式的項。',
        '<b>判定.</b> 「是生成的數列」這一判定，是透過計算證書中的展開來確認的。' +
          '「不是生成的數列」這一判定以下面兩點為前提：(1) 在生成的數列上，PrSS 的關係與字典序一致；(2) 最大項為 M 的生成的數列都在 T_{M+1} 以下。',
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
      last = { ok: true, r: C.convert(text) };
    } catch (e) {
      if (e instanceof C.InputError) last = { ok: false, e };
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
    html += row(t.input, esc(C.format(r.A)));
    if (r.search.found === true) {
      html += row(t.verdict, esc(t.generated), 'good');
      const cert = 'T' + C.sub(r.search.m) + r.search.path.map((n) => '[' + n + ']').join('') + ' = A';
      html += row(t.cert, esc(cert) + '<br>' + esc(t.certNote(r.search.path.length)));
      html += row(t.n0, esc(r.n0.toString()));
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
    let defs = row('n̄₀', esc(r.n0Term));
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
      const lines = ['WF_A :≡ ' + r.sentenceDefs, r.minimum.head + ' :≡ ' + r.minimum.body, '', 'n̄₀ :≡ ' + r.n0Term];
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
