[←← Root](../README-ja.md) | [← Previous](09-bm4-upper-certificate.md) | [English](../en/10-bm4-upper-soundness.md) | [Japanese](10-bm4-upper-soundness.md) | [Next →](11-bm4-upper-assembly.md)

# 10. BM4 の上界 4：モデルの中の健全性と最小元の原理

前提

| 章 | ここで使う言葉 |
|---|---|
| [2 Z₂](02-z2.md) | 算術的な論理式、$`\mathrm{Min}(\varphi)`$ |
| [7 BM4 の上界 1](07-bm4-upper-order.md) | $`\mathrm{dec}`$、$`\mathrm{Act}_h`$、$`\sqsubset_h`$、性質 2 |
| [8 BM4 の上界 2](08-bm4-upper-models.md) | 最小数原理、$`M`$ の整列順序、行の関係 $`\lhd_k`$、補題 1、補題 2、性質 3、$`\mathrm{Rep}`$、前向き、定理 2 |
| [9 BM4 の上界 3](09-bm4-upper-certificate.md) | ラベル、依頼、項目、規則、表、$`\mathrm{Acc}`$、定理 1 |

この章では、まず、Z₂ の任意の[モデル](02-z2.md#24-モデル) $`M`$ の中で[証明書](09-bm4-upper-certificate.md)が正しいことを示す（10.1 節から 10.3 節）。次に、[提示](02-z2.md#25-最小原理と提示) $`\varphi_h`$ を定義し（10.4 節）、$`\mathrm{Min}(\varphi_h)`$ がすべてのモデルで真であることを示す（10.5 節）。

## 10.1 ラベルの値

$`M`$ を Z₂ のモデル、$`W`$ を $`M`$ の[整列順序](08-bm4-upper-models.md#82-図表と順序型)、$`E`$ をその[行の関係](08-bm4-upper-models.md#83-モデルの中の超限再帰と行の関係)とする。$`h`$ を $`M`$ の数とし、$`\mathrm{Rep}(w, e; f, b)`$ が成り立つとする（[第 8 章の定義 8](08-bm4-upper-models.md#88-種と最初の表現)）。

**定義 1（値）.** ラベルからその値への対応 $`D`$ を、次の 3 つの節で定める。

- $`D(0) = b`$。
- $`i \lt w`$ なら $`D(\mathrm{col}(i)) = f_i`$。
- $`r = (k, a, b_r, n, \mathit{lo}, m, \mathit{hi})`$、$`j \lt m`$ で、$`r`$ のすべての成分が数として $`\mathrm{img}(r, j)`$ より小さいとき、$`D(\mathrm{img}(r, j)) = v_j`$。ここで $`v`$ は、次を満たす語のうち数として最小のものである。
  - $`D(a)`$、$`D(b_r)`$、$`D(\mathit{lo}_i)`$、$`D(\mathit{hi}_j)`$ がすべて定まる。
  - $`v`$ は、$`D(a) \lhd_k D(b_r)`$ による反映で、下の組 $`D(\mathit{lo})`$ と上の組 $`D(\mathit{hi})`$ から得られる像の条件（[第 8 章の補題 2](08-bm4-upper-models.md#83-モデルの中の超限再帰と行の関係) の 4 つの条件）を満たす。

**性質 1.** 定義 1 を満たす $`D`$ は、$`M`$ の集合として存在する。各ラベルの値は高々 1 つである。

**証明の概略.** 第 3 の節は、$`\mathrm{img}(r, j)`$ より数として小さいラベルの値だけを読む。よって、$`D`$ は符号の大小についての再帰で定まる。対 $`\langle x, y \rangle`$ の全体を第 1 成分で並べた $`M`$ の整列順序を作り、[第 8 章の補題 1](08-bm4-upper-models.md#83-モデルの中の超限再帰と行の関係) を使う。値が 1 つであることは、ラベルの符号が単射であることと、最小の語が 1 つであることから従う。$`\square`$

[依頼](09-bm4-upper-certificate.md#92-ラベル依頼項目)ごとに、像の語 $`v`$ は 1 つだけ選ばれる。同じ依頼のどの像のラベルも、同じ $`v`$ の成分を値に持つ。選び方は「数として最小」なので、選択関数は使わない。

## 10.2 規則が真を保つこと

**定義 2（真の項目）.**

- $`\mathsf F_0(x, y)`$ が **真** とは、$`D(x)`$ と $`D(y)`$ が定まり、$`D(x) \lt_W D(y)`$ であることである。
- $`\mathsf F_{k+1}(x, y)`$ が真とは、$`D(x) \lt_W D(y)`$ かつ $`D(x) \lhd_k D(y)`$ であることである。
- $`\mathsf R(r)`$ が真とは、$`r`$ が定義 6 の 5（第 9 章）を満たし、定義 1 の最小の語 $`v`$ が存在することである。

真の[項目](09-bm4-upper-certificate.md#92-ラベル依頼項目)の全体は、$`W`$、$`E`$、$`D`$ をパラメータとする[内包](02-z2.md#22-公理)で、$`M`$ の集合になる。

**補題 1（1 つの規則）.** $`K`$ のすべての項目が真で、項目 $`v`$ が $`K`$ から 1 つの[規則](09-bm4-upper-certificate.md#93-規則)で得られるなら、$`v`$ は真である。

**証明.** 規則ごとに確かめる。

- 順序、上界、先祖：$`\mathrm{Rep}(w, e; f, b)`$ の条件である。先祖では、$`f_i \lhd_k f_j`$ から $`f_i \lt_W f_j`$ も従う。
- 推移：$`\lt_W`$ と $`\lhd_k`$ は推移的である（[第 8 章の性質 3](08-bm4-upper-models.md#83-モデルの中の超限再帰と行の関係)）。$`D`$ の値は 1 つなので、中央の点は一致する。
- 忘却：$`\lhd_k`$ の部分を捨てる。
- 準備：$`\mathsf F_{k+1}(a, b_r)`$ が真なので $`D(a) \lhd_k D(b_r)`$ である。下の語と上の語の項目が真なので、値は[第 8 章の補題 2](08-bm4-upper-models.md#83-モデルの中の超限再帰と行の関係) の仮定を満たす。補題 2 から像の語が存在し、[最小数原理](08-bm4-upper-models.md#81-モデルの中の符号化)から最小の語が存在する。
- 前の順序、像の上界、前の行、内側、境界：最小の語 $`v`$ は[第 8 章の補題 2](08-bm4-upper-models.md#83-モデルの中の超限再帰と行の関係) の 4 つの条件を満たす。$`D(\mathrm{img}(r, j)) = v_j`$ なので、それぞれの結論はその条件の 1 つである。

$`\mathsf R(r)`$ のどの使用も同じ $`v`$ を指す。そのため、異なる像の間の「内側」の事実も互いに矛盾しない。$`\square`$

**補題 2（最初の誤った行）.** $`M`$ で $`\mathrm{Trace}_{h,w,e}(n, p)`$ が成り立てば、表のすべての項目は真である。$`n`$ は標準でなくてよい。

**証明.** 偽の項目を持つ行の番号 $`i \lt n`$ の集合 $`B`$ を、内包で作る。$`B`$ が空でないとする。最小数原理で最小の元 $`i`$ をとる。$`i`$ より前の行の項目はすべて真である。行 $`i`$ の項目はそれらから 1 つの規則で得られるので、補題 1 から真である。これは $`i \in B`$ に反する。$`\square`$

## 10.3 上界の移動

**定理 1（上界の移動）.** $`M`$ で $`\mathrm{Rep}(w, e; f, b)`$ と $`\mathrm{Acc}(h; w, e; w', e')`$ が成り立つとする。このとき、ある $`d \lt_W b`$ と語 $`g`$ があって、$`\mathrm{Rep}(w', e'; g, d)`$ が成り立つ。

**証明.** $`\mathrm{Acc}`$ の証人を $`n, p, L, b'`$ とする。定義 1 の $`D`$ をとる。補題 2 から、表の項目はすべて真である。

- $`\mathsf F_0(b', 0)`$ が真なので、$`d := D(b') \lt_W D(0) = b`$ である。
- $`g_i := D(L_i)`$ とする。$`\mathsf F_0(L_i, b')`$ が真なので値は定まり、$`g_i \lt_W d`$ である。語 $`g`$ は内包で作る。
- $`i \lt j`$ について $`\mathsf F_0(L_i, L_j)`$ が真なので、$`g_i \lt_W g_j`$ である。
- 印 $`\mathrm{Mark}(e', k, i, j)`$ について $`\mathsf F_{k+1}(L_i, L_j)`$ が真なので、$`g_i \lhd_k g_j`$ である。$`\square`$

1 つの証明書は、元の[図式](09-bm4-upper-certificate.md#91-図式)のどの表現にも使える。証明書は $`W`$ も $`E`$ も $`f`$ も見ないからである。

## 10.4 提示 φ_h

高さ $`h`$ をメタ理論の自然数とし、$`\bar h`$ をその数字とする。[第 7 章の性質 2](07-bm4-upper-order.md#71-配列の番号) から、次の[原始再帰的](07-bm4-upper-order.md#71-配列の番号)な関数のグラフを表す、数の量化子だけを持つ論理式をとる。条件 $`P`$ について、$`P`$ が真なら 1、偽なら 0 となる値を $`\chi(P)`$ と書く。

- $`n \mapsto \chi(\mathrm{Act}_h(n))`$。
- $`n \mapsto |\mathrm{dec}(n)|`$（列の数）。
- $`(m, n, k) \mapsto \chi(\mathrm{dec}(m) = \mathrm{dec}(n)[k] \ne \mathrm{dec}(n))`$。
- $`(c, k, i, j) \mapsto`$ 「$`\mathrm{dec}(c)`$ で列 $`i`$ は列 $`j`$ の $`k`$-先祖である」の $`\chi`$ の値。

これらの論理式が $`\mathbb N`$ でない $`M`$ で何を意味するかは、使わない。

**定義 3（φ_h の部品）.** 以下はどれも、数の量化子だけを持つ論理式である。

- $`\mathrm{good}(x)`$：$`\mathrm{Act}_h(x)`$ のグラフの論理式。
- $`\mathrm{raw}(y, x)`$：$`\mathrm{good}(x)`$ かつ、ある $`k`$ で $`\mathrm{dec}(y) = \mathrm{dec}(x)[k] \ne \mathrm{dec}(x)`$。
- $`\mathrm{cand}(x, d)`$：$`d = \langle w, e \rangle`$、$`w = |\mathrm{dec}(x)|`$ で、すべての $`k \lt \bar h`$ と $`i, j \lt w`$ について次の 2 つが成り立つ。
  - $`\mathrm{Mark}(e, k, i, j) \to i \lt j`$。
  - $`\mathrm{Mark}(e, k, i, j) \leftrightarrow`$（$`\mathrm{dec}(x)`$ で列 $`i`$ は列 $`j`$ の $`k`$-先祖）。
- $`\mathrm{canon}(x, d)`$：$`\mathrm{cand}(x, d) \land \forall c \lt d \; \lnot \mathrm{cand}(x, c)`$。
- $`\mathrm{act}(x)`$：$`\mathrm{good}(x) \land \exists d \; \mathrm{canon}(x, d)`$。
- $`\mathrm{step}(y, x)`$：$`\mathrm{raw}(y, x)`$ かつ、ある $`d_y, d_x`$ で、$`\mathrm{canon}(y, d_y)`$、$`\mathrm{canon}(x, d_x)`$、$`d_x = \langle w, e \rangle`$、$`d_y = \langle u, f \rangle`$、$`\mathrm{Acc}(\bar h; w, e; u, f)`$。
- $`\mathrm{Path}(y, x)`$：ある $`n \ne 0`$ と $`\beta`$ で符号化した列 $`c`$ があって、$`\beta(c, 0) = y`$、$`\beta(c, n) = x`$、すべての $`i \lt n`$ で $`\mathrm{step}(\beta(c, i), \beta(c, i+1))`$。

$`\mathrm{cand}`$ の最初の条件を **前向きの見張り** と呼ぶ。$`\mathrm{cand}(x, d)`$ を満たす $`d`$ を、$`x`$ の **記述** と呼ぶ。

**定義 4（φ_h）.**

```math
\varphi_h(y, x) :\iff
\bigl( \lnot \mathrm{act}(y) \land \lnot \mathrm{act}(x) \land y \lt x \bigr)
\lor \bigl( \lnot \mathrm{act}(y) \land \mathrm{act}(x) \bigr)
\lor \bigl( \mathrm{act}(y) \land \mathrm{act}(x) \land \mathrm{Path}(y, x) \bigr)
```

**性質 2.** $`\varphi_h`$ は[算術的な論理式](02-z2.md#21-言語)である。

**証明.** 部品はどれも数の量化子だけを持つ（$`\mathrm{Acc}`$ については[第 9 章の性質 1](09-bm4-upper-certificate.md#94-表と受理)）。自由変数は 2 つの数の変数だけなので、集合の項も $`\in`$ も現れない。$`\square`$

**性質 3.** $`\mathbb N`$ で、すべての $`y, x`$ について $`\varphi_h(y, x) \iff y \sqsubset_h x`$ である。

**証明.** $`\mathbb N`$ で各部品を読む。

- $`\mathrm{good}(x) \iff \mathrm{Act}_h(x)`$ である。
- 各 $`x`$ は記述を持つ。$`\mathrm{dec}(x)`$ の高さ $`h`$ の図式が記述である。先祖は左にあるので、前向きの見張りは自動的に成り立つ。最小数原理で $`\mathrm{canon}`$ の記述もある。よって $`\mathrm{act}(x) \iff \mathrm{Act}_h(x)`$ である。
- $`\mathrm{raw}(y, x)`$ のとき、$`\mathrm{dec}(x)`$ の高さは $`h`$ 以下なので、[第 9 章の定理 1](09-bm4-upper-certificate.md#96-ℕ-で証明書が存在すること) から $`\mathrm{Acc}`$ が成り立つ。よって $`\mathrm{step}(y, x) \iff \mathrm{raw}(y, x)`$ である。
- $`\mathrm{Path}`$ は $`\mathrm{step}`$ の推移閉包である。$`\mathrm{Act}_h(y)`$ と $`\mathrm{Act}_h(x)`$ のとき、$`\mathrm{dec}(x)`$ から $`\mathrm{dec}(y)`$ への[展開](01-bm4.md#13-展開)の道の途中の配列は高さ $`h`$ 以下である。その番号として $`\mathrm{code}`$ の値をとれば、道の各段は $`\mathrm{step}`$ を満たす。よって $`\mathrm{Path}(y, x) \iff \mathrm{dec}(y) \lt \mathrm{dec}(x)`$ である。

これは[第 7 章の定義 3](07-bm4-upper-order.md#72-詰め物つきの順序) と同じである。$`\square`$

$`\mathbb N`$ では、前向きの見張りと証明書の条件は何も削らない。これらは、標準でないモデルで最小元の原理を示すために入れてある。

## 10.5 最小元の原理

**補題 3（記述の一意性）.** $`M`$ で、各 $`x`$ について $`\mathrm{canon}(x, d)`$ を満たす $`d`$ は高々 1 つである。

**証明.** $`d \lt d'`$ がどちらも $`\mathrm{canon}`$ なら、$`d'`$ の条件 $`\forall c \lt d' \; \lnot \mathrm{cand}(x, c)`$ に反する。$`\square`$

補題 3 から、道の隣り合う 2 段は、共通の点について同じ記述を使う。

**補題 4（道の最小元）.** $`M`$ の中に、関係 $`\mathrm{step}`$ と、$`W`$ の点への「順位」の関係 $`\mathrm{rk}(x, \alpha)`$ があり、どちらも $`M`$ の集合であるとする。次を仮定する。

```math
\mathrm{rk}(x, \alpha) \land \mathrm{step}(y, x) \implies \exists \gamma \lt_W \alpha \; \mathrm{rk}(y, \gamma)
```

$`X`$ を、順位を持つ元を含む $`M`$ の集合とする。このとき、ある $`x \in X`$ があって、$`\mathrm{Path}(y, x)`$ を満たす $`y \in X`$ は無い。

**証明.** $`Q := X \cup \{z \mid \exists y \in X \; \mathrm{Path}(y, z)\}`$ を内包で作る。$`Q`$ の元が持つ順位の集合 $`R`$ を内包で作る。$`R`$ は空でないので、$`W`$ の最小元 $`\alpha`$ と、$`\mathrm{rk}(z, \alpha)`$ を満たす $`z \in Q`$ がある。

- $`z`$ は、$`Q`$ の中に $`\mathrm{step}`$ の前の点を持たない。$`\mathrm{step}(u, z)`$ かつ $`u \in Q`$ なら、仮定から $`u`$ は $`\alpha`$ より小さい順位を持ち、$`\alpha`$ の最小性に反する。
- $`y \in X`$ と $`\mathrm{Path}(y, z)`$ があるとする。列の最後の段をとると、$`\mathrm{step}(u, z)`$ で、$`u = y`$ または $`\mathrm{Path}(y, u)`$ を満たす $`u`$ がある。どちらでも $`u \in Q`$ なので、前の項に反する。
- $`z \in Q`$ なので、$`z \in X`$ か、ある $`y \in X`$ で $`\mathrm{Path}(y, z)`$ である。後者は前の項で除かれた。よって $`z \in X`$ である。$`\square`$

最後の段をとるには、$`n \ne 0`$ から $`n = S(n')`$ とする前者の公理と、$`\beta`$ の符号の性質だけを使う。道の長さが標準でなくても、道に沿った帰納法は要らない。

**定理 2（最小元の原理）.** $`M`$ を Z₂ のモデルとする。$`M \models \mathrm{Min}(\varphi_h)`$ である。

**証明.** [第 8 章の定理 2](08-bm4-upper-models.md#88-種と最初の表現) を $`H = h`$ に使う。$`M`$ の整列順序 $`W`$、高さ $`\overline{h+1}`$ の行の関係 $`E`$、点 $`p`$ があって、高さ $`\bar h`$ の[前向き](08-bm4-upper-models.md#88-種と最初の表現)の図式はどれも $`p`$ の下に表現を持つ。

順位を次で定める。$`\mathrm{rk}(x, \alpha)`$ は、ある $`d`$ と $`g`$ があって、$`\mathrm{canon}(x, d)`$ かつ $`\mathrm{Rep}(d; g, \alpha)`$ であることである。これは $`M`$ の集合である。

- $`\mathrm{act}(x)`$ なら、$`x`$ の記述 $`d`$ は前向きの見張りを満たす。よって $`\mathrm{rk}(x, p)`$ である。
- $`\mathrm{rk}(x, \alpha)`$ と $`\mathrm{step}(y, x)`$ を仮定する。$`\mathrm{step}`$ の記述 $`d_x`$ は、補題 3 から順位の記述と同じである。$`\mathrm{Acc}`$ と定理 1 から、ある $`\gamma \lt_W \alpha`$ で $`\mathrm{Rep}(d_y; g', \gamma)`$ となる。よって $`\mathrm{rk}(y, \gamma)`$ である。

空でない集合 $`X`$ をとる。

- $`X`$ が $`\mathrm{act}`$ でない元を持つとき：そのうち数として最小のもの $`x`$ を、最小数原理でとる。$`\varphi_h(y, x)`$ を満たす $`y`$ は、$`\mathrm{act}`$ でなく $`y \lt x`$ を満たすものだけである。よって $`x`$ は $`X`$ の中で極小である。
- $`X`$ のすべての元が $`\mathrm{act}`$ のとき：すべての元が順位を持つ。補題 4 で $`x \in X`$ をとる。$`y \in X`$ について $`\varphi_h(y, x)`$ は $`\mathrm{Path}(y, x)`$ を意味するので、そのような $`y`$ は無い。

どちらの場合も、$`X`$ は $`\varphi_h`$ について極小な元を持つ。$`\square`$

この証明は、$`\mathrm{good}`$ や $`\mathrm{raw}`$ の標準でない点での意味を使わない。使うのは、前向きの見張り、記述の一意性、証明書の健全性（定理 1）だけである。

## このリポジトリでの使われ方

| 使う章 | 使う言葉 |
|---|---|
| [11 BM4 の上界 5](11-bm4-upper-assembly.md) | $`\varphi_h`$、性質 2、性質 3、定理 2 |
| README「証明の形」 | 定理 1、定理 2 |
