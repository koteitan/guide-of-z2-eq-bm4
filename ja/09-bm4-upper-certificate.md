[←← Root](../README-ja.md) | [← Previous](08-bm4-upper-models.md) | [English](../en/09-bm4-upper-certificate.md) | [Japanese](09-bm4-upper-certificate.md) | [Next →](10-bm4-upper-soundness.md)

# 9. BM4 の上界 3：証明書と検査器

前提

| 章 | ここで使う言葉 |
|---|---|
| [1 BM4](01-bm4.md) | 先祖 $`\prec_k`$、展開、高さ |
| [2 Z₂](02-z2.md) | 算術的な論理式 |
| [3 BM4 の整列性](03-bm4-wo.md) | ラベルの枠、安定な表現、有限反映原理、有限の行の支え、展開定理（定理 1）、例 2 |
| [8 BM4 の上界 2](08-bm4-upper-models.md) | 対 $`\langle i, x \rangle`$、$`\beta`$ 関数、図式 $`(w, e)`$、$`\mathrm{Mark}`$ |

第 10 章では、[展開](01-bm4.md#13-展開)の 1 歩で、Z₂ の各[モデル](02-z2.md#24-モデル)の中の上界が減ることを示す。そのために、[第 3 章の展開定理](03-bm4-wo.md#34-ラベルの枠と展開定理)の証明が行う推論を、数で書いた有限の表として記録する。この表を **証明書** と呼ぶ。証明書が正しいかどうかは、[算術的な論理式](02-z2.md#21-言語)で確かめられる。この章は、証明書の形と、$`\mathbb N`$ で証明書が存在することを述べる。モデルの中での意味は第 10 章で扱う。

## 9.1 図式

**定義 1（図式）.** **図式** は数の組 $`(w, e)`$ である。$`w`$ を幅、$`e`$ を印の表と呼ぶ。

```math
\mathrm{Mark}(e, k, i, j) :\iff \beta(e, \langle k, \langle i, j \rangle \rangle) = 1
```

$`\mathrm{Mark}(e, k, i, j)`$ は「列 $`i`$ は列 $`j`$ の $`k`$-[先祖](01-bm4.md#12-親と先祖)である」と読む。

**定義 2（配列の図式）.** 配列 $`A`$ の **高さ $`h`$ の図式** とは、$`w = |A|`$ で、$`k \lt h`$ かつ $`i, j \lt |A|`$ について次を満たす $`(w, e)`$ である。

```math
\mathrm{Mark}(e, k, i, j) \iff i \prec_k j
```

$`k \ge h`$ の印は何でもよい。

**例 1.** $`E_2 = (0,0)(1,1)`$ の高さ 2 の図式は、幅 2 で、印 $`\mathrm{Mark}(e, 0, 0, 1)`$ と $`\mathrm{Mark}(e, 1, 0, 1)`$ を持つ。$`E_2[1] = (0)(1)`$ の高さ 2 の図式は、幅 2 で、印 $`\mathrm{Mark}(e', 0, 0, 1)`$ だけを持つ。これは定義から手で求めた。

## 9.2 ラベル、依頼、項目

証明書に現れるものはすべて数である。

**定義 3（ラベル）.** 次の数を **ラベル** と呼ぶ。

- $`0`$：元の図式の上界。
- $`\mathrm{col}(i) := S \langle 0, i \rangle`$：元の図式の列 $`i`$。
- $`\mathrm{img}(r, j) := S \langle 1, \langle \mathrm{key}(r), j \rangle \rangle`$：依頼 $`r`$ の像の $`j`$ 番目。

**定義 4（依頼）.** **依頼** は数の組 $`r = (k, a, b, n, \mathit{lo}, m, \mathit{hi})`$ である。

- $`k`$ は行、$`a`$ は下の端、$`b`$ は上の端である。
- $`\mathit{lo}`$ は長さ $`n`$ の下の語、$`\mathit{hi}`$ は長さ $`m`$ の上の語で、どちらも $`\beta`$ 関数で符号化する。$`\mathit{lo}_i := \beta(\mathit{lo}, i)`$、$`\mathit{hi}_j := \beta(\mathit{hi}, j)`$ と書く。
- $`\mathrm{key}(r) := \langle k, \langle a, \langle b, \langle \langle n, \mathit{lo} \rangle, \langle m, \mathit{hi} \rangle \rangle \rangle \rangle \rangle`$ とする。

依頼 $`r`$ は、[第 3 章の有限反映原理](03-bm4-wo.md#34-ラベルの枠と展開定理)の入力 $`(m, \alpha, \beta, X, Y)`$ を表す。行 $`m`$ が $`k`$、$`\alpha`$ が $`a`$、$`\beta`$ が $`b`$、$`X`$ が $`\mathit{lo}`$、$`Y`$ が $`\mathit{hi}`$ にあたる。像のラベル $`\mathrm{img}(r, j)`$ は、証人 $`g_j`$ を表す。像のラベルは依頼の全体を符号に含む。したがって、同じ依頼を何度使っても、同じ像のラベルを指す。

**定義 5（項目）.** 証明書の行を **項目** と呼ぶ。

- $`\mathsf F_0(x, y) := \langle 0, \langle 0, \langle x, y \rangle \rangle \rangle`$ は「$`x \lt y`$」と読む。
- $`\mathsf F_{k+1}(x, y) := \langle 0, \langle k+1, \langle x, y \rangle \rangle \rangle`$ は「$`x \lhd_k y`$」と読む。
- $`\mathsf R(r) := \langle 1, \mathrm{key}(r) \rangle`$ は「依頼 $`r`$ は使える」と読む。

**定義 6（正しい依頼）.** $`K`$ を項目の集まりとする。依頼 $`r = (k, a, b, n, \mathit{lo}, m, \mathit{hi})`$ が $`K`$ の上で **正しい** とは、次がすべて成り立つことである。

1. $`\mathsf F_{k+1}(a, b) \in K`$。
2. $`\mathit{lo}`$ と $`\mathit{hi}`$ は、長さ $`n`$ と $`m`$ の語である。
3. $`i \lt n`$ について、$`\mathsf F_0(\mathit{lo}_i, a) \in K`$。
4. $`j \lt m`$ について、$`\mathsf F_0(a, \mathit{hi}_j) \in K`$ または $`a = \mathit{hi}_j`$。かつ $`\mathsf F_0(\mathit{hi}_j, b) \in K`$。
5. $`j \lt m`$ について、$`\mathrm{img}(r, j)`$ は、数として $`a`$、$`b`$、すべての $`\mathit{lo}_i`$、すべての $`\mathit{hi}_i`$ より大きい。

5 は数の大小だけの条件である。$`\mathbb N`$ では、$`\langle i, j \rangle \ge i, j`$ から自動的に成り立つ。第 10 章で、ラベルの値を符号の大小についての再帰で定めるときに使う。

## 9.3 規則

**定義 7（規則）.** 元の図式 $`(w, e)`$ と高さ $`h`$ を固定する。$`K`$ をすでに得た項目の集まりとする。次の表の各行は、条件が成り立つときに結論の項目を得てよいことを表す。

| 名前 | 条件 | 結論 |
|---|---|---|
| 順序 | $`i \lt j \lt w`$ | $`\mathsf F_0(\mathrm{col}(i), \mathrm{col}(j))`$ |
| 上界 | $`i \lt w`$ | $`\mathsf F_0(\mathrm{col}(i), 0)`$ |
| 先祖 | $`k \lt h`$、$`i, j \lt w`$、$`\mathrm{Mark}(e, k, i, j)`$ | $`\mathsf F_{k+1}(\mathrm{col}(i), \mathrm{col}(j))`$ |
| 推移 | $`\mathsf F_s(x, y) \in K`$、$`\mathsf F_s(y, z) \in K`$ | $`\mathsf F_s(x, z)`$ |
| 忘却 | $`\mathsf F_{k+1}(x, y) \in K`$ | $`\mathsf F_0(x, y)`$ |
| 準備 | $`r`$ は $`K`$ の上で正しい | $`\mathsf R(r)`$ |
| 前の順序 | $`\mathsf R(r) \in K`$、$`i \lt n`$、$`j \lt m`$ | $`\mathsf F_0(\mathit{lo}_i, \mathrm{img}(r, j))`$ |
| 像の上界 | $`\mathsf R(r) \in K`$、$`j \lt m`$ | $`\mathsf F_0(\mathrm{img}(r, j), a)`$ |
| 前の行 | $`\mathsf R(r) \in K`$、$`i \lt n`$、$`j \lt m`$、$`\mathsf F_{l+1}(\mathit{lo}_i, \mathit{hi}_j) \in K`$ | $`\mathsf F_{l+1}(\mathit{lo}_i, \mathrm{img}(r, j))`$ |
| 内側 | $`\mathsf R(r) \in K`$、$`i, j \lt m`$、$`\mathsf F_s(\mathit{hi}_i, \mathit{hi}_j) \in K`$ | $`\mathsf F_s(\mathrm{img}(r, i), \mathrm{img}(r, j))`$ |
| 境界 | $`\mathsf R(r) \in K`$、$`j \lt m`$、$`l \lt k`$、$`\mathsf F_{l+1}(\mathit{hi}_j, b) \in K`$ | $`\mathsf F_{l+1}(\mathrm{img}(r, j), a)`$ |

依頼の行では、$`r = (k, a, b, n, \mathit{lo}, m, \mathit{hi})`$ である。

- 初めの 3 つは、元の図式の表現から読める事実である。
- 推移と忘却は、[ラベルの枠](03-bm4-wo.md#34-ラベルの枠と展開定理)の推移律と $`x \lt_k y \Rightarrow x \lt y`$ である。
- 後ろの 5 つは、[第 3 章の定義 4](03-bm4-wo.md#34-ラベルの枠と展開定理) の証人の 5 つの条件である。$`g_j`$ を $`\mathrm{img}(r, j)`$ に置き換えてある。

どの規則も、成り立つ事実だけから成り立つ事実を導く。否定の事実は現れない。

## 9.4 表と受理

**定義 8（表）.** 数 $`n`$ と $`p`$ について、$`\mathrm{Seen}(p, t, v) :\iff \exists i \lt t \; \beta(p, i) = v`$ とする。$`(n, p)`$ が図式 $`(w, e)`$ と高さ $`h`$ についての **表** であるとは、すべての $`i \lt n`$ について、項目 $`\beta(p, i)`$ が、$`K = \{v \mid \mathrm{Seen}(p, i, v)\}`$ から 1 つの規則で得られることである。これを $`\mathrm{Trace}_{h,w,e}(n, p)`$ と書く。

**定義 9（結論）.** $`\mathrm{Concl}_{h,w',e'}(n, p, L, b')`$ を次で定める。$`L_i := \beta(L, i)`$ とする。

- $`L`$ は長さ $`w'`$ の語である。
- $`\mathrm{Seen}(p, n, \mathsf F_0(b', 0))`$。
- $`i \lt w'`$ について、$`\mathrm{Seen}(p, n, \mathsf F_0(L_i, b'))`$。
- $`i \lt j \lt w'`$ について、$`\mathrm{Seen}(p, n, \mathsf F_0(L_i, L_j))`$。
- $`k \lt h`$ と $`i, j \lt w'`$ について、$`\mathrm{Mark}(e', k, i, j)`$ なら $`\mathrm{Seen}(p, n, \mathsf F_{k+1}(L_i, L_j))`$。

**定義 10（受理）.**

```math
\mathrm{Acc}(h; w, e; w', e') :\iff \exists n \, \exists p \, \exists L \, \exists b' \, \bigl( \mathrm{Trace}_{h,w,e}(n, p) \land \mathrm{Concl}_{h,w',e'}(n, p, L, b') \bigr)
```

$`\mathrm{Acc}`$ は、「元の図式を上界 $`0`$ の下で表すラベルから、規則で、目標の図式 $`(w', e')`$ を上界 $`b'`$ の下で表すラベル $`L`$ が得られ、さらに $`b' \lt 0`$ も得られる」と読む。

**性質 1.** $`\mathrm{Acc}(h; w, e; w', e')`$ は、数の量化子だけを持つ論理式で書ける。

**証明の概略.** ラベル、依頼、項目、語、表はどれも数である。規則の条件は、等号、数の順序 $`\exists d \, (x + S d = y)`$、$`\beta`$ 関数、数の量化子だけで書ける。$`\beta`$ 関数は $`+`$ と $`\cdot`$ と数の量化子で定義できる。$`\square`$

$`\mathrm{Acc}`$ には、整列順序も[行の関係](08-bm4-upper-models.md#83-モデルの中の超限再帰と行の関係)も、ラベルの値も現れない。写しの像の点を選ぶことは、集合の量化子を必要とする。証明書は、像を $`\mathrm{img}(r, j)`$ という名前で書くだけで、点を選ばない。点はモデルの中で後から選ぶ（第 10 章）。

## 9.5 例

**例 2.** 例 1 の 2 つの図式について、高さ 2 の証明書を作る。これは[第 3 章の例 2](03-bm4-wo.md#34-ラベルの枠と展開定理) の推論をそのまま書いたものである。依頼を次の 2 つとする。$`()`$ は長さ 0 の語である。

```math
r_1 := (1, \mathrm{col}(0), \mathrm{col}(1), 0, (), 1, (\mathrm{col}(0))), \qquad
r_2 := (1, \mathrm{col}(0), \mathrm{col}(1), 1, (\mathrm{img}(r_1, 0)), 1, (\mathrm{col}(0)))
```

表は次の 11 行である。

| 行 | 項目 | 規則 | 使う行 |
|---|---|---|---|
| 0 | $`\mathsf F_0(\mathrm{col}(0), \mathrm{col}(1))`$ | 順序 | |
| 1 | $`\mathsf F_0(\mathrm{col}(0), 0)`$ | 上界 | |
| 2 | $`\mathsf F_2(\mathrm{col}(0), \mathrm{col}(1))`$ | 先祖（$`k = 1`$） | |
| 3 | $`\mathsf F_1(\mathrm{col}(0), \mathrm{col}(1))`$ | 先祖（$`k = 0`$） | |
| 4 | $`\mathsf R(r_1)`$ | 準備 | 2、0 |
| 5 | $`\mathsf F_0(\mathrm{img}(r_1, 0), \mathrm{col}(0))`$ | 像の上界 | 4 |
| 6 | $`\mathsf F_1(\mathrm{img}(r_1, 0), \mathrm{col}(0))`$ | 境界（$`l = 0`$） | 4、3 |
| 7 | $`\mathsf R(r_2)`$ | 準備 | 2、5、0 |
| 8 | $`\mathsf F_0(\mathrm{img}(r_1, 0), \mathrm{img}(r_2, 0))`$ | 前の順序 | 7 |
| 9 | $`\mathsf F_0(\mathrm{img}(r_2, 0), \mathrm{col}(0))`$ | 像の上界 | 7 |
| 10 | $`\mathsf F_1(\mathrm{img}(r_1, 0), \mathrm{img}(r_2, 0))`$ | 前の行（$`l = 0`$） | 7、6 |

$`r_1`$ と $`r_2`$ の上の語の成分は $`\mathrm{col}(0)`$ で、下の端 $`a = \mathrm{col}(0)`$ と等しい。よって定義 6 の 4 の前半は $`a = \mathit{hi}_0`$ で満たされる。

結論は $`L := (\mathrm{img}(r_1, 0), \mathrm{img}(r_2, 0))`$、$`b' := \mathrm{col}(0)`$ である。

- $`\mathsf F_0(b', 0)`$ は行 1。
- $`L_0, L_1`$ が $`b'`$ より下であることは、行 5 と行 9。
- $`L_0 \lt L_1`$ は行 8。
- 印 $`\mathrm{Mark}(e', 0, 0, 1)`$ に対する $`\mathsf F_1(L_0, L_1)`$ は行 10。

よって $`\mathrm{Acc}(2; 2, e; 2, e')`$ である。[第 3 章の例 2](03-bm4-wo.md#34-ラベルの枠と展開定理) の記号では、$`\mathrm{img}(r_1, 0)`$ が $`\mu_0`$、$`\mathrm{img}(r_2, 0)`$ が $`\mu_1`$、$`\mathrm{col}(0)`$ が $`\lambda_0`$ にあたる。この表は手で作った。

## 9.6 ℕ で証明書が存在すること

**定理 1（証明書の存在）.** $`A`$ を[生成された配列](01-bm4.md#14-種生成された配列bm4-の関係)とし、$`\mathrm{ht}(A) \le h`$、$`A[n] \ne A`$ とする。$`(w, e)`$ を $`A`$ の高さ $`h`$ の図式、$`(w', e')`$ を $`A[n]`$ の高さ $`h`$ の図式とする。このとき、$`\mathbb N`$ で $`\mathrm{Acc}(h; w, e; w', e')`$ が成り立つ。

**証明.** 証明書の規則から、ラベルの枠を作る。

- ラベルは、$`0`$、$`\mathrm{col}(i)`$、$`\mathrm{img}(r, j)`$ から作られる数である。
- $`x \lt y`$ を「$`\mathsf F_0(x, y)`$ で終わる表がある」で定める。
- $`x \lt_k y`$ を「$`k \lt h`$ かつ、$`\mathsf F_{k+1}(x, y)`$ で終わる表がある」で定める。

この枠が[第 3 章の定理 1](03-bm4-wo.md#34-ラベルの枠と展開定理) の仮定を満たすことを確かめる。

- 忘却の規則から $`x \lt_k y \Rightarrow x \lt y`$ である。よってラベルの枠である。
- 推移の規則から、$`\lt`$ と $`\lt_k`$ は推移的である。
- $`x \lt_k y`$ なら $`k \lt h`$ なので、[有限の行の支え](03-bm4-wo.md#34-ラベルの枠と展開定理)を持つ。
- 有限反映原理：入力 $`(m, \alpha, \beta, X, Y)`$ について、依頼 $`r := (m, \alpha, \beta, |X|, X, |Y|, Y)`$ をとる。入力の仮定から、$`r`$ は正しい。準備の規則で $`\mathsf R(r)`$ を得る。$`g_j := \mathrm{img}(r, j)`$ とする。証人の 5 つの条件は、それぞれ後ろの 5 つの規則の 1 回の適用で得られる。

2 つの表をつなげた列も表である。規則は $`K`$ について単調だからである。

元の配列 $`A`$ の表現を $`\rho(i) := \mathrm{col}(i)`$ とする。順序と上界の規則から、$`\rho`$ は増加し、$`0`$ で上から押さえられる。$`A`$ の先祖の関係は行 $`k \lt \mathrm{ht}(A) \le h`$ にだけあるので、先祖の規則から $`\rho`$ は[安定な表現](03-bm4-wo.md#34-ラベルの枠と展開定理)である。

[第 3 章の定理 1](03-bm4-wo.md#34-ラベルの枠と展開定理) から、ラベル $`\beta' \lt 0`$ と、$`\beta'`$ で上から押さえられる $`A[n]`$ の安定な表現 $`\lambda`$ がある。必要な事実の表をすべてつなげて 1 つの表 $`(n, p)`$ にする。$`L := (\lambda(0), \ldots, \lambda(w'-1))`$、$`b' := \beta'`$ とすれば、結論が成り立つ。$`\square`$

この枠の $`\lt`$ が整礎かどうかは、証明に使わない。[第 3 章の定理 1](03-bm4-wo.md#34-ラベルの枠と展開定理) は整礎性を仮定しないからである。

## このリポジトリでの使われ方

| 使う章 | 使う言葉 |
|---|---|
| [10 BM4 の上界 4](10-bm4-upper-soundness.md) | ラベル、依頼、項目、規則、表、$`\mathrm{Acc}`$、性質 1、定理 1 |
| README「証明の形」 | 証明書、$`\mathrm{Acc}`$ |
