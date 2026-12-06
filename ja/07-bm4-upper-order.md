[←← Root](../README-ja.md) | [← Previous](06-bm4-lower-machine.md) | [English](../en/07-bm4-upper-order.md) | [Japanese](07-bm4-upper-order.md) | [Next →](08-bm4-upper-models.md)

# 7. BM4 の上界 1：配列の番号付けと詰め物つきの順序

前提

| 章 | ここで使う言葉 |
|---|---|
| [1 BM4](01-bm4.md) | 展開、種、$`\mathcal G`$、$`\lt`$ |
| [2 Z₂](02-z2.md) | 算術的な論理式、計算可能な関係、提示 |
| [3 BM4 の整列性](03-bm4-wo.md) | BM4 の順序 |
| [4 主定理と証明の形](04-main.md) | 定理 3、性質 1、性質 2 |

この章から第 11 章までは、[第 4 章の定理 3](04-main.md#44-bm4-の上界の形)（BM4 の上界）を示す。高さ $`h`$ を 1 つ固定する。この章は、$`\mathbb N`$ 上の順序 $`\sqsubset_h`$ を定義する。$`\sqsubset_h`$ は、BM4 の配列の番号を [BM4 の順序](03-bm4-wo.md#37-bm4-の順序と順序数)で並べ、ほかの数を前に詰めたものである。第 10 章で、$`\sqsubset_h`$ を定義する[算術的な論理式](02-z2.md#21-言語) $`\varphi_h`$ を作る。

## 7.1 配列の番号

**定義 1（番号）.** $`\mathbb N`$ から $`\mathbb N \times (\mathbb N \text{ の有限列})`$ への計算可能な全射を 1 つ固定する。$`n`$ がそれで $`(h', (s_0, \ldots, s_{k-1}))`$ に写るとき、次のように定める。

```math
\mathrm{dec}(n) := E_{h'}[s_0][s_1] \cdots [s_{k-1}]
```

- $`\mathrm{dec}`$ は $`\mathbb N`$ から $`\mathcal G`$ への全射である。
- $`A \in \mathcal G`$ について、$`\mathrm{code}(A)`$ は $`\mathrm{dec}(n) = A`$ を満たす最小の $`n`$ である。
- $`\mathrm{norm}(n) := \mathrm{code}(\mathrm{dec}(n))`$ とする。$`\mathrm{norm}(n) \le n`$ であり、$`\mathrm{norm}(m) = \mathrm{norm}(n) \iff \mathrm{dec}(m) = \mathrm{dec}(n)`$ である。

**性質 1.** $`\mathrm{dec}`$、配列の高さ、[展開](01-bm4.md#13-展開)、[先祖](01-bm4.md#12-親と先祖)の関係 $`x \prec_k t`$、$`\mathrm{norm}`$ は原始再帰的である。

**証明の概略.** 配列を数で表せば、展開と親の計算は有界な探索と有界な繰り返しで書ける。$`\mathrm{norm}(n)`$ は $`n`$ 以下の数の有界な探索で求まる。$`\square`$

**性質 2.** 原始再帰的な関数 $`F`$ ごとに、数の量化子だけを持つ算術的な論理式 $`\gamma_F(x, y)`$ があって、$`\mathbb N`$ で $`\gamma_F(x, y) \iff F(x) = y`$ となる。

**証明の概略.** 原始再帰の図式についての帰納法を使う。原始再帰の段は、計算の経過を Gödel の $`\beta`$ 関数で 1 つの数に符号化して書く。$`\square`$

$`\gamma_F`$ が $`\mathbb N`$ でない Z₂ の[モデル](02-z2.md#24-モデル)で何を意味するかは、何も保証しない。第 10 章の作り方は、このことに頼らないようにしてある。

## 7.2 詰め物つきの順序

**定義 2（活きた番号）.** 数 $`n`$ が **高さ $`h`$ で活きている** とは、$`\mathrm{norm}(n) = n`$ かつ $`\mathrm{ht}(\mathrm{dec}(n)) \le h`$ であることである。これを $`\mathrm{Act}_h(n)`$ と書く。活きた番号は、高さ $`h`$ 以下の[生成された配列](01-bm4.md#14-種生成された配列bm4-の関係)と 1 対 1 に対応する。

**定義 3（詰め物つきの順序）.** $`y \sqsubset_h x`$ を、次の 3 つのどれかが成り立つことで定める。

1. $`\lnot \mathrm{Act}_h(y)`$、$`\lnot \mathrm{Act}_h(x)`$、かつ $`y \lt x`$（数の大小）。
2. $`\lnot \mathrm{Act}_h(y)`$ かつ $`\mathrm{Act}_h(x)`$。
3. $`\mathrm{Act}_h(y)`$、$`\mathrm{Act}_h(x)`$、かつ $`\mathrm{dec}(y) \lt \mathrm{dec}(x)`$（BM4 の順序）。

活きていない数は数の大小の順で前に並ぶ。活きた番号はその後に BM4 の順序で並ぶ。

**例 1.** 高さ 0 の生成された配列は、0 行の列を $`k`$ 本並べた $`()^k`$（$`k \ge 0`$）である。$`k \ge 1`$ なら $`()^k = E_1[k-1]`$ であり、$`()^0 = \varnothing = E_1[0][0]`$ である。$`()^k`$ の列は親を持たないので、$`()^k[n] = ()^{k-1}`$ である。よって BM4 の順序では $`()^j \lt ()^k \iff j \lt k`$ である。よって $`h = 0`$ のとき、$`\sqsubset_0`$ は活きていない数を数の大小で並べ、その後に $`\mathrm{code}(()^0), \mathrm{code}(()^1), \ldots`$ を並べた順序である。これは定義から手で導いた。

**性質 3.** $`\sqsubset_h`$ は $`\mathbb N`$ 上の狭義の全順序である。

**証明.** 活きているかどうかで場合を分ける。活きた番号どうしでは、BM4 の順序の推移律と三分律（[第 4 章の性質 1](04-main.md#42-bm4-についての準備)）を使う。$`\mathrm{dec}(y) = \mathrm{dec}(x)`$ なら、どちらも $`\mathrm{norm}`$ の値なので $`y = x`$ である。$`\square`$

**性質 4.** $`\sqsubset_h`$ は計算可能である。

**証明.** $`y \sqsubset_h x`$ は、原始再帰的な述語の存在量化で書ける。3 の場合の証人は、$`\mathrm{dec}(x)`$ から $`\mathrm{dec}(y)`$ への展開の添字の列である。補集合 $`\lnot (y \sqsubset_h x)`$ は、性質 3 より $`y = x \lor x \sqsubset_h y`$ と同値なので、これも同じ形で書ける。どちらも帰納的可算なので、Post の定理から計算可能である。$`\square`$

補集合が帰納的可算であることには、BM4 の順序の三分律を使う。

**補題 1（種の下の埋め込み）.** $`A, B \lt E_h`$ かつ $`A \lt B`$ なら、$`\mathrm{code}(A) \sqsubset_h \mathrm{code}(B)`$ である。

**証明.** $`\mathrm{ht}(E_h) = h`$ で、高さは展開で増えない（[第 4 章の性質 2](04-main.md#42-bm4-についての準備)）。よって $`\mathrm{ht}(A), \mathrm{ht}(B) \le h`$ であり、$`\mathrm{code}(A)`$ と $`\mathrm{code}(B)`$ は活きている。定義 3 の 3 の場合が使える。$`\square`$

補題 1 の写像 $`\mathrm{code}`$ が、[第 4 章の定理 3](04-main.md#44-bm4-の上界の形) の $`g`$ になる。残りは、$`\sqsubset_h`$ を定義する[提示](02-z2.md#25-最小原理と提示) $`\varphi_h`$ を作ることである。すなわち、次の 2 つを満たす算術的な論理式 $`\varphi_h`$ を作る。

- $`\mathbb N`$ で $`\varphi_h(y, x) \iff y \sqsubset_h x`$。
- $`\mathrm{Z}_2 \vdash \mathrm{Min}(\varphi_h)`$。

1 つ目の条件だけなら、性質 2 からすぐに得られる。難しいのは 2 つ目である。$`\mathrm{Min}(\varphi_h)`$ は Z₂ のすべてのモデルで真でなければならない（第 11 章の完全性定理を使う）。標準でないモデルでは、性質 2 の論理式は意味を保証されない。そこで第 9 章で、展開の 1 歩ごとに付ける「証明書」を導入する。

## このリポジトリでの使われ方

| 使う章 | 使う言葉 |
|---|---|
| [10 BM4 の上界 4](10-bm4-upper-soundness.md) | $`\mathrm{dec}`$、$`\mathrm{Act}_h`$、$`\sqsubset_h`$、性質 2 |
| [11 BM4 の上界 5](11-bm4-upper-assembly.md) | 性質 3、性質 4、補題 1 |
| README「証明の形」 | $`\sqsubset_h`$ |
