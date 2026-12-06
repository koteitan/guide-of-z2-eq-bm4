[←← Root](../README-ja.md) | [← Previous](03-bm4-wo.md) | [English](../en/04-main.md) | [Japanese](04-main.md) | [Next →](05-bm4-lower-calculus.md)

# 4. 主定理と証明の形

前提

| 章 | ここで使う言葉 |
|---|---|
| [1 BM4](01-bm4.md) | 高さ、写し、種 $`E_h`$、生成された配列 $`\mathcal G`$、例 4 |
| [2 Z₂](02-z2.md) | 提示、$`\prec_\varphi`$、$`\Vert \mathrm{Z}_2\Vert`$ |
| [3 BM4 の整列性](03-bm4-wo.md) | 狭義の整列順序、BM4 の順序 $`\lt`$、$`\Vert \mathrm{BM4}\Vert`$、定理 1、定理 2、補題 3 |

この章は、主定理を述べ、それを 2 つの不等式に分ける。それぞれの不等式がどの章で示されるかをまとめる。

## 4.1 主定理

**定理 1（主定理）.**

```math
\|\mathrm{Z}_2\| = \|\mathrm{BM4}\|
```

証明は、次の 2 つの不等式からなる。

- **BM4 の下界** $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$：Z₂ の証明から BM4 の配列への埋め込みを作る（第 5 章、第 6 章）。
- **BM4 の上界** $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$：高さ $`h`$ ごとに、[種](01-bm4.md#14-種生成された配列bm4-の関係) $`E_h`$ より下の BM4 を含む[提示](02-z2.md#25-最小原理と提示)を作る（第 7 章から第 11 章）。

「BM4 の下界」は不等式 $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$ を指す。この不等式は $`\|\mathrm{BM4}\|`$ を下から押さえる。「BM4 の上界」は不等式 $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$ を指す。この不等式は $`\|\mathrm{BM4}\|`$ を上から押さえる。

証明全体はメタ理論（集合論）の中で行う。第 3 章の BM4 の整列性も、メタ理論の順序数を使って示した。

## 4.2 BM4 についての準備

主定理の証明は、BM4 について次の事実を使う。$`\mathrm{ht}(A)`$ は配列 $`A`$ の[高さ](01-bm4.md#11-配列)（行の数）である。

**性質 1（整列性）.** $`(\mathcal G, \lt)`$ は狭義の整列順序である。すなわち、$`\lt`$ は整礎で推移的であり、$`A, B \in \mathcal G`$ について $`A = B`$、$`A \lt B`$、$`B \lt A`$ のどれかが成り立つ。

**証明.** [第 3 章の定理 2](03-bm4-wo.md#36-順序数のラベル) である。$`\square`$

**性質 2（高さは増えない）.** $`\mathrm{ht}(A[n]) \le \mathrm{ht}(A)`$ である。したがって $`A \lt B`$ なら $`\mathrm{ht}(A) \le \mathrm{ht}(B)`$ である。

**証明.** [写し](01-bm4.md#13-展開) $`B_q`$ の列は $`A`$ の列と同じ行数を持つ。$`\mathrm{trim}`$ は行を減らすだけである。$`\square`$

**性質 3.** $`\mathrm{ht}(E_h) = h`$ であり、$`h \lt h'`$ なら $`E_h \lt E_{h'}`$ である。

**証明.** [第 1 章の例 4](01-bm4.md#14-種生成された配列bm4-の関係) より $`E_{h+1}[1] = E_h`$ である。$`\square`$

**補題 1（背の高い種の下にある）.** $`A \in \mathcal G`$ かつ $`\mathrm{ht}(A) \lt h`$ なら、$`A \lt E_h`$ である。

**証明.** 性質 1 より、$`A = E_h`$、$`A \lt E_h`$、$`E_h \lt A`$ のどれかである。$`A = E_h`$ なら $`\mathrm{ht}(A) = h`$ となり、仮定に反する。$`E_h \lt A`$ なら、性質 2 と性質 3 より $`h = \mathrm{ht}(E_h) \le \mathrm{ht}(A) \lt h`$ となり、矛盾する。よって $`A \lt E_h`$ である。$`\square`$

**系 1.** $`\mathcal G = \bigcup_h \{A \in \mathcal G \mid A \lt E_h\}`$ である。したがって、$`\|\mathrm{BM4}\|`$ は、種より下の始切片の順序型の上限である。

```math
\|\mathrm{BM4}\| = \sup_h \mathrm{otp}\bigl(\{A \in \mathcal G \mid A \lt E_h\}, \lt\bigr)
```

**証明.** $`A \in \mathcal G`$ は、補題 1 より $`A \lt E_{\mathrm{ht}(A)+1}`$ を満たす。$`\square`$

**補題 2（最小元）.** $`\mathcal G`$ の空でない部分集合 $`P`$ は、最小元を持つ。すなわち、ある $`A \in P`$ があって、すべての $`B \in P`$ について $`A = B`$ または $`A \lt B`$ である。

**証明.** 性質 1 の整礎性から $`P`$ の極小元 $`A`$ がとれる。三分律から、極小元は最小元である。$`\square`$

## 4.3 BM4 の下界の形

**定理 2（BM4 の下界）.** $`\varphi`$ を提示とし、$`D`$ を $`\mathrm{Min}(\varphi)`$ の Z₂ での[導出](02-z2.md#23-証明体系)とする。ある自然数 $`V`$ と単射 $`f : \mathbb N \to \{A \in \mathcal G \mid A \lt E_{V+3}\}`$ があって、すべての $`x, y`$ について次が成り立つ。

```math
x \prec_\varphi y \iff f(x) \lt f(y)
```

$`V`$ は $`D`$ と $`\varphi`$ だけから決まる。

証明は第 5 章と第 6 章で述べる。

**系 2.** $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$ である。

**証明.** 定理 2 の $`f`$ は、$`(\mathbb N, \prec_\varphi)`$ から $`E_{V+3}`$ より下の始切片への順序埋め込みである。よって $`\mathrm{otp}(\mathbb N, \prec_\varphi) \le \|\mathrm{BM4}\|`$ である。$`\varphi`$ について上限をとる。$`\square`$

## 4.4 BM4 の上界の形

**定理 3（BM4 の上界）.** 各 $`h \in \mathbb N`$ について、ある提示 $`\varphi_h`$ と写像 $`g : \{A \in \mathcal G \mid A \lt E_h\} \to \mathbb N`$ があって、次が成り立つ。

```math
A \lt B \implies g(A) \prec_{\varphi_h} g(B)
```

証明は第 7 章から第 11 章で述べる。

**系 3.** $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$ である。

**証明.** 定理 3 の $`g`$ は、$`E_h`$ より下の始切片から $`(\mathbb N, \prec_{\varphi_h})`$ への狭義単調な写像である。整列順序の間の狭義単調な写像があるので、始切片の順序型は $`\mathrm{otp}(\mathbb N, \prec_{\varphi_h}) \le \|\mathrm{Z}_2\|`$ 以下である。系 1 より、$`h`$ について上限をとれば $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$ である。$`\square`$

系 2 と系 3 から主定理が従う。

## 4.5 証明の全体図

```mermaid
flowchart TB
  WO["3 BM4 の整列性"] --> LB["BM4 の下界"]
  WO --> UB["BM4 の上界"]
  C5["5 証明のコンパイル"] --> C6["6 機械と順位"]
  C6 --> LB
  C7["7 符号と順序"] --> C10["10 モデル内の健全性"]
  C8["8 モデル内の反映"] --> C10
  C9["9 証明書と検査器"] --> C10
  C10 --> C11["11 完全性と組み立て"]
  C11 --> UB
  LB --> MAIN["主定理"]
  UB --> MAIN
```

2 つの方向は、次のように対になっている。

| | BM4 の下界 | BM4 の上界 |
|---|---|---|
| 出発点 | 提示 $`\varphi`$ とその導出 $`D`$ | 高さ $`h`$ |
| 作るもの | 埋め込み $`\mathbb N \to \{A \lt E_{V+3}\}`$ | 提示 $`\varphi_h`$ と写像 $`\{A \lt E_h\} \to \mathbb N`$ |
| 中心の考え | 導出を実行し、実行の各段で BM4 の配列が減る | Z₂ の各モデルの中で、配列に順序数の上界を付け、展開で上界が減る |
| BM4 から使う事実 | 写しの間の先祖の関係（第 3 章の補題 3） | 展開定理（第 3 章の定理 1） |

## このリポジトリでの使われ方

| 使う章 | 使う言葉 |
|---|---|
| [6 BM4 の下界 2](06-bm4-lower-machine.md) | 定理 2、補題 2 |
| [7 BM4 の上界 1](07-bm4-upper-order.md) | 定理 3、性質 2 |
| [11 BM4 の上界 5](11-bm4-upper-assembly.md) | 定理 3、系 3 |
| README「主定理」「証明の形」 | 定理 1、定理 2、定理 3 |
