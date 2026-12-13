段階1（[Z₂](#z2) の[証明](#proof)）：定義は [第2章](../../1st/ja/02-z2.md) の定義1〜5 と同じである。ここでは形だけを書く。

<a id="z2"></a>定義（Z₂ の言語）：

- <a id="variable"></a>変数は2種類ある。数の変数 $`x, y, n, \ldots`$ と、集合の変数 $`X, Y, \ldots`$ である。
- <a id="term"></a>項は、数や集合を表すための記号の列である。項には数の項と集合の項の2種類があり、次のように定める。
  - 数の項は、次の4つの規則を有限回使って作れる記号の列である。
    - $`0`$ は数の項である。
    - 数の変数は数の項である。
    - $`t`$ が数の項なら、$`S t`$ も数の項である（$`S`$ は $`+1`$ のこと）。
    - $`t, u`$ が数の項なら、$`(t + u)`$ と $`(t \cdot u)`$ も数の項である。いちばん外側の括弧は省いてよい。
  - 集合の項は、集合の変数だけである。
  - 項である例：数の項 $`0`$、$`x`$、$`S 0`$、$`S S 0`$、$`x + S 0`$、$`(x \cdot x) + S 0`$。集合の項 $`X`$。
  - 項でない例：$`0 \in X`$ と $`x = 0`$ は[原子論理式](#atomic)で、項ではない。$`x +`$ は、$`+`$ の右に数の項がないので作れない。$`S X`$ と $`X + 0`$ は、$`S`$ と $`+`$ を集合の項に使っているので作れない。$`2`$ は言語の記号ではない（2 を表す数の項は $`S S 0`$）。
- <a id="atomic"></a>原子論理式は、数の項 $`t, u`$ と集合の変数 $`X, Y`$ について、$`t = u`$、$`X = Y`$、$`t \in X`$ である。
- <a id="formula"></a>論理式は、原子論理式から、$`\bot`$、$`\top`$、$`\lnot`$、$`\land`$、$`\lor`$、$`\to`$、$`\leftrightarrow`$ と、数の変数または集合の変数についての $`\forall`$、$`\exists`$ で作る。自由変数を持たない論理式を文という。
- 算術の論理式とは、集合の変数を含まない論理式である。

<a id="axiom"></a>定義（Z₂ の公理）：次の文である。

- 算術の7つの公理：$`\forall x \, \lnot (S x = 0)`$、$`\forall x \forall y \, (S x = S y \to x = y)`$、$`\forall x \, (x = 0 \lor \exists y \, (x = S y))`$、$`\forall x \, (x + 0 = x)`$、$`\forall x \forall y \, (x + S y = S(x + y))`$、$`\forall x \, (x \cdot 0 = 0)`$、$`\forall x \forall y \, (x \cdot S y = x \cdot y + x)`$。
- 外延性：$`\forall X \forall Y \, (\forall n \, (n \in X \leftrightarrow n \in Y) \to X = Y)`$。
- 帰納法：$`\forall X \, ((0 \in X \land \forall n \, (n \in X \to S n \in X)) \to \forall n \, (n \in X))`$。
- 内包：論理式 $`\psi(n, \vec p)`$ ごとに、$`\exists X \, \forall n \, (n \in X \leftrightarrow \psi(n, \vec p))`$ の全称閉包。$`\psi`$ は集合の量化子を含んでよく、$`X`$ は $`\psi`$ に現れない。

<a id="proof"></a>定義（Z₂ の証明）：

- 文脈とは、変数とその種類（数か集合か）の有限列である。判断とは、文脈 $`F`$ と、自由変数が $`F`$ の中にある論理式 $`\psi`$ の組で、$`F \vdash \psi`$ と書く。
- 証明とは、判断を頂点とする有限の木で、各頂点が次の6つの規則のどれかで作られているものである。
  - 木の各頂点で、子の判断が前提、親の判断が結論である。根は証明全体の結論である。葉は、子を持たない規則（論理公理、Z₂ の公理）で作られた頂点である。

| 規則 | 子の判断 | 親の判断 |
|---|---|---|
| 論理公理（logical axiom） | なし | $`F \vdash \psi`$（$`\psi`$ は [第2章の表](../../1st/ja/02-z2.md#23-証明体系) の27個の図式 A1〜A20、Q1〜Q5、E1、E2 のどれかの例） |
| Z₂ の公理（Z₂ axiom） | なし | $`F \vdash \sigma`$（$`\sigma`$ は Z₂ の公理） |
| 三段論法（modus ponens, MP） | $`F \vdash \psi`$ と $`F \vdash \psi \to \chi`$ | $`F \vdash \chi`$ |
| 汎化（generalization, Gen） | $`F, x \vdash \psi`$ | $`F \vdash \forall x \, \psi`$ |
| 強め（strengthening） | $`F, x \vdash \psi`$（$`x`$ は $`\psi`$ に現れない） | $`F \vdash \psi`$ |
| 代入（substitution） | $`F \vdash \psi`$ | $`F' \vdash \psi[\tau]`$（$`\tau`$ は $`F`$ の各変数に $`F'`$ 上の同じ種類の項を対応させる） |

- 「Z₂ は文 $`\sigma`$ を証明できる」とは、根が $`\vdash \sigma`$（文脈が空）である証明があることである。

<a id="ex5"></a>例5（小さな証明）：$`\chi := 0 \in X`$、$`\theta := \chi \to \chi`$ とする。次の木は $`\vdash \forall X \, (0 \in X \to 0 \in X)`$ の証明である。横線の上が子（前提）、下が親（結論）、横線の右がその規則である。上に何もない横線は、子を持たない規則（ここでは論理公理）である。

```math
\dfrac{
  \dfrac{
    \dfrac{}{X \vdash \chi \to \theta}\,\mathrm{A2}
    \qquad
    \dfrac{
      \dfrac{}{X \vdash \chi \to (\theta \to \chi)}\,\mathrm{A3}
      \qquad
      \dfrac{}{X \vdash (\chi \to (\theta \to \chi)) \to ((\chi \to \theta) \to \theta)}\,\mathrm{A1}
    }{X \vdash (\chi \to \theta) \to \theta}\,\mathrm{MP}
  }{X \vdash \theta}\,\mathrm{MP}
}{\vdash \forall X \, (0 \in X \to 0 \in X)}\,\mathrm{Gen}
```

これは第2章の定義4・5から手で確かめた。
