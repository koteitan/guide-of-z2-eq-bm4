[←← Root](../README-ja.md) | [← Previous](04-main.md) | [English](../en/05-bm4-lower-calculus.md) | [Japanese](05-bm4-lower-calculus.md) | [Next →](06-bm4-lower-machine.md)

# 5. BM4 の下界 1：導出をプログラムに変える

前提

| 章 | ここで使う言葉 |
|---|---|
| [2 Z₂](02-z2.md) | 言語、Z₂ の公理、論理公理、導出、標準モデル $`\mathbb N_2`$、$`\mathrm{Min}(\varphi)`$、提示 |
| [3 BM4 の整列性](03-bm4-wo.md) | BM4 の順序 |
| [4 主定理と証明の形](04-main.md) | 定理 2 |

第 5 章と第 6 章は、[第 4 章の定理 2](04-main.md#43-bm4-の下界の形)（BM4 の下界）を示す。[提示](02-z2.md#25-最小原理と提示) $`\varphi`$ と、その[最小原理](02-z2.md#25-最小原理と提示)の[導出](02-z2.md#23-証明体系) $`D : \mathrm{Z}_2 \vdash \mathrm{Min}(\varphi)`$ を固定する。方針は次のとおりである。

1. $`D`$ を、型の付いたプログラムに変える（この章）。
2. そのプログラムを、$`\mathrm{Min}(\varphi)`$ を反駁しようとする相手（挑戦者）とつなぐ（この章の 5.5 節）。
3. つないだプログラムを機械で実行する。機械の状態は BM4 の配列を持ち、1 歩ごとに配列が [BM4 の順序](03-bm4-wo.md#37-bm4-の順序と順序数)で真に減る（第 6 章）。
4. 減る配列から、$`(\mathbb N, \prec_\varphi)`$ から BM4 への順序埋め込みを作る（第 6 章）。

この 2 章の議論はすべて[標準モデル](02-z2.md#24-モデル) $`\mathbb N_2`$ の上で行う。$`\mathbb N_2`$ の集合の領域は、$`\mathbb N`$ の部分集合の全体 $`\mathcal P(\mathbb N)`$ である（[第 2 章の定義 7](02-z2.md#24-モデル)）。

## 5.1 外延性を除く

**定義 1（点ごとの等しさ）.** 集合の項 $`X, Y`$ について、$`X \doteq Y := \forall n \, (n \in X \leftrightarrow n \in Y)`$ とする。論理式 $`A`$ の **翻訳** $`A^{\doteq}`$ は、集合の等式 $`X = Y`$ をすべて $`X \doteq Y`$ に置き換えたものである。

**性質 1.** $`D : \mathrm{Z}_2 \vdash \sigma`$ なら、[外延性の公理](02-z2.md#22-公理)を使わない導出 $`D' : \mathrm{Z}_2 \vdash \sigma^{\doteq}`$ がある。

**証明の概略.** $`D`$ についての帰納法を使う。

- 外延性の公理の翻訳は $`\forall X \, \forall Y \, (X \doteq Y \to X \doteq Y)`$ で、論理だけで導ける。
- 集合の等式の代入公理（E1）の翻訳は、論理式の構成についての帰納法で、$`\doteq`$ に沿って運ぶことで導ける。
- ほかの公理の翻訳は、また Z₂ の公理である。規則は翻訳と交換する。$`\square`$

$`\varphi`$ は[算術的](02-z2.md#21-言語)なので、$`\mathrm{Min}(\varphi)`$ は集合の等式を含まない。よって $`\mathrm{Min}(\varphi)^{\doteq} = \mathrm{Min}(\varphi)`$ であり、$`D`$ を外延性を使わない導出に取り替えてよい。

## 5.2 型と行

この章では、論理式の導出を、値を作るプログラムに変える。論理の側とプログラムの側は、次のように対応する。右の列は、それぞれを定める場所である。

| 論理の側 | プログラムの側 | 定める場所 |
|---|---|---|
| 論理式 $`A`$ | 型 $`[\![A]\!]`$ | 定義 2、定義 4 |
| $`A`$ の証拠 | 型 $`[\![A]\!]`$ の値 | 定義 6 |
| その場で使える仮定の一覧 | プログラムの文脈 $`\Gamma`$（変数の型の列） | 定義 5 |
| $`A`$ の導出 | 型 $`[\![A]\!]`$ の値を作るプログラム（生産者） | 定義 8、定理 1 |

型は、論理式の証拠がどんな形の値かを表す。この節では型だけを定める。値は 5.3 節で定める。

数と集合をまとめて **要素** と呼ぶ。要素の **種類** は、数か集合のどちらかである。

**定義 2（型と行）.** **型** と、型から自然数への関数 $`\mathrm{row}`$ を、同時に定める。$`\mathrm{row}(t)`$ を型 $`t`$ の **行** と呼ぶ。型は次の 6 つの規則で作る。型を書き出すときは、論理式と区別するため、全体を $`\llcorner \cdots \lrcorner`$ で囲む。

1. $`\llcorner \bot \lrcorner`$ は型である。
2. 数 $`n`$ と集合 $`X`$ について、$`\llcorner n \in X \lrcorner`$ は型である。
3. 同じ種類の要素 $`a, b`$ について、$`\llcorner a = b \lrcorner`$ は型である。
4. 型 $`t`$ について、$`\llcorner \mathsf K \, t \lrcorner`$ は型である。
5. 型 $`t, u`$ について、$`\llcorner \mathsf P(t, u) \lrcorner`$ は型である。
6. 要素の種類を 1 つ選ぶ。その種類の各要素 $`p`$ に、型 $`t(p)`$ を 1 つずつ対応させる。$`\mathrm{row}(t(p))`$ は $`p`$ によらないとする。このとき、この対応を $`\llcorner \forall x \, t(x) \lrcorner`$ と書き、型とする。$`x`$ は、選んだ種類の要素を表す変数である。

型は、この規則で作れるものだけである。$`\mathrm{row}`$ は次の式を満たす。ここで $`\mathrm{ar}(r, s) := \max(r, s+1) + 1`$ とする。

```math
\begin{aligned}
\mathrm{row}(\llcorner \bot \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner n \in X \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner a = b \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner \mathsf K \, t \lrcorner) &= \mathrm{row}(t) + 1, \cr
\mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner) &= \mathrm{ar}(\mathrm{row}(t), \mathrm{row}(u)), \cr
\mathrm{row}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{row}(t(p)) + 2.
\end{aligned}
```

最後の式の $`p`$ は、選んだ種類の任意の要素である。規則 6 から、右辺は $`p`$ によらない。規則 6 で $`\llcorner \forall x \, t(x) \lrcorner`$ を作るとき、各 $`t(p)`$ の行はすでに決まっている。

規則 4〜6 は、型から新しい型を作る。$`\mathsf K`$ と $`\mathsf P`$ は、この規則のために導入する記号である。$`\llcorner \cdots \lrcorner`$ の中の $`\bot`$、$`\in`$、$`=`$、$`\forall`$ は、論理式の記号ではなく、型を作る記号である。$`t`$ や $`u`$ のように型を表す文字は、囲まずに書く。$`\llcorner \cdots \lrcorner`$ の中に型を表す文字を書いたときは、その文字が表す型をそこに入れる。規則 2 と 3 の $`n, X, a, b`$ は変数ではなく、要素そのものである。

$`\llcorner n \in X \lrcorner`$ と $`\llcorner a = b \lrcorner`$ の形の型を **原子** と呼ぶ。

たとえば、集合 $`X`$ を 1 つ固定し、各数 $`p`$ に型 $`\llcorner p \in X \lrcorner`$ を対応させる。規則 2、6、4 から、$`\llcorner p \in X \lrcorner`$、$`\llcorner \forall x \, (x \in X) \lrcorner`$、$`\llcorner \mathsf K\,(\forall x \, (x \in X)) \lrcorner`$ は型である。行は次のとおりである。

```math
\begin{aligned}
\mathrm{row}(\llcorner p \in X \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner \forall x \, (x \in X) \lrcorner) &= \mathrm{row}(\llcorner p \in X \lrcorner) + 2 = 2, \cr
\mathrm{row}(\llcorner \mathsf K\,(\forall x \, (x \in X)) \lrcorner) &= \mathrm{row}(\llcorner \forall x \, (x \in X) \lrcorner) + 1 = 3.
\end{aligned}
```

これは定義 2 の式から手で計算した。

**定義 3（パラメータと引数の型）.** 型 $`t`$ の **パラメータ** の集合 $`\mathrm{Par}(t)`$ と、$`p \in \mathrm{Par}(t)`$ についての **引数の型** の列 $`\mathrm{args}(t, p)`$ を、次の式で定める。$`\ast`$ は決まった 1 つの記号で、$`[\,]`$ は空の列である。$`\mathrm{Dom}(x)`$ は $`x`$ の種類の要素の全体で、数の種類なら $`\mathbb N`$、集合の種類なら $`\mathcal P(\mathbb N)`$ である。

```math
\begin{aligned}
\mathrm{Par}(\llcorner \bot \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \bot \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner \mathsf K\,u \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf K\,u \lrcorner, \ast) &= [u], \cr
\mathrm{Par}(\llcorner \mathsf P(t, u) \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf P(t, u) \lrcorner, \ast) &= [t, \llcorner \mathsf K\,u \lrcorner], \cr
\mathrm{Par}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{Dom}(x), & \mathrm{args}(\llcorner \forall x \, t(x) \lrcorner, p) &= [\llcorner \mathsf K\,t(p) \lrcorner], \cr
\mathrm{Par}(\llcorner a = b \lrcorner) &= \{\ast \mid a \ne b\}, & \mathrm{args}(\llcorner a = b \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner n \in X \lrcorner) &= \emptyset.
\end{aligned}
```

$`\{\ast \mid a \ne b\}`$ は、$`a \ne b`$ なら $`\{\ast\}`$、$`a = b`$ なら $`\emptyset`$ である。5.3 節の規則 (1) で、型 $`t`$ の値は、パラメータ $`p \in \mathrm{Par}(t)`$ と、型の列が $`\mathrm{args}(t, p)`$ である引数で呼び出される。

**性質 2.** 型 $`t`$、$`p \in \mathrm{Par}(t)`$、$`\mathrm{args}(t, p)`$ の成分 $`s`$ について、$`\mathrm{row}(s) \lt \mathrm{row}(t)`$ である。定義 3 の式ごとに書くと、次のとおりである。

```math
\begin{aligned}
\mathrm{row}(u) &\lt \mathrm{row}(\llcorner \mathsf K\,u \lrcorner), \cr
\mathrm{row}(t) &\lt \mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner), \cr
\mathrm{row}(\llcorner \mathsf K\,u \lrcorner) &\lt \mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner), \cr
\mathrm{row}(\llcorner \mathsf K\,t(p) \lrcorner) &\lt \mathrm{row}(\llcorner \forall x \, t(x) \lrcorner).
\end{aligned}
```

$`\llcorner \bot \lrcorner`$ と $`\llcorner a = b \lrcorner`$ の引数の型の列は空であり、$`\llcorner n \in X \lrcorner`$ にはパラメータが無いので、これらには式が無い。

**証明.** 定義 2 の $`\mathrm{row}`$ の式から、次が成り立つ。

```math
\begin{aligned}
\mathrm{row}(\llcorner \mathsf K\,u \lrcorner) &= \mathrm{row}(u) + 1, \cr
\mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner) &= \max(\mathrm{row}(t), \mathrm{row}(u) + 1) + 1 = \max(\mathrm{row}(t), \mathrm{row}(\llcorner \mathsf K\,u \lrcorner)) + 1, \cr
\mathrm{row}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{row}(t(p)) + 2 = \mathrm{row}(\llcorner \mathsf K\,t(p) \lrcorner) + 1.
\end{aligned}
```

1 行目から 1 つ目の不等式が、2 行目から 2 つ目と 3 つ目の不等式が、3 行目から 4 つ目の不等式が出る。$`\square`$

**定義 4（論理式の読み）.** 論理式 $`A`$ と、その自由変数への要素の割り当て $`\eta`$ について、型 $`[\![A]\!]`$ を次で定める。

- $`[\![\bot]\!] = \llcorner \bot \lrcorner`$、$`[\![\top]\!] = \llcorner \mathsf P(\bot, \bot) \lrcorner`$。原子の論理式は、その項を $`\eta`$ で要素にした原子の型に写す。
- $`[\![\lnot A]\!] = \llcorner \mathsf P([\![A]\!], \bot) \lrcorner`$、$`[\![A \to B]\!] = \llcorner \mathsf P([\![A]\!], [\![B]\!]) \lrcorner`$。
- $`[\![A \land B]\!] = \lnot (A \to \lnot B)`$ の読み、$`[\![A \lor B]\!] = \lnot A \to \lnot\lnot B`$ の読み、$`[\![A \leftrightarrow B]\!]`$ は 2 つの含意の $`\land`$ の読み。
- $`[\![\forall x \, A]\!] = \llcorner \forall x \, [\![A]\!] \lrcorner`$、$`[\![\exists x \, A]\!] = \lnot \forall x \, \lnot A`$ の読み。

$`\llcorner \forall x \, [\![A]\!] \lrcorner`$ は、$`x`$ と同じ種類の各要素 $`p`$ に型 $`[\![A]\!]`$ を対応させたものである。ここでの $`[\![A]\!]`$ は、$`\eta`$ の $`x`$ の値だけを $`p`$ に変えた割り当てで読む。原子の型の行はすべて $`0`$ なので、$`A`$ についての帰納法で、$`[\![A]\!]`$ の行は割り当てによらない。よって、定義 2 の規則 6 の条件が成り立つ。

$`\mathrm{rk}(A) := \mathrm{row}([\![A]\!])`$ を $`A`$ の **階数** と呼ぶ。原子の階数は 0、$`\mathrm{rk}(A \to B) = \mathrm{ar}(\mathrm{rk}\,A, \mathrm{rk}\,B)`$、$`\mathrm{rk}(\forall x \, A) = \mathrm{rk}(A) + 2`$ である。読みは代入と交換する。

**例 1.** 論理式 $`A := (0 \in X \to 0 \in X)`$ を考える。$`X`$ には集合を 1 つ割り当てる。定義 4 から $`[\![A]\!] = \llcorner \mathsf P(0 \in X, 0 \in X) \lrcorner`$ である。定義 3 から $`\mathrm{Par}([\![A]\!]) = \{\ast\}`$、$`\mathrm{args}([\![A]\!], \ast) = [\llcorner 0 \in X \lrcorner, \llcorner \mathsf K\,(0 \in X) \lrcorner]`$ である。行は $`\mathrm{ar}(0, 0) = 2`$ である。

**例 2.** $`r := \mathrm{rk}(\varphi)`$ とする。$`\mathrm{Min}(\varphi)`$ の部分の階数は次のとおりである。

| 論理式 | 階数 |
|---|---|
| $`n \in X`$ | $`0`$ |
| $`\lnot\, y \in X`$ | $`2`$ |
| $`\exists n \, (n \in X)`$ | $`5`$ |
| $`\varphi(y, x) \to \lnot\, y \in X`$ | $`\max(r, 3) + 1`$ |
| $`\forall y \, (\varphi(y, x) \to \lnot\, y \in X)`$ | $`\max(r, 3) + 3`$ |
| $`x \in X \land \forall y \, (\cdots)`$ | $`\max(r, 3) + 7`$ |
| $`\exists x \, (\cdots)`$ | $`\max(r, 3) + 11`$ |
| $`\exists n \, (n \in X) \to \exists x \, (\cdots)`$ | $`\max(r, 3) + 13`$ |
| $`\mathrm{Min}(\varphi)`$ | $`\max(r, 3) + 15`$ |

これは定義 4 から手で計算した。たとえば $`\lnot A`$ の階数は $`\max(\mathrm{rk}\,A, 1) + 1`$、$`\exists x \, A`$ の階数は $`\max(\mathrm{rk}\,A, 1) + 4`$ である。

## 5.3 プログラムと値

この節では、プログラムを規則で定め（定義 5）、値をプログラムを含む組として定め（定義 6）、実行の 1 歩を定める（定義 7）。まず記法を決める。

- 有限列を $`[s_0, \ldots, s_{j-1}]`$ と書く。空の列は $`[\,]`$ である。列 $`\Gamma`$ の後ろに列 $`\Delta`$ をつないだ列を $`\Gamma \frown \Delta`$ と書く。
- 列 $`\Gamma = [s_0, \ldots, s_{j-1}]`$ の **変数** は、添字 $`i \lt j`$ である。$`\Gamma(i) := s_i`$ とする。変数の列 $`\vec x = [x_0, \ldots, x_{m-1}]`$ について、$`\Gamma(\vec x) := [\Gamma(x_0), \ldots, \Gamma(x_{m-1})]`$ とする。
- 各数 $`n`$ に行 $`r`$ の型 $`\Theta(n)`$ を対応させる写像 $`\Theta`$ と、集合 $`Y`$ について、$`\llcorner \mathsf M(Y, \Theta) \lrcorner`$ を **印の型** と呼ぶ。$`\mathrm{row}(\llcorner \mathsf M(Y, \Theta) \lrcorner) := r + 2`$、$`\mathrm{Par}(\llcorner \mathsf M(Y, \Theta) \lrcorner) := \emptyset`$ とする。
- 型と印の型からなる有限列を **文脈** と呼ぶ。

**定義 5（プログラム）.** 自然数 $`V`$（**行の上限**）、文脈 $`\Gamma`$、自然数 $`d`$（**段数**）と **プログラム** $`Q`$ の関係 $`\Gamma \vdash_V Q : d`$ を、次の規則 (1)〜(8) で帰納的に定める。$`\Gamma \vdash_V Q : d`$ を「$`Q`$ は、行の上限 $`V`$、文脈 $`\Gamma`$、段数 $`d`$ のプログラムである」と読む。プログラムは、これらの規則で作れるものだけである。$`V`$ が決まっているときは、$`\vdash_V`$ を $`\vdash`$ と書く。

各規則では、横線の上の前提がすべて成り立つとき、横線の下が成り立つ。前提の後ろの $`(p \in S)`$ は、$`S`$ のすべての $`p`$ についてその前提が成り立つことを表す。プログラムの最初の語（$`\mathtt{call}`$ など）を **命令** と呼ぶ。

(1) $`\mathtt{call}`$：

```math
\frac{\Gamma(f) = t \qquad \mathrm{row}(t) \le V \qquad p \in \mathrm{Par}(t) \qquad \Gamma(\vec x) = \mathrm{args}(t, p)}{\Gamma \vdash \mathtt{call}\ f\ p\ \vec x : d}
```

(2) $`\mathtt{alloc}`$：$`t`$ は $`\llcorner n \in X \lrcorner`$ の形でない型、$`B = (B_p)_{p \in \mathrm{Par}(t)}`$ とする。

```math
\frac{\mathrm{row}(t) \le V \qquad \Gamma(\vec y) = \Delta \qquad e \le d \qquad \mathrm{args}(t, p) \frown \Delta \vdash B_p : e \ \ (p \in \mathrm{Par}(t)) \qquad \Gamma \frown [t] \vdash Q' : d}{\Gamma \vdash \mathtt{alloc}\ t\ \vec y\ e\ B\ Q' : d + 1}
```

(3) $`\mathtt{allocBatch}`$：各 $`t_i`$ は $`\llcorner n \in X \lrcorner`$ の形でない型、$`B_i = (B_{i,p})_{p \in \mathrm{Par}(t_i)}`$ とする。$`\Gamma_0 := \Gamma`$、$`\Gamma_{i+1} := \Gamma_i \frown [t_i]`$ とする。

```math
\frac{\begin{gathered} g \le d \qquad \Gamma_n \vdash Q' : g \qquad \mathrm{row}(t_i) \le V \ \ (i \lt n) \qquad \Gamma_i(\vec y_i) = \Delta_i \ \ (i \lt n) \cr e_i \le g \ \ (i \lt n) \qquad \mathrm{args}(t_i, p) \frown \Delta_i \vdash B_{i,p} : e_i \ \ (i \lt n,\ p \in \mathrm{Par}(t_i)) \end{gathered}}{\Gamma \vdash \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, B_i)_{i \lt n}\ g\ Q' : d + 1}
```

(4) $`\mathtt{fresh}`$：$`\Theta`$ は、各数に行 $`r`$ の型を対応させる写像とする。

```math
\frac{r + 2 \le V \qquad \Gamma \frown [\llcorner \mathsf M(Y, \Theta) \lrcorner] \vdash Q'_Y : d \ \ (Y \subseteq \mathbb N)}{\Gamma \vdash \mathtt{fresh}\ r\ \Theta\ (Q'_Y)_Y : d + 1}
```

(5) $`\mathtt{pack}`$ と (6) $`\mathtt{unpack}`$：$`r`$ は $`\Theta`$ の型の行である。

```math
\frac{r + 2 \le V \qquad \Gamma(m) = \llcorner \mathsf M(Y, \Theta) \lrcorner \qquad \Gamma(v) = \Theta(n) \qquad \Gamma \frown [\llcorner n \in Y \lrcorner] \vdash Q' : d}{\Gamma \vdash \mathtt{pack}\ n\ m\ v\ Q' : d + 1}
```

```math
\frac{r + 2 \le V \qquad \Gamma(m) = \llcorner \mathsf M(Y, \Theta) \lrcorner \qquad \Gamma(\mathit{tok}) = \llcorner n \in Y \lrcorner \qquad \Gamma(k) = \llcorner \mathsf K\,\Theta(n) \lrcorner}{\Gamma \vdash \mathtt{unpack}\ n\ m\ \mathit{tok}\ k : d}
```

(7) $`\mathtt{first}`$ と (8) $`\mathtt{next}`$：$`R`$ は $`\mathbb N`$ 上の関係である。

```math
\frac{\Gamma \frown [\llcorner y \in Y \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N)}{\Gamma \vdash \mathtt{first}\ Y\ (Q'_y)_y : d + 1}
```

```math
\frac{\Gamma(\mathit{tok}) = \llcorner x \in Y \lrcorner \qquad \Gamma \frown [\llcorner y \in Y \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N,\ R(y, x))}{\Gamma \vdash \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y : d + 1}
```

**定義 6（値）.** 型か印の型 $`s`$ の **値** を、次の条件を満たす組として帰納的に定める。

```math
(\Delta, \vec w, g, B), \qquad B = (B_p)_{p \in \mathrm{Par}(s)}
```

- $`\Delta`$ は文脈で、$`\vec w = [w_0, \ldots, w_{j-1}]`$ は、各 $`w_i`$ が $`\Delta(i)`$ の値である列である。$`\vec w`$ を **取り込んだ値** と呼ぶ。
- $`g`$ は自然数である。$`g`$ を **保存した段数** と呼ぶ。
- 各 $`p \in \mathrm{Par}(s)`$ について、$`\mathrm{args}(s, p) \frown \Delta \vdash B_p : g`$ である。$`B_p`$ を **本体** と呼ぶ。

型 $`\llcorner n \in X \lrcorner`$ の値を **札**、印の型の値を **印**、型 $`\llcorner \mathsf K\,t \lrcorner`$ の値を $`t`$ の **継続** と呼ぶ。札と印では $`\mathrm{Par}(s) = \emptyset`$ なので、$`B`$ は空の族 $`\emptyset`$ である。$`\mathbf 0 := ([\,], [\,], 0, \emptyset)`$ は、どの型 $`\llcorner n \in X \lrcorner`$ とどの印の型の値でもある。

**定義 7（局面と 1 歩）.** **局面** は組 $`\langle Q, \varepsilon \rangle`$ である。ここで、ある文脈 $`\Gamma`$ と $`d`$ について $`\Gamma \vdash Q : d`$ であり、$`\varepsilon = [\varepsilon_0, \ldots, \varepsilon_{j-1}]`$ は、各 $`\varepsilon_i`$ が $`\Gamma(i)`$ の値である列である。$`\Gamma`$ を局面の文脈と呼ぶ。変数の列 $`\vec x`$ について、$`\varepsilon(\vec x) := [\varepsilon_{x_0}, \ldots, \varepsilon_{x_{m-1}}]`$ とする。局面の間の関係 $`\to`$（**1 歩**）を、命令ごとに次で定める。

```math
\begin{aligned}
\langle \mathtt{call}\ f\ p\ \vec x, \varepsilon \rangle &\to \langle B_p, \varepsilon(\vec x) \frown \vec w \rangle && (\varepsilon_f = (\Delta, \vec w, g, B)), \cr
\langle \mathtt{alloc}\ t\ \vec y\ e\ B\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon \frown [(\Gamma(\vec y), \varepsilon(\vec y), e, B)] \rangle, \cr
\langle \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, B_i)_{i \lt n}\ g\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon^{(n)} \rangle && (\varepsilon^{(0)} := \varepsilon,\ \varepsilon^{(i+1)} := \varepsilon^{(i)} \frown [(\Gamma_i(\vec y_i), \varepsilon^{(i)}(\vec y_i), e_i, B_i)]), \cr
\langle \mathtt{fresh}\ r\ \Theta\ (Q'_Y)_Y, \varepsilon \rangle &\to \langle Q'_Y, \varepsilon \frown [\mathbf 0] \rangle && (Y \subseteq \mathbb N), \cr
\langle \mathtt{pack}\ n\ m\ v\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon \frown [([\Gamma(m), \Gamma(v)], [\varepsilon_m, \varepsilon_v], 0, \emptyset)] \rangle, \cr
\langle \mathtt{unpack}\ n\ m\ \mathit{tok}\ k, \varepsilon \rangle &\to \langle B_\ast, [w'_1] \frown \vec w \rangle && (\varepsilon_{\mathit{tok}} = ([\Gamma(m), \Theta(n)], [w'_0, w'_1], g', \emptyset),\ \varepsilon_k = (\Delta, \vec w, g, B)), \cr
\langle \mathtt{first}\ Y\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N), \cr
\langle \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N,\ R(y, x)).
\end{aligned}
```

右の括弧は、1 歩があるための条件である。$`\Gamma`$ は局面の文脈で、$`\Gamma_i`$ は規則 (3) のものである。$`\mathtt{fresh}`$ では各集合 $`Y`$ について、$`\mathtt{first}`$ と $`\mathtt{next}`$ では条件を満たす各 $`y`$ について、1 歩がある。$`\mathtt{first}`$ と $`\mathtt{next}`$ の $`y`$ を選ぶものを **神託** と呼び、$`y`$ を神託の **答え** と呼ぶ。第 6 章の機械は、$`\mathtt{fresh}`$ の $`Y`$ として、まだ使っていない名前を選ぶ。

**性質 3.**

1. $`\langle Q, \varepsilon \rangle`$ が局面で $`\langle Q, \varepsilon \rangle \to \langle Q', \varepsilon' \rangle`$ なら、$`\langle Q', \varepsilon' \rangle`$ も局面である。
2. 規則 (1) と (6) には、続きのプログラムの前提が無い。よって、$`\mathtt{call}`$ と $`\mathtt{unpack}`$ の 1 歩の後の局面のプログラムは、呼ばれた値の本体である。呼び出した側のプログラムの続きは、どこにも残らない。
3. 局面 $`\langle Q, \varepsilon \rangle`$ から 1 歩が無いのは、次のどちらかのときだけである。
   - $`Q = \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y`$ で、$`R(y, x)`$ を満たす $`y`$ が無い。
   - $`Q = \mathtt{unpack}\ n\ m\ \mathit{tok}\ k`$ で、$`\varepsilon_{\mathit{tok}}`$ が $`\mathtt{pack}`$ で作った形 $`([\Gamma(m), \Theta(n)], [w'_0, w'_1], g', \emptyset)`$ でない。
4. $`\Gamma \vdash Q : d`$ なら、$`\langle Q, \varepsilon \rangle`$ からの 1 歩の列で、最初の $`\mathtt{call}`$ か $`\mathtt{unpack}`$ の 1 歩より前にあるほかの命令の 1 歩は、高々 $`d`$ 個である。

**証明.** 1 は命令ごとに確かめる。たとえば $`\mathtt{call}`$ では、$`\varepsilon_f = (\Delta, \vec w, g, B)`$ は $`t = \Gamma(f)`$ の値なので、$`\mathrm{args}(t, p) \frown \Delta \vdash B_p : g`$ である。$`\varepsilon(\vec x) \frown \vec w`$ の成分は、$`\Gamma(\vec x) \frown \Delta = \mathrm{args}(t, p) \frown \Delta`$ の対応する成分の値である。ほかの命令も同じである。2 は定義 5 と定義 7 から分かる。3 では、定義 7 の右の括弧を見る。$`\mathtt{call}`$ の条件は、$`\varepsilon_f`$ が $`\Gamma(f)`$ の値なのでいつも成り立つ。$`\mathtt{unpack}`$ の $`\varepsilon_k`$ も同じである。$`\mathtt{fresh}`$ と $`\mathtt{first}`$ の条件を満たす $`Y`$、$`y`$ はいつもある。4 では、規則 (2)〜(5)、(7)、(8) の下の段数は $`d + 1`$ で、続きの段数は $`d`$ 以下である。段数は自然数なので、ほかの命令の 1 歩は高々 $`d`$ 回続く。$`\square`$

性質 3 の 2 から、値は、答えを呼び出した側に返さない。答えは、引数として受け取った継続を呼び出して渡す。たとえば、型 $`\llcorner \mathsf P(t, u) \lrcorner`$ の値の本体 $`B_\ast`$ は、文脈 $`[t, \llcorner \mathsf K\,u \lrcorner] \frown \Delta`$ のプログラムである。$`B_\ast`$ は、$`u`$ の値を変数 $`x`$ に作ると、$`\mathtt{call}\ 1\ \ast\ [x]`$ で変数 $`1`$ の継続に渡す。この書き方を **継続渡しの形**（CPS）と呼ぶ。

**例 3.** 例 1 の型 $`t := \llcorner \mathsf P(0 \in X, 0 \in X) \lrcorner`$ の値を 1 つ作る。$`V \ge 1`$ とする。例 1 から、$`\mathrm{Par}(t) = \{\ast\}`$、$`\mathrm{args}(t, \ast) = [\llcorner 0 \in X \lrcorner, \llcorner \mathsf K\,(0 \in X) \lrcorner]`$ である。

```math
\mathit{id} := ([\,], [\,], 0, B), \qquad B_\ast := \mathtt{call}\ 1\ \ast\ [0]
```

$`\Gamma := \mathrm{args}(t, \ast) \frown [\,]`$、$`u := \llcorner \mathsf K\,(0 \in X) \lrcorner`$ とすると、次が成り立つ。

```math
\Gamma(1) = u, \qquad \mathrm{row}(u) = 1 \le V, \qquad \ast \in \mathrm{Par}(u), \qquad \Gamma([0]) = [\llcorner 0 \in X \lrcorner] = \mathrm{args}(u, \ast)
```

よって規則 (1) から $`\Gamma \vdash B_\ast : 0`$ であり、$`\mathit{id}`$ は $`t`$ の値である。札 $`z`$ と継続 $`\kappa = (\Delta, \vec w, g, C)`$ で呼び出すと、定義 7 から次のように進む。

```math
\langle B_\ast, [z, \kappa] \rangle \to \langle C_\ast, [z] \frown \vec w \rangle
```

つまり $`\mathit{id}`$ は、札 $`z`$ をそのまま $`\kappa`$ に渡す。$`\mathit{id}`$ が $`0 \in X \to 0 \in X`$ の証拠である。これは定義 5〜7 から手で確かめた。

## 5.4 導出のコンパイル

**定義 8（生産者）.** 論理式 $`A`$ の **生産者** は、自然数 $`N`$ と、次のプログラムの族の組である。$`V, d \ge N`$、自由変数への割り当て $`\eta`$、文脈 $`\Gamma`$、$`\Gamma(k) = \llcorner \mathsf K\,[\![A]\!] \lrcorner`$ を満たす変数 $`k`$ ごとに、$`\Gamma \vdash_V Q : d`$ を満たすプログラム $`Q`$ がある。$`Q`$ は、$`[\![A]\!]`$ の値を $`k`$ に渡す。ただし、途中で別の値を呼び出してもよい。$`N`$ を生産者の **上界** と呼ぶ。

**定理 1（コンパイル）.** 外延性を使わない導出 $`D : \mathrm{Z}_2 \vdash \sigma`$ から、$`\sigma`$ の生産者 $`\mathrm{comp}(D)`$ が作れる。上界は $`D`$ の木についての再帰で決まる。

**証明の概略.** 導出の規則ごとに、生産者を作る。

- **三段論法**：$`A`$ の生産者 $`x`$ と $`A \to B`$ の生産者 $`f`$ から、$`B`$ の生産者を作る。$`\Gamma(k) = \llcorner \mathsf K\,[\![B]\!] \lrcorner`$ とする。$`[\![A \to B]\!]`$ の値 $`g`$ を受け取る継続 $`\kappa`$ を $`\mathtt{alloc}`$ で作る。$`\kappa`$ の本体は、$`[\![A]\!]`$ の値 $`u`$ を受け取って $`\mathtt{call}\ g\ \ast\ [u, k]`$ を行う継続 $`\kappa'`$ を作り、$`x`$ のプログラムを $`\kappa'`$ で実行する。最後に $`f`$ のプログラムを $`\kappa`$ で実行する。上界は $`x`$ と $`f`$ の上界と $`\mathrm{rk}(A) + \mathrm{rk}(A \to B) + 4`$ の和である。
- **汎化**：$`\llcorner \forall x \, [\![A]\!] \lrcorner`$ の値を作る。その本体は、要素 $`x`$ を受け取ると、前提のプログラムを $`x`$ の割り当てで実行する。
- **代入、強め**：上界は変わらない。強めでは、消す変数に領域の要素を 1 つ割り当てる。
- **論理公理**：命題の公理は、固定したプログラムの型紙で与える。たとえば $`(\lnot A \to A) \to A`$ は、今の継続を取り込んだ値 $`e : [\![\lnot A]\!]`$ を作る。$`e`$ は、$`A`$ の値 $`u`$ を受け取ると、自分の継続を捨て、取り込んだ継続に $`u`$ を渡す。量化子の公理と等号の公理も型紙で与える。等号の代入公理は、メタ理論で $`x = y`$ かどうかで場合を分ける。
- **算術の公理**：集合を含まない型 $`t`$ について、$`t`$ が真なら $`t`$ の値を作るプログラム、偽なら $`t`$ の値を受け取って捨てるプログラムを、$`t`$ の構成についての再帰で作る。上界は $`3\,\mathrm{row}(t) + 2`$ である。算術の公理は $`\mathbb N`$ で真なので、1 つ目のプログラムを使う。
- **帰納法**：$`\forall X \, ((0 \in X \land \forall i \, (i \in X \to i+1 \in X)) \to \forall n \, n \in X)`$ の値を作る。要素 $`n`$ での本体は、1 回の $`\mathtt{allocBatch}`$ で $`n`$ 個の継続 $`\kappa_0, \ldots, \kappa_{n-1}`$ を作る。$`\kappa_i`$ は $`\llcorner i \in X \lrcorner`$ の札を受け取り、帰納法の段を使って $`\llcorner i+1 \in X \lrcorner`$ の札を $`\kappa_{i+1}`$ に渡す。$`\kappa_n`$ は与えられた継続である。段数は $`n`$ によらず 2 である。
- **内包**：$`\exists X \, \forall n \, (n \in X \leftrightarrow \psi(n))`$ の値を作る。$`\Theta(n) := [\![\psi(n)]\!]`$、$`r := \mathrm{rk}(\psi)`$ とし、$`\mathtt{fresh}\ r\ \Theta`$ で名前 $`Y`$ と印 $`m`$ を作る。$`n \in Y \to \psi(n)`$ は $`\mathtt{unpack}`$ で、$`\psi(n) \to n \in Y`$ は $`\mathtt{pack}`$ で与える。パラメータは汎化で閉じる。$`\square`$

**[解説]** 読み $`[\![\cdot]\!]`$ は二重否定による翻訳である。古典論理の公理は、継続を取り込むことで実現される。名前 $`Y`$ の要素であることの証拠は札だけであり、札は呼び出せない。外延性を除くのは、外延性の値が、札からなる証拠から $`\llcorner \bot \lrcorner`$ の値を作らなければならないからである。

## 5.5 挑戦者

$`R`$ を $`\mathbb N`$ 上の関係で、$`R(y, x) \Rightarrow \mathbb N_2 \models \varphi(y, x)`$ を満たすものとする。第 6 章では $`R := \prec_\varphi`$ とする。

**定義 9（挑戦者）.** 名前 $`P`$ を 1 つ予約する。**挑戦者** は、$`[\![\mathrm{Min}(\varphi)]\!]`$ の値 $`\mu`$ を受け取る継続で、次を行う。

1. $`\mu`$ を $`X = P`$ で特殊化する。
2. $`\mathtt{first}\ P`$ で神託から $`x_0`$ と$`\llcorner x_0 \in P \lrcorner`$ の札を受け取る。これで $`\exists n \, (n \in P)`$ の値を作り、$`\mu`$ に渡す。
3. 証明は、ある $`x`$ について、$`\llcorner x \in P \lrcorner`$ の札と「$`x`$ は極小」の値 $`\nu`$ の組を返してくる。挑戦者は $`\mathtt{next}\ R\ x`$ で神託から $`y`$（$`R(y, x)`$）と$`\llcorner y \in P \lrcorner`$ の札を受け取る。
4. $`R(y, x)`$ から $`\varphi(y, x)`$ は真である。算術の公理と同じ方法で $`[\![\varphi(y, x)]\!]`$ の値を作る。$`\nu`$ を $`y`$ で特殊化し、その値に適用して $`\lnot\, y \in P`$ の値を得る。それを $`\llcorner y \in P \lrcorner`$ の札に適用して、$`\llcorner \bot \lrcorner`$ の値に入る。

**定義 10（行の上限）.**

```math
V := N(\mathrm{comp}(D)) + 3\,\mathrm{rk}(\varphi) + 2 + \mathrm{rk}(\varphi) + 64
```

$`\mathrm{comp}(D)`$ の生産者のプログラムを、挑戦者を継続として、段数 $`V`$ で実行する。これを、$`[\,] \vdash_V c_D : V + 1`$ を満たす 1 つのプログラム $`c_D`$ にまとめる。

$`V`$ は $`D`$ と $`\varphi`$ だけから決まる。神託の答えにはよらない。

$`c_D`$ からの 1 歩の列では、性質 3 の 3 の 2 つ目の場合は起きない。$`c_D`$ が $`\mathtt{first}`$ と $`\mathtt{next}`$ を使うのは、名前 $`P`$ についてだけである。第 6 章の機械は、$`\mathtt{fresh}`$ の $`Y`$ として $`P`$ 以外の新しい名前を選ぶ。よって、印の型 $`\llcorner \mathsf M(Y, \Theta) \lrcorner`$ の変数がある名前 $`Y`$ の札は、すべて $`\mathtt{pack}`$ で作られる。

挑戦者の $`\mathtt{next}`$ に答え続けることは、$`P`$ が $`R`$ の無限の降下列であると主張し続けることである。$`\mathrm{Min}(\varphi)`$ の証明は、いつか極小な元を主張する。そのたびに挑戦者は、より小さい元を求める。第 6 章で、この実行が BM4 の配列の降下を伴うことを示す。

## このリポジトリでの使われ方

| 使う章 | 使う言葉 |
|---|---|
| [6 BM4 の下界 2](06-bm4-lower-machine.md) | 型、行、性質 2、プログラム、値、命令、段数、札、印、神託、挑戦者、$`V`$、$`c_D`$ |
| README「証明の形」 | 継続渡しの形、定理 1、定義 9 |
