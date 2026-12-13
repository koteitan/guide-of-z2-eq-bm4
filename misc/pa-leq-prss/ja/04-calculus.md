[←← Root](../README-ja.md) | [← Previous](03-main.md) | [English](../en/04-calculus.md) | [Japanese](04-calculus.md) | [Next →](05-machine.md)

# 4. 導出をプログラムに変える

前提

| 章 | ここで使う言葉 |
|---|---|
| [2 PA](02-pa.md) | 言語、PA の公理、導出、標準モデル $`\mathbb N_Y`$、$`\mathrm{Min}(\varphi)`$、提示 |
| [3 主定理と証明の形](03-main.md) | 定理 2 |
| [本編 5 BM4 の下界 1](../../../1st/ja/05-bm4-lower-calculus.md) | 型、行、プログラム、値、局面、1 歩、生産者、挑戦者 |

この章と第 5 章は、[第 3 章の定理 2](03-main.md#33-prss-の下界の形) を示す。[提示](02-pa.md#24-最小原理と提示) $`\varphi`$ と、その最小原理の導出 $`D : \mathrm{PA} \vdash \mathrm{Min}(\varphi)`$ を固定する。$`R := \prec_\varphi`$ とする。

この章は、[本編の第 5 章](../../../1st/ja/05-bm4-lower-calculus.md)から集合についての部分を除いたものである。違いは次のとおりである。

- PA には外延性が無いので、本編の 5.1 節（外延性を除く）は要らない。
- 原子の型 $`\llcorner n \in P \lrcorner`$ の $`P`$ は、述語記号 $`P`$ だけである。量化子の型は数だけを動く。
- 印の型と、命令 $`\mathtt{fresh}`$、$`\mathtt{pack}`$、$`\mathtt{unpack}`$ は無い。
- 帰納法は論理式ごとの図式である。帰納法のプログラムが受け渡す値は、札ではなく、帰納法の論理式の読みの値である。
- 本編で型の **行** $`\mathrm{row}(t)`$ と呼ぶ数を、ここでは型の **階数** $`\mathrm{rk}(t)`$ と呼ぶ。本編ではこの数が BM4 の配列の行の番号になる。PrSS の数列は 1 行なので、ここでは行と呼ばない。
- 本編で本体の族を $`B`$ と書くところを、$`C`$ と書く。$`B`$ は第 1 章で悪い部分に使っている。

## 4.1 型と階数

**定義 1（型と階数）.** **型** と、型から自然数への関数 $`\mathrm{rk}`$ を、同時に定める。$`\mathrm{rk}(t)`$ を型 $`t`$ の **階数** と呼ぶ。型は次の 6 つの規則で作る。型を書き出すときは、論理式と区別するため、全体を $`\llcorner \cdots \lrcorner`$ で囲む。

1. $`\llcorner \bot \lrcorner`$ は型である。
2. 数 $`n`$ について、$`\llcorner n \in P \lrcorner`$ は型である。
3. 数 $`m, n`$ について、$`\llcorner m = n \lrcorner`$ は型である。
4. 型 $`t`$ について、$`\llcorner \mathsf K \, t \lrcorner`$ は型である。
5. 型 $`t, u`$ について、$`\llcorner \mathsf P(t, u) \lrcorner`$ は型である。
6. 各数 $`p`$ に型 $`t(p)`$ を 1 つずつ対応させる。$`\mathrm{rk}(t(p))`$ は $`p`$ によらないとする。このとき、この対応を $`\llcorner \forall x \, t(x) \lrcorner`$ と書き、型とする。

型は、この規則で作れるものだけである。$`\mathrm{rk}`$ は次の式を満たす。ここで $`\mathrm{ar}(r, s) := \max(r, s+1) + 1`$ とする。

```math
\begin{aligned}
\mathrm{rk}(\llcorner \bot \lrcorner) &= 0, \cr
\mathrm{rk}(\llcorner n \in P \lrcorner) &= 0, \cr
\mathrm{rk}(\llcorner m = n \lrcorner) &= 0, \cr
\mathrm{rk}(\llcorner \mathsf K \, t \lrcorner) &= \mathrm{rk}(t) + 1, \cr
\mathrm{rk}(\llcorner \mathsf P(t, u) \lrcorner) &= \mathrm{ar}(\mathrm{rk}(t), \mathrm{rk}(u)), \cr
\mathrm{rk}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{rk}(t(p)) + 2.
\end{aligned}
```

最後の式の $`p`$ は任意の数である。$`\llcorner n \in P \lrcorner`$ と $`\llcorner m = n \lrcorner`$ の形の型を **原子** と呼ぶ。$`\mathsf K`$ と $`\mathsf P`$ は規則 4、5 のための記号である。$`\mathsf P`$ は述語記号 $`P`$ とは別の記号である。$`\llcorner \cdots \lrcorner`$ の中に型を表す文字を書いたときは、その文字が表す型をそこに入れる。規則 2、3 の $`m, n`$ は変数ではなく、数そのものである。

**定義 2（パラメータと引数の型）.** 型 $`t`$ の **パラメータ** の集合 $`\mathrm{Par}(t)`$ と、$`p \in \mathrm{Par}(t)`$ についての **引数の型** の列 $`\mathrm{args}(t, p)`$ を、次の式で定める。$`\ast`$ は決まった 1 つの記号で、$`[\,]`$ は空の列である。

```math
\begin{aligned}
\mathrm{Par}(\llcorner \bot \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \bot \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner \mathsf K\,u \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf K\,u \lrcorner, \ast) &= [u], \cr
\mathrm{Par}(\llcorner \mathsf P(t, u) \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf P(t, u) \lrcorner, \ast) &= [t, \llcorner \mathsf K\,u \lrcorner], \cr
\mathrm{Par}(\llcorner \forall x \, t(x) \lrcorner) &= \mathbb N, & \mathrm{args}(\llcorner \forall x \, t(x) \lrcorner, p) &= [\llcorner \mathsf K\,t(p) \lrcorner], \cr
\mathrm{Par}(\llcorner m = n \lrcorner) &= \{\ast \mid m \ne n\}, & \mathrm{args}(\llcorner m = n \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner n \in P \lrcorner) &= \emptyset.
\end{aligned}
```

$`\{\ast \mid m \ne n\}`$ は、$`m \ne n`$ なら $`\{\ast\}`$、$`m = n`$ なら $`\emptyset`$ である。

**性質 1.** 型 $`t`$、$`p \in \mathrm{Par}(t)`$、$`\mathrm{args}(t, p)`$ の成分 $`s`$ について、$`\mathrm{rk}(s) \lt \mathrm{rk}(t)`$ である。

**証明.** [本編の第 5 章の性質 2](../../../1st/ja/05-bm4-lower-calculus.md#52-型と行) と同じく、定義 1 の式から $`\mathrm{rk}(\llcorner \mathsf K\,u \lrcorner) = \mathrm{rk}(u) + 1`$、$`\mathrm{rk}(\llcorner \mathsf P(t, u) \lrcorner) = \max(\mathrm{rk}(t), \mathrm{rk}(\llcorner \mathsf K\,u \lrcorner)) + 1`$、$`\mathrm{rk}(\llcorner \forall x \, t(x) \lrcorner) = \mathrm{rk}(\llcorner \mathsf K\,t(p) \lrcorner) + 1`$ である。$`\square`$

**定義 3（論理式の読み）.** 論理式 $`A`$ と、その自由変数への数の割り当て $`\eta`$ について、型 $`[\![A]\!]`$ を次で定める。

- $`[\![\bot]\!] = \llcorner \bot \lrcorner`$、$`[\![\top]\!] = \llcorner \mathsf P(\bot, \bot) \lrcorner`$。原子論理式 $`t = u`$、$`t \in P`$ は、項を $`\eta`$ で数にした原子の型に写す。
- $`[\![\lnot A]\!] = \llcorner \mathsf P([\![A]\!], \bot) \lrcorner`$、$`[\![A \to B]\!] = \llcorner \mathsf P([\![A]\!], [\![B]\!]) \lrcorner`$。
- $`[\![A \land B]\!] = \lnot (A \to \lnot B)`$ の読み、$`[\![A \lor B]\!] = \lnot A \to \lnot\lnot B`$ の読み、$`[\![A \leftrightarrow B]\!]`$ は 2 つの含意の $`\land`$ の読み。
- $`[\![\forall x \, A]\!] = \llcorner \forall x \, [\![A]\!] \lrcorner`$、$`[\![\exists x \, A]\!] = \lnot \forall x \, \lnot A`$ の読み。

$`\mathrm{rk}(A) := \mathrm{rk}([\![A]\!])`$ を $`A`$ の **階数** と呼ぶ。原子の階数は 0 なので、$`\mathrm{rk}(A)`$ は割り当てによらない。

**例 1.** $`r := \mathrm{rk}(\varphi)`$ とする。$`\mathrm{Min}(\varphi)`$ の部分の階数は次のとおりである。

| 論理式 | 階数 |
|---|---|
| $`n \in P`$ | $`0`$ |
| $`\lnot\, y \in P`$ | $`2`$ |
| $`\exists n \, (n \in P)`$ | $`5`$ |
| $`\varphi(y, x) \to \lnot\, y \in P`$ | $`\max(r, 3) + 1`$ |
| $`\forall y \, (\varphi(y, x) \to \lnot\, y \in P)`$ | $`\max(r, 3) + 3`$ |
| $`x \in P \land \forall y \, (\cdots)`$ | $`\max(r, 3) + 7`$ |
| $`\exists x \, (\cdots)`$ | $`\max(r, 3) + 11`$ |
| $`\mathrm{Min}(\varphi)`$ | $`\max(r, 3) + 13`$ |

これは定義 3 から手で計算した。[本編の例 2](../../../1st/ja/05-bm4-lower-calculus.md#52-型と行) と違い、最後に $`\forall X`$ が無いので、$`\mathrm{Min}(\varphi)`$ の階数は 2 小さい。

## 4.2 プログラムと値

記法は本編と同じである。有限列を $`[s_0, \ldots, s_{j-1}]`$ と書き、列 $`\Gamma`$ の後ろに $`\Delta`$ をつないだ列を $`\Gamma \frown \Delta`$ と書く。列 $`\Gamma`$ の **変数** は添字 $`i`$ で、$`\Gamma(i)`$ はその成分である。変数の列 $`\vec x`$ について $`\Gamma(\vec x) := [\Gamma(x_0), \ldots, \Gamma(x_{m-1})]`$ とする。型の有限列を **文脈** と呼ぶ。

**定義 4（プログラム）.** 自然数 $`V`$（**階数の上限**）、文脈 $`\Gamma`$、自然数 $`d`$（**段数**）と **プログラム** $`Q`$ の関係 $`\Gamma \vdash_V Q : d`$ を、次の規則 (1)〜(5) で帰納的に定める。$`V`$ が決まっているときは、$`\vdash_V`$ を $`\vdash`$ と書く。横線の上の前提がすべて成り立つとき、横線の下が成り立つ。前提の後ろの $`(p \in S)`$ は、$`S`$ のすべての $`p`$ についてその前提が成り立つことを表す。プログラムの最初の語を **命令** と呼ぶ。

(1) $`\mathtt{call}`$：

```math
\frac{\Gamma(f) = t \qquad \mathrm{rk}(t) \le V \qquad p \in \mathrm{Par}(t) \qquad \Gamma(\vec x) = \mathrm{args}(t, p)}{\Gamma \vdash \mathtt{call}\ f\ p\ \vec x : d}
```

(2) $`\mathtt{alloc}`$：$`t`$ は $`\llcorner n \in P \lrcorner`$ の形でない型、$`C = (C_p)_{p \in \mathrm{Par}(t)}`$ とする。

```math
\frac{\mathrm{rk}(t) \le V \qquad \Gamma(\vec y) = \Delta \qquad e \le d \qquad \mathrm{args}(t, p) \frown \Delta \vdash C_p : e \ \ (p \in \mathrm{Par}(t)) \qquad \Gamma \frown [t] \vdash Q' : d}{\Gamma \vdash \mathtt{alloc}\ t\ \vec y\ e\ C\ Q' : d + 1}
```

(3) $`\mathtt{allocBatch}`$：各 $`t_i`$ は $`\llcorner n \in P \lrcorner`$ の形でない型、$`C_i = (C_{i,p})_{p \in \mathrm{Par}(t_i)}`$ とする。$`\Gamma_0 := \Gamma`$、$`\Gamma_{i+1} := \Gamma_i \frown [t_i]`$ とする。

```math
\frac{\begin{gathered} g \le d \qquad \Gamma_n \vdash Q' : g \qquad \mathrm{rk}(t_i) \le V \ \ (i \lt n) \qquad \Gamma_i(\vec y_i) = \Delta_i \ \ (i \lt n) \cr e_i \le g \ \ (i \lt n) \qquad \mathrm{args}(t_i, p) \frown \Delta_i \vdash C_{i,p} : e_i \ \ (i \lt n,\ p \in \mathrm{Par}(t_i)) \end{gathered}}{\Gamma \vdash \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, C_i)_{i \lt n}\ g\ Q' : d + 1}
```

(4) $`\mathtt{first}`$ と (5) $`\mathtt{next}`$：

```math
\frac{\Gamma \frown [\llcorner y \in P \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N)}{\Gamma \vdash \mathtt{first}\ (Q'_y)_y : d + 1}
```

```math
\frac{\Gamma(\mathit{tok}) = \llcorner x \in P \lrcorner \qquad \Gamma \frown [\llcorner y \in P \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N,\ R(y, x))}{\Gamma \vdash \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y : d + 1}
```

**定義 5（値）.** 型 $`s`$ の **値** を、次の条件を満たす組として帰納的に定める。

```math
(\Delta, \vec w, g, C), \qquad C = (C_p)_{p \in \mathrm{Par}(s)}
```

- $`\Delta`$ は文脈で、$`\vec w = [w_0, \ldots, w_{j-1}]`$ は、各 $`w_i`$ が $`\Delta(i)`$ の値である列である。$`\vec w`$ を **取り込んだ値** と呼ぶ。
- $`g`$ は自然数である。$`g`$ を **保存した段数** と呼ぶ。
- 各 $`p \in \mathrm{Par}(s)`$ について、$`\mathrm{args}(s, p) \frown \Delta \vdash C_p : g`$ である。$`C_p`$ を **本体** と呼ぶ。

型 $`\llcorner n \in P \lrcorner`$ の値を **札**、型 $`\llcorner \mathsf K\,t \lrcorner`$ の値を $`t`$ の **継続** と呼ぶ。$`\mathbf 0 := ([\,], [\,], 0, \emptyset)`$ は、どの型 $`\llcorner n \in P \lrcorner`$ の値でもある。

**定義 6（局面と 1 歩）.** **局面** は組 $`\langle Q, \varepsilon \rangle`$ である。ここで、ある文脈 $`\Gamma`$ と $`d`$ について $`\Gamma \vdash Q : d`$ であり、$`\varepsilon`$ は、各 $`\varepsilon_i`$ が $`\Gamma(i)`$ の値である列である。$`\Gamma`$ を局面の文脈と呼ぶ。$`\varepsilon(\vec x) := [\varepsilon_{x_0}, \ldots, \varepsilon_{x_{m-1}}]`$ とする。局面の間の関係 $`\to`$（**1 歩**）を、命令ごとに次で定める。

```math
\begin{aligned}
\langle \mathtt{call}\ f\ p\ \vec x, \varepsilon \rangle &\to \langle C_p, \varepsilon(\vec x) \frown \vec w \rangle && (\varepsilon_f = (\Delta, \vec w, g, C)), \cr
\langle \mathtt{alloc}\ t\ \vec y\ e\ C\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon \frown [(\Gamma(\vec y), \varepsilon(\vec y), e, C)] \rangle, \cr
\langle \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, C_i)_{i \lt n}\ g\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon^{(n)} \rangle && (\varepsilon^{(0)} := \varepsilon,\ \varepsilon^{(i+1)} := \varepsilon^{(i)} \frown [(\Gamma_i(\vec y_i), \varepsilon^{(i)}(\vec y_i), e_i, C_i)]), \cr
\langle \mathtt{first}\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N), \cr
\langle \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N,\ R(y, x)).
\end{aligned}
```

右の括弧は、1 歩があるための条件である。$`\mathtt{first}`$ と $`\mathtt{next}`$ では、条件を満たす各 $`y`$ について 1 歩がある。この $`y`$ を選ぶものを **神託** と呼び、$`y`$ を神託の **答え** と呼ぶ。1 歩の後の局面の文脈は、命令ごとに次のとおりである。

- $`\mathtt{call}`$：$`\mathrm{args}(t, p) \frown \Delta`$。$`t = \Gamma(f)`$ で、$`\Delta`$ は呼ばれた値の文脈である。
- $`\mathtt{alloc}`$：$`\Gamma \frown [t]`$。$`\mathtt{allocBatch}`$：$`\Gamma_n`$。
- $`\mathtt{first}`$、$`\mathtt{next}`$：$`\Gamma \frown [\llcorner y \in P \lrcorner]`$。

**性質 2.**

1. $`\langle Q, \varepsilon \rangle`$ が局面で $`\langle Q, \varepsilon \rangle \to \langle Q', \varepsilon' \rangle`$ なら、$`\langle Q', \varepsilon' \rangle`$ も、上に書いた文脈の局面である。
2. 規則 (1) には続きのプログラムの前提が無い。よって、$`\mathtt{call}`$ の 1 歩の後の局面のプログラムは、呼ばれた値の本体である。呼び出した側のプログラムの続きは、どこにも残らない。
3. 局面 $`\langle Q, \varepsilon \rangle`$ から 1 歩が無いのは、$`Q = \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y`$ で、$`R(y, x)`$ を満たす $`y`$ が無いときだけである。
4. $`\Gamma \vdash Q : d`$ なら、$`\langle Q, \varepsilon \rangle`$ からの 1 歩の列で、最初の $`\mathtt{call}`$ の 1 歩より前にあるほかの命令の 1 歩は、高々 $`d`$ 個である。

**証明.** [本編の第 5 章の性質 3](../../../1st/ja/05-bm4-lower-calculus.md#53-プログラムと値) の証明から、$`\mathtt{fresh}`$、$`\mathtt{pack}`$、$`\mathtt{unpack}`$ の場合を除いたものである。1 は命令ごとに確かめる。たとえば $`\mathtt{call}`$ では、$`\varepsilon_f = (\Delta, \vec w, g, C)`$ は $`t = \Gamma(f)`$ の値なので、$`\mathrm{args}(t, p) \frown \Delta \vdash C_p : g`$ である。$`\varepsilon(\vec x) \frown \vec w`$ の成分は、$`\Gamma(\vec x) \frown \Delta = \mathrm{args}(t, p) \frown \Delta`$ の対応する成分の値である。3 では、$`\mathtt{call}`$ の条件は $`\varepsilon_f`$ が $`\Gamma(f)`$ の値なのでいつも成り立ち、$`\mathtt{first}`$ の答えはいつもある。4 では、規則 (2)〜(5) の下の段数は $`d + 1`$ で、続きの段数は $`d`$ 以下である。$`\square`$

性質 2 の 2 から、値は答えを呼び出した側に返さない。答えは、引数として受け取った継続を呼び出して渡す。この書き方を **継続渡しの形**（CPS）と呼ぶ。

**例 2.** $`t := \llcorner \mathsf P(0 \in P, 0 \in P) \lrcorner`$ の値を 1 つ作る。$`V \ge 1`$ とする。定義 2 から $`\mathrm{args}(t, \ast) = [\llcorner 0 \in P \lrcorner, \llcorner \mathsf K\,(0 \in P) \lrcorner]`$ である。

```math
\mathit{id} := ([\,], [\,], 0, C), \qquad C_\ast := \mathtt{call}\ 1\ \ast\ [0]
```

文脈 $`[\llcorner 0 \in P \lrcorner, \llcorner \mathsf K\,(0 \in P) \lrcorner]`$ で、変数 1 の型の階数は 1 で、そのパラメータ $`\ast`$ の引数の型は $`[\llcorner 0 \in P \lrcorner]`$ である。よって規則 (1) から $`C_\ast`$ は段数 0 のプログラムであり、$`\mathit{id}`$ は $`t`$ の値である。札 $`z`$ と継続 $`\kappa = (\Delta, \vec w, g, C')`$ で呼び出すと、定義 6 から次のように進む。

```math
\langle C_\ast, [z, \kappa] \rangle \to \langle C'_\ast, [z] \frown \vec w \rangle
```

つまり $`\mathit{id}`$ は、札 $`z`$ をそのまま $`\kappa`$ に渡す。$`\mathit{id}`$ が $`0 \in P \to 0 \in P`$ の証拠である。これは定義 4〜6 から手で確かめた。

## 4.3 導出のコンパイル

**定義 7（生産者）.** 論理式 $`A`$ の **生産者** は、自然数 $`N`$ と、次のプログラムの族の組である。$`V, d \ge N`$、自由変数への割り当て $`\eta`$、文脈 $`\Gamma`$、$`\Gamma(k) = \llcorner \mathsf K\,[\![A]\!] \lrcorner`$ を満たす変数 $`k`$ ごとに、$`\Gamma \vdash_V Q : d`$ を満たすプログラム $`Q`$ がある。$`Q`$ は、$`[\![A]\!]`$ の値を $`k`$ に渡す。ただし、途中で別の値を呼び出してもよい。$`N`$ を生産者の **上界** と呼ぶ。

**定理 1（コンパイル）.** 導出 $`D : \mathrm{PA} \vdash \sigma`$ から、$`\sigma`$ の生産者 $`\mathrm{comp}(D)`$ が作れる。上界は $`D`$ の木についての再帰で決まる。

**証明の概略.** 導出の規則ごとに、生産者を作る。三段論法、汎化、代入、強め、論理公理は、[本編の第 5 章の定理 1](../../../1st/ja/05-bm4-lower-calculus.md#54-導出のコンパイル) と同じである。

- **三段論法**：$`A`$ の生産者 $`x`$ と $`A \to B`$ の生産者 $`f`$ から、$`B`$ の生産者を作る。$`[\![A \to B]\!]`$ の値 $`g`$ を受け取る継続 $`\kappa`$ を $`\mathtt{alloc}`$ で作る。$`\kappa`$ の本体は、$`[\![A]\!]`$ の値 $`u`$ を受け取って $`\mathtt{call}\ g\ \ast\ [u, k]`$ を行う継続 $`\kappa'`$ を作り、$`x`$ のプログラムを $`\kappa'`$ で実行する。最後に $`f`$ のプログラムを $`\kappa`$ で実行する。
- **汎化**：$`\llcorner \forall x \, [\![A]\!] \lrcorner`$ の値を作る。その本体は、数 $`x`$ を受け取ると、前提のプログラムを $`x`$ の割り当てで実行する。
- **代入、強め**：上界は変わらない。強めでは、消す変数に数を 1 つ割り当てる。
- **論理公理**：固定したプログラムの型紙で与える。たとえば $`(\lnot A \to A) \to A`$ は、今の継続を取り込んだ値 $`e : [\![\lnot A]\!]`$ を作る。$`e`$ は、$`A`$ の値 $`u`$ を受け取ると、自分の継続を捨て、取り込んだ継続に $`u`$ を渡す。等号の代入公理は、メタ理論で $`t = u`$ かどうかで場合を分ける。
- **公理 1 から 7**：札の型 $`\llcorner n \in P \lrcorner`$ を含まない型 $`t`$ について、$`t`$ が真なら $`t`$ の値を作るプログラム、偽なら $`t`$ の値を受け取って捨てるプログラムを、$`t`$ の構成についての再帰で作る。上界は $`3\,\mathrm{rk}(t) + 2`$ である。公理 1 から 7 は $`\mathbb N`$ で真なので、1 つ目のプログラムを使う。
- **帰納法**：論理式 $`\theta`$ の例 $`(\theta(0) \land \forall i \, (\theta(i) \to \theta(S i))) \to \forall n \, \theta(n)`$ の値を作る。パラメータは割り当てで固定する。公理 8 はこの例の全称閉包である。全称閉包の値は、$`\vec p`$ のパラメータ 1 つごとに汎化の方法を使って作る。数 $`n`$ での本体は、1 回の $`\mathtt{allocBatch}`$ で $`n`$ 個の継続 $`\kappa_0, \ldots, \kappa_{n-1}`$ を作る。
  - $`\kappa_i`$ は $`[\![\theta(i)]\!]`$ の値 $`v`$ を受け取る。帰納法の段の値を $`i`$ で特殊化し、その結果に $`v`$ を適用して、$`[\![\theta(i+1)]\!]`$ の値を $`\kappa_{i+1}`$ に渡す。$`\kappa_n`$ は与えられた継続である。
  - $`\mathtt{allocBatch}`$ では、後に作る値が先に作った値を取り込める。よって $`\kappa_{n-1}, \ldots, \kappa_0`$ の順に作る。
  - 本体の段数は $`n`$ によらない。
  - 本編と違い、$`\kappa_i`$ が受け取る値の階数は $`\mathrm{rk}(\theta)`$ である。$`\mathrm{comp}(D)`$ のプログラムの階数は、帰納法に使う論理式の階数とともに大きくなる。$`\square`$

**[解説]** 読み $`[\![\cdot]\!]`$ は二重否定による翻訳である。古典論理の公理は、継続を取り込むことで実現される。$`n \in P`$ の証拠は札だけであり、札は呼び出せない。

## 4.4 挑戦者

**定義 8（挑戦者）.** **挑戦者** は、$`[\![\mathrm{Min}(\varphi)]\!]`$ の値 $`\mu`$ を受け取る継続で、次を行う。

1. $`\mathtt{first}`$ で神託から $`x_0`$ と $`\llcorner x_0 \in P \lrcorner`$ の札を受け取る。これで $`\exists n \, (n \in P)`$ の値を作り、$`\mu`$ に渡す。
2. 証明は、ある $`x`$ について、$`\llcorner x \in P \lrcorner`$ の札と「$`x`$ は極小」の値 $`\nu`$ の組を返してくる。挑戦者は $`\mathtt{next}\ R\ x`$ で神託から $`y`$（$`R(y, x)`$）と $`\llcorner y \in P \lrcorner`$ の札を受け取る。
3. $`R(y, x)`$ から $`\varphi(y, x)`$ は真である。公理 1 から 7 と同じ方法で $`[\![\varphi(y, x)]\!]`$ の値を作る。$`\nu`$ を $`y`$ で特殊化し、その値に適用して $`\lnot\, y \in P`$ の値を得る。それを $`\llcorner y \in P \lrcorner`$ の札に適用して、$`\llcorner \bot \lrcorner`$ の値に入る。

[本編の定義 9](../../../1st/ja/05-bm4-lower-calculus.md#55-挑戦者) の最初の段（$`\mu`$ を $`X = P`$ で特殊化する）は要らない。$`\mathrm{Min}(\varphi)`$ が $`P`$ についての文だからである。

**定義 9（階数の上限と $`c_D`$）.** [本編の定義 10](../../../1st/ja/05-bm4-lower-calculus.md#55-挑戦者) と同じ式で $`V`$ を定める。

```math
V := N(\mathrm{comp}(D)) + 3\,\mathrm{rk}(\varphi) + 2 + \mathrm{rk}(\varphi) + 64
```

$`\mathrm{comp}(D)`$ の生産者のプログラムを、挑戦者を継続として、段数 $`V`$ で実行する。これを、$`[\,] \vdash_V c_D : V + 1`$ を満たす 1 つのプログラム $`c_D`$ にまとめる。

$`V`$ は $`D`$ と $`\varphi`$ だけから決まる。神託の答えにはよらない。$`c_D`$ が $`\mathtt{first}`$ と $`\mathtt{next}`$ を使うのは挑戦者の中だけで、$`\mathtt{next}`$ の関係はいつも $`R`$ である。

挑戦者の $`\mathtt{next}`$ に答え続けることは、$`P`$ が $`R`$ の無限の降下列であると主張し続けることである。$`\mathrm{Min}(\varphi)`$ の証明は、いつか極小な元を主張する。そのたびに挑戦者は、より小さい元を求める。第 5 章で、この実行に PrSS の数列の降下を割り当てられると仮定して、埋め込みを作る。

## このリポジトリでの使われ方

| 使う章 | 使う言葉 |
|---|---|
| [5 実行と埋め込み](05-machine.md) | 型、階数、性質 1、プログラム、値、局面、1 歩、局面の文脈、札、神託、性質 2、挑戦者、$`V`$、$`c_D`$ |
| [6 1 歩の降下の証明](06-descent.md) | 型、階数 $`\mathrm{rk}`$、パラメータ、引数の型、性質 1、文脈、プログラム、階数の上限 $`V`$、段数、値、取り込んだ値、本体、札、$`\mathbf 0`$、局面、1 歩、$`c_D`$ |
