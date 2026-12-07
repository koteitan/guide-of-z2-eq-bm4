[←← Root](../README-ja.md) | [← Previous](05-machine.md) | [English](../en/06-descent.md) | [Japanese](06-descent.md)

# 6. 1 歩の降下の証明

前提

| 章 | ここで使う言葉 |
|---|---|
| （なし） | 順序数の和・積・冪、上限、可算順序数、整礎な帰納法 |
| [1 PrSS](01-prss.md) | 数列、長さ、親、展開 $`A[n]`$、悪い根、良い部分、悪い部分、種 $`T_m`$、生成された数列 $`\mathcal G`$、1 歩の展開、PrSS の順序 $`\lt`$ |
| [4 導出をプログラムに変える](04-calculus.md) | 型、階数 $`\mathrm{rk}`$、パラメータ $`\mathrm{Par}`$、引数の型 $`\mathrm{args}`$、性質 1、文脈、プログラム、規則 (1)〜(5)、階数の上限 $`V`$、段数、値、取り込んだ値、本体、札、$`\mathbf 0`$、局面、1 歩、$`c_D`$ |
| [5 実行と埋め込み](05-machine.md) | 初めの局面 $`K_0`$、実行、1 歩のばした実行、命題 1、$`\mathrm{ord}`$、$`\mathrm{ht}`$、性質 1 |

この章は、[第 5 章の命題 1](05-machine.md#52-1-歩の降下) を証明する。すべての提示 $`\varphi`$ と、$`\mathrm{Min}(\varphi)`$ の PA からのすべての導出 $`D`$ について、$`c_D`$ は $`h := V + 3`$ で命題 1 を満たす。$`V`$ は [第 4 章の定義 9](04-calculus.md#44-挑戦者) の階数の上限である。これで、[第 3 章の定理 2](03-main.md#33-prss-の下界の形) と[定理 1](03-main.md#31-主定理) の証明が終わる（6.9 節）。

[第 5 章の性質 1](05-machine.md#52-1-歩の降下) から、次の 2 つを示せばよい。

- 実行を 1 歩ずつのばす無限の列は無い。
- $`\mathrm{ht}(\rho_0) \lt \mathrm{ord}(T_{V+3})`$ である。

方法は次のとおりである。

- 局面に順序数（**評価**）を割り当てる。レベル 0 の評価は 1 歩ごとに真に減る（6.2 節、6.3 節）。
- レベル $`k`$ の評価は、階数が $`k`$ より小さい型の値を 1 つの順序数（重み）だけで読む。レベル $`k+1`$ の評価が $`\alpha`$ なら、レベル $`k`$ の評価は $`\omega^\alpha`$ 以下である（6.4 節、6.5 節）。
- レベル $`V+1`$ の評価は $`\omega^{V+2}`$ 以下である（6.6 節）。よって $`c_D`$ のレベル 0 の評価は $`\omega`$ の $`V+3`$ 段の塔より小さい（6.7 節）。
- PrSS の種について $`\mathrm{ord}(T_h)`$ は $`\omega`$ の $`h`$ 段の塔以上である（6.8 節）。

この方法は、本編の第 6 章の機械を使わない。[第 5 章の 5.4 節](05-machine.md#54-命題-1-が本編の方法で示せない理由)が求めた「引数を先祖の関係で見せる方法とは別の方法」の 1 つである。上界が $`\alpha`$ から $`\omega^\alpha`$ になる形は、無限の論理でカットの階数を 1 つ下げるときの高さの評価と同じである。この章はその結果を使わない。

証明全体はメタ理論（集合論）の中で行う。

## 6.1 順序数の準備

順序数の和 $`\alpha + \beta`$、積 $`\alpha \cdot \beta`$、冪 $`\omega^\alpha`$ は通常のものである。和と積は可換でない。可算順序数の全体を $`\omega_1`$ と書く。$`\omega_1`$ の元の可算個の族の上限は、$`\omega_1`$ に入る。空の族の上限は 0 とする。

**定義 1（塔）.** 順序数 $`\alpha`$ と自然数 $`j`$ について、$`\mathrm{tw}_0(\alpha) := \alpha`$、$`\mathrm{tw}_{j+1}(\alpha) := \omega^{\mathrm{tw}_j(\alpha)}`$ とする。$`\tau(h) := \mathrm{tw}_h(1)`$ とする。

**例 1.** $`\tau(0) = 1`$、$`\tau(1) = \omega`$、$`\tau(2) = \omega^\omega`$、$`\tau(3) = \omega^{\omega^\omega}`$ である。これは定義 1 から手で計算した。

**事実 1.** $`\alpha, \beta, M, x, y`$ を順序数、$`n`$ を自然数とする。

1. $`\alpha \le \beta`$ なら $`\omega^\alpha \le \omega^\beta`$ である。$`\alpha \lt \beta`$ なら $`\omega^\alpha \lt \omega^\beta`$ である。
2. $`\omega^{M+1} = \omega^M \cdot \omega`$ である。$`x, y \lt \omega^M \cdot \omega`$ なら $`x + y \lt \omega^M \cdot \omega`$ と $`x \cdot n \lt \omega^M \cdot \omega`$ である。
3. $`x \le \omega^M`$ かつ $`y \le \omega^M`$ なら、$`x + y + 1 \le \omega^{M+1}`$ である。特に $`x \le \omega^M`$ なら $`x + 1 \le \omega^{M+1}`$ である。
4. $`\omega^\alpha = \max(1, \sup_{\beta \lt \alpha} \omega^\beta \cdot \omega)`$ である。

**証明.** 1、2、4 は冪の定義と標準的な性質である。2 の和：$`x \lt \omega^M \cdot n`$、$`y \lt \omega^M \cdot m`$ を満たす自然数 $`n, m`$ がある。$`x + y \lt \omega^M \cdot (n + m) \lt \omega^M \cdot \omega`$ である。2 の積は、和を $`n`$ 回使う。3：$`x, y, 1 \le \omega^M \lt \omega^M \cdot \omega`$ なので、2 から $`x + y + 1 \lt \omega^{M+1}`$ である。$`\square`$

## 6.2 評価

**定義 2（評価の値）.** 型 $`t`$ について、**評価の値** の集合 $`\mathcal S(t) := \omega_1 \times \mathcal F(t)`$ を、$`\mathrm{rk}(t)`$ についての再帰で定める。

- $`\mathcal F(t)`$ は次の関数の集合である。$`p \in \mathrm{Par}(t)`$ と、各 $`a_i`$ が $`\mathcal S(\mathrm{args}(t, p)(i))`$ の元である列 $`\vec a = [a_0, \ldots, a_{m-1}]`$ に、$`\omega_1`$ の元を割り当てる。
- [第 4 章の性質 1](04-calculus.md#41-型と階数) から $`\mathrm{args}(t, p)`$ の型の階数は $`\mathrm{rk}(t)`$ より小さいので、この再帰は定まる。
- $`x = (\alpha, F) \in \mathcal S(t)`$ について、$`\mathrm{wt}(x) := \alpha`$ を $`x`$ の **重み** と呼ぶ。$`x(p, \vec a) := F(p, \vec a)`$ と書き、$`F`$ を $`x`$ の **働き** と呼ぶ。

文脈 $`\Gamma`$ について、各 $`\sigma_i`$ が $`\mathcal S(\Gamma(i))`$ の元である列 $`\sigma`$ を、$`\Gamma`$ の **評価の列** と呼ぶ。$`\mathrm{mw}(\sigma) := \max_i \mathrm{wt}(\sigma_i)`$ とし、$`\mathrm{mw}([\,]) := 0`$ とする。$`\sigma(\vec x) := [\sigma_{x_0}, \ldots, \sigma_{x_{m-1}}]`$ とする。

$`\underline 0_t := (0, \text{定数 } 0) \in \mathcal S(t)`$ とする。$`\underline 0_\Gamma := [\underline 0_{\Gamma(0)}, \underline 0_{\Gamma(1)}, \ldots]`$ とする。

型 $`t`$、文脈 $`\Delta`$、関数の族 $`F = (F_p)_{p \in \mathrm{Par}(t)}`$、$`\Delta`$ の評価の列 $`\vec b`$ をとる。各 $`F_p`$ は $`\mathrm{args}(t, p) \frown \Delta`$ の評価の列に $`\omega_1`$ の元を割り当てる。このとき次の元を **閉包** と呼ぶ。

```math
\mathrm{clo}_t(F, \vec b) := \Bigl( \sup_{p \in \mathrm{Par}(t)} \bigl( F_p(\underline 0_{\mathrm{args}(t,p)} \frown \vec b) + 1 \bigr),\ (p, \vec a) \mapsto F_p(\vec a \frown \vec b) \Bigr) \in \mathcal S(t)
```

札の型 $`\llcorner n \in P \lrcorner`$ では $`\mathrm{Par}`$ が空なので、閉包はいつも $`(0, \emptyset) = \underline 0_{\llcorner n \in P \lrcorner}`$ である。

**定義 3（レベル $`k`$ の評価）.** $`k`$ を自然数とする。$`\Gamma \vdash Q : d`$ と $`\Gamma`$ の評価の列 $`\sigma`$ について、$`\mathrm{ev}_k(Q, \sigma) \in \omega_1`$ を、$`Q`$ を作る規則 (1)〜(5) についての再帰で定める。$`\mathrm{ev}_k(C, \cdot)`$ は族 $`(\sigma' \mapsto \mathrm{ev}_k(C_p, \sigma'))_p`$ を表す。

```math
\begin{aligned}
\mathrm{ev}_k(\mathtt{call}\ f\ p\ \vec x, \sigma) &:= \max(\mathrm{wt}(\sigma_f), \mathrm{mw}(\sigma(\vec x))) + 1 && (\mathrm{rk}(\Gamma(f)) \lt k), \cr
\mathrm{ev}_k(\mathtt{call}\ f\ p\ \vec x, \sigma) &:= \sigma_f(p, \sigma(\vec x)) + 1 && (\mathrm{rk}(\Gamma(f)) \ge k), \cr
\mathrm{ev}_k(\mathtt{alloc}\ t\ \vec y\ e\ C\ Q', \sigma) &:= \mathrm{ev}_k(Q', \sigma \frown [\mathrm{clo}_t(\mathrm{ev}_k(C, \cdot), \sigma(\vec y))]) + 1, \cr
\mathrm{ev}_k(\mathtt{allocBatch}\ (t_i, \vec y_i, e_i, C_i)_{i \lt n}\ g\ Q', \sigma) &:= \mathrm{ev}_k(Q', \sigma^{(n)}) + 1, \cr
\mathrm{ev}_k(\mathtt{first}\ (Q'_y)_y, \sigma) &:= \sup_{y \in \mathbb N} \bigl( \mathrm{ev}_k(Q'_y, \sigma \frown [\underline 0]) + 1 \bigr), \cr
\mathrm{ev}_k(\mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y, \sigma) &:= \sup_{y \in \mathbb N,\ R(y, x)} \bigl( \mathrm{ev}_k(Q'_y, \sigma \frown [\underline 0]) + 1 \bigr).
\end{aligned}
```

$`\mathtt{allocBatch}`$ では $`\sigma^{(0)} := \sigma`$、$`\sigma^{(i+1)} := \sigma^{(i)} \frown [\mathrm{clo}_{t_i}(\mathrm{ev}_k(C_i, \cdot), \sigma^{(i)}(\vec y_i))]`$ とする。上限は可算個の族の上限なので、値は $`\omega_1`$ に入る。

**定義 4（値と局面の評価）.** 型 $`s`$ の値 $`v = (\Delta, \vec w, g, C)`$ について、$`\mathrm{val}_k(v) := \mathrm{clo}_s(\mathrm{ev}_k(C, \cdot), \mathrm{val}_k(\vec w))`$ とする。$`\mathrm{val}_k(\vec w) := [\mathrm{val}_k(w_0), \ldots]`$ である。これは値の帰納的な定義についての再帰である。局面 $`K = \langle Q, \varepsilon \rangle`$ について $`\mathrm{ev}_k(K) := \mathrm{ev}_k(Q, \mathrm{val}_k(\varepsilon))`$ とする。

定義から $`\mathrm{val}_k(\mathbf 0) = \underline 0`$ である。$`\mathrm{val}_k(\varepsilon(\vec x)) = \mathrm{val}_k(\varepsilon)(\vec x)`$ と $`\mathrm{val}_k(\varepsilon \frown \varepsilon') = \mathrm{val}_k(\varepsilon) \frown \mathrm{val}_k(\varepsilon')`$ も成り立つ。

**例 2.** [第 4 章の例 2](04-calculus.md#42-プログラムと値) の値 $`\mathit{id} = ([\,], [\,], 0, C)`$、$`C_\ast = \mathtt{call}\ 1\ \ast\ [0]`$ を評価する。文脈 $`[\llcorner 0 \in P \lrcorner, \llcorner \mathsf K\,(0 \in P) \lrcorner]`$ で、変数 1 の型の階数は 1 である。評価の列 $`[z, \kappa]`$ について、次のとおりである。

```math
\mathrm{ev}_0(C_\ast, [z, \kappa]) = \kappa(\ast, [z]) + 1, \qquad \mathrm{ev}_2(C_\ast, [z, \kappa]) = \max(\mathrm{wt}(\kappa), \mathrm{wt}(z)) + 1
```

$`\mathrm{val}_0(\mathit{id})`$ の重みは $`\mathrm{ev}_0(C_\ast, [\underline 0, \underline 0]) + 1 = 2`$ である。これらは定義 2〜4 から手で計算した。

## 6.3 レベル 0 の評価は 1 歩ごとに減る

**補題 1.** $`K \to K'`$ なら $`\mathrm{ev}_0(K') \lt \mathrm{ev}_0(K)`$ である。

**証明.** $`\sigma := \mathrm{val}_0(\varepsilon)`$ とし、[第 4 章の定義 6](04-calculus.md#42-プログラムと値) の命令ごとに確かめる。レベル 0 では、どの型も $`\mathrm{rk} \ge 0`$ なので、$`\mathtt{call}`$ はいつも働きを使う。

- $`\mathtt{call}\ f\ p\ \vec x`$：$`\varepsilon_f = (\Delta, \vec w, g, C)`$ とする。$`\mathrm{ev}_0(K) = \sigma_f(p, \sigma(\vec x)) + 1 = \mathrm{ev}_0(C_p, \sigma(\vec x) \frown \mathrm{val}_0(\vec w)) + 1 = \mathrm{ev}_0(K') + 1`$ である。
- $`\mathtt{alloc}`$：新しい値の評価は $`\mathrm{clo}_t(\mathrm{ev}_0(C, \cdot), \sigma(\vec y))`$ なので、$`\mathrm{ev}_0(K) = \mathrm{ev}_0(K') + 1`$ である。$`\mathtt{allocBatch}`$ も同じである。
- $`\mathtt{first}`$ と $`\mathtt{next}`$：答え $`y`$ について、$`\mathrm{val}_0(\mathbf 0) = \underline 0`$ なので $`\mathrm{ev}_0(K') + 1 \le \mathrm{ev}_0(K)`$ である。$`\square`$

**系 1.** 実行を 1 歩ずつのばす無限の列は無い。実行 $`\rho`$ の最後の局面を $`K`$ とすると、$`\mathrm{ht}(\rho) \le \mathrm{ev}_0(K)`$ である。特に $`\mathrm{ht}(\rho_0) \le \mathrm{ev}_0(K_0)`$ である。

**証明.** 1 歩のばすと最後の局面の $`\mathrm{ev}_0`$ が真に減る（補題 1）。順序数の真に減る無限列は無い。不等式は $`\mathrm{ht}`$ の再帰についての帰納法で示す。$`\rho`$ を 1 歩のばした $`\rho'`$ の最後の局面を $`K'`$ とすると、$`\mathrm{ht}(\rho') + 1 \le \mathrm{ev}_0(K') + 1 \le \mathrm{ev}_0(K)`$ である。$`\square`$

## 6.4 重みのずれ

**定義 5（ずれの関係）.** 自然数 $`k`$ と $`\delta \in \omega_1`$ について、$`x, x' \in \mathcal S(t)`$ の関係 $`\mathrm{Df}_{k,\delta}(x, x')`$ を、$`\mathrm{rk}(t)`$ についての再帰で次のように定める。

- $`\mathrm{rk}(t) \lt k`$ なら、$`\mathrm{wt}(x) \le \delta + \mathrm{wt}(x')`$ である。
- $`\mathrm{rk}(t) \ge k`$ なら、すべての $`p \in \mathrm{Par}(t)`$ と、成分ごとに $`\mathrm{Df}_{k,\delta}(a_i, a'_i)`$ を満たす $`\mathrm{args}(t, p)`$ の評価の列 $`\vec a, \vec a'`$ について、$`x(p, \vec a) \le \delta + x'(p, \vec a')`$ である。

評価の列についての $`\mathrm{Df}_{k,\delta}(\sigma, \sigma')`$ は、成分ごとに成り立つことである。すべての $`\delta`$ について $`\mathrm{Df}_{k,\delta}(x, x)`$ が成り立つとき、$`x`$ は **$`k`$ で良い** という。評価の列が $`k`$ で良いとは、各成分が $`k`$ で良いことである。

$`\delta`$ は左から足す。順序数の和は可換でないので、この向きが要る。

**補題 2（基本補題）.** $`\mathrm{Df}_{k,\delta}(\sigma, \sigma')`$ なら、$`\mathrm{ev}_k(Q, \sigma) \le \delta + \mathrm{ev}_k(Q, \sigma')`$ である。

**証明.** まず閉包について次を示す。すべての $`p`$ と、$`\mathrm{Df}_{k,\delta}(\vec a, \vec a')`$ を満たす $`\vec a, \vec a'`$ について $`F_p(\vec a \frown \vec b) \le \delta + F'_p(\vec a' \frown \vec b')`$ なら、$`\mathrm{Df}_{k,\delta}(\mathrm{clo}_t(F, \vec b), \mathrm{clo}_t(F', \vec b'))`$ である。働きの条件は仮定そのものである。重みの条件は、$`\mathrm{Df}_{k,\delta}(\underline 0, \underline 0)`$ から次のとおりである。

```math
\sup_p \bigl( F_p(\underline 0 \frown \vec b) + 1 \bigr) \le \sup_p \bigl( \delta + F'_p(\underline 0 \frown \vec b') + 1 \bigr) \le \delta + \sup_p \bigl( F'_p(\underline 0 \frown \vec b') + 1 \bigr)
```

次に $`Q`$ についての帰納法で示す。$`t := \Gamma(f)`$ とする。

- $`\mathtt{call}`$ で $`\mathrm{rk}(t) \lt k`$：$`\mathrm{args}(t, p)`$ の型の階数も $`k`$ より小さい。よって $`\mathrm{wt}(\sigma_f)`$ と $`\mathrm{mw}(\sigma(\vec x))`$ は、それぞれ $`\delta + \mathrm{wt}(\sigma'_f)`$ と $`\delta + \mathrm{mw}(\sigma'(\vec x))`$ 以下である。$`(\delta + M) + 1 = \delta + (M + 1)`$ から結論が出る。
- $`\mathtt{call}`$ で $`\mathrm{rk}(t) \ge k`$：$`\mathrm{Df}_{k,\delta}(\sigma_f, \sigma'_f)`$ の働きの条件そのものである。
- $`\mathtt{alloc}`$ と $`\mathtt{allocBatch}`$：本体についての帰納法の仮定から、上の閉包の主張の仮定が成り立つ。よって新しい評価の値どうしも $`\mathrm{Df}_{k,\delta}`$ を満たす。続きのプログラムについての帰納法の仮定を使う。
- $`\mathtt{first}`$ と $`\mathtt{next}`$：$`\mathrm{Df}_{k,\delta}(\underline 0, \underline 0)`$ と、重みの条件と同じ上限の計算を使う。$`\square`$

**系 2.**

1. $`\underline 0_t`$ は $`k`$ で良い。
2. $`\vec b`$ が $`k`$ で良いなら、$`\mathrm{clo}_t(\mathrm{ev}_k(C, \cdot), \vec b)`$ は $`k`$ で良い。

**証明.** 1 は定義から出る。2 は、補題 2 を $`\vec a \frown \vec b`$ と $`\vec a' \frown \vec b`$ に使い、閉包の主張を使う。$`\square`$

**補題 3（代入）.** 文脈 $`\Theta`$ の型の階数はすべて $`k`$ より小さいとする。$`\vec a`$ を $`\Theta`$ の評価の列、$`\vec b`$ を $`\Delta`$ の $`k`$ で良い評価の列とし、$`\Theta \frown \Delta \vdash Q : d`$ とする。このとき次が成り立つ。

```math
\mathrm{ev}_k(Q, \vec a \frown \vec b) \le \mathrm{mw}(\vec a) + \mathrm{ev}_k(Q, \underline 0_\Theta \frown \vec b)
```

**証明.** $`\delta := \mathrm{mw}(\vec a)`$ とする。$`a_i`$ の型の階数は $`k`$ より小さいので、$`\mathrm{wt}(a_i) \le \delta = \delta + \mathrm{wt}(\underline 0)`$ から $`\mathrm{Df}_{k,\delta}(a_i, \underline 0)`$ である。$`\vec b`$ は良いので $`\mathrm{Df}_{k,\delta}(\vec b, \vec b)`$ である。補題 2 を使う。$`\square`$

## 6.5 レベルを 1 つ下げる

**定義 6（下げの関係）.** 自然数 $`k`$ について、$`x, x' \in \mathcal S(t)`$ の関係 $`\mathrm{Lw}_k(x, x')`$ を、$`\mathrm{rk}(t)`$ についての再帰で次のように定める。$`x`$ はレベル $`k`$ の側、$`x'`$ はレベル $`k+1`$ の側の評価の値である。

- $`\mathrm{rk}(t) \lt k`$ なら、$`\mathrm{wt}(x) \le \omega^{\mathrm{wt}(x')}`$ である。
- $`\mathrm{rk}(t) = k`$ なら、すべての $`p`$ と、成分ごとに $`\mathrm{Lw}_k`$ を満たし $`\vec a`$ が $`k`$ で良い評価の列 $`\vec a, \vec a'`$ について、$`x(p, \vec a) + 1 \le \omega^{\max(\mathrm{wt}(x'), \mathrm{mw}(\vec a')) + 1}`$ である。
- $`\mathrm{rk}(t) \gt k`$ なら、同じ $`p, \vec a, \vec a'`$ について、$`x(p, \vec a) \le \omega^{x'(p, \vec a')}`$ である。

評価の列についての $`\mathrm{Lw}_k(\sigma, \sigma')`$ は、成分ごとに成り立つことである。

すべての型 $`s`$ で $`\mathrm{Lw}_k(\underline 0_s, \underline 0_s)`$ である。$`\mathrm{rk}(s) \lt k`$ なら $`0 \le \omega^0`$ である。$`\mathrm{rk}(s) = k`$ なら、どの順序数 $`M`$ でも $`0 + 1 \le \omega \le \omega^{M+1}`$ である。$`\mathrm{rk}(s) \gt k`$ なら $`0 \le \omega^0`$ である。

型の階数が $`k`$ のとき、レベル $`k`$ は値を働きで読み、レベル $`k+1`$ は重みで読む。2 つ目の条件はこの 2 つの読みをつなぐ。

**補題 4（下げの補題）.** $`\mathrm{Lw}_k(\sigma, \sigma')`$ で、$`\sigma`$ が $`k`$ で良いなら、次が成り立つ。

```math
\mathrm{ev}_k(Q, \sigma) \le \omega^{\mathrm{ev}_{k+1}(Q, \sigma')}
```

**証明.** $`Q`$ についての帰納法で示す。事実 1 の 1、3 を何度も使う。

$`\mathtt{call}\ f\ p\ \vec x`$ では、$`t := \Gamma(f)`$、$`\vec a := \sigma(\vec x)`$、$`\vec a' := \sigma'(\vec x)`$ とする。

- $`\mathrm{rk}(t) \lt k`$：引数の型の階数も $`k`$ より小さい。$`M := \max(\mathrm{wt}(\sigma'_f), \mathrm{mw}(\vec a'))`$ とすると、$`\mathrm{ev}_{k+1} = M + 1`$ で、$`\mathrm{ev}_k = \max(\mathrm{wt}(\sigma_f), \mathrm{mw}(\vec a)) + 1 \le \omega^M + 1 \le \omega^{M+1}`$ である。
- $`\mathrm{rk}(t) = k`$：$`\mathrm{ev}_k = \sigma_f(p, \vec a) + 1`$、$`\mathrm{ev}_{k+1} = \max(\mathrm{wt}(\sigma'_f), \mathrm{mw}(\vec a')) + 1`$ である。定義 6 の 2 つ目の条件そのものである。
- $`\mathrm{rk}(t) \gt k`$：$`\mathrm{ev}_k = \sigma_f(p, \vec a) + 1 \le \omega^{\sigma'_f(p, \vec a')} + 1 \le \omega^{\sigma'_f(p, \vec a') + 1} = \omega^{\mathrm{ev}_{k+1}}`$ である。

$`\mathtt{alloc}\ t\ \vec y\ e\ C\ Q'`$ では、$`\vec b := \sigma(\vec y)`$、$`\vec b' := \sigma'(\vec y)`$、$`x := \mathrm{clo}_t(\mathrm{ev}_k(C, \cdot), \vec b)`$、$`x' := \mathrm{clo}_t(\mathrm{ev}_{k+1}(C, \cdot), \vec b')`$ とする。$`x`$ は系 2 から $`k`$ で良い。$`\mathrm{Lw}_k(x, x')`$ を示せば、$`Q'`$ についての帰納法の仮定と事実 1 の 3 から結論が出る。$`m_p := \mathrm{ev}_{k+1}(C_p, \underline 0 \frown \vec b')`$ とする。$`\underline 0`$ は $`k`$ で良く（系 2）、$`\mathrm{Lw}_k(\underline 0, \underline 0)`$ である。よって帰納法の仮定から $`\mathrm{ev}_k(C_p, \underline 0 \frown \vec b) \le \omega^{m_p}`$ である。

$`\mathrm{rk}(t) \lt k`$ の場合は、次のとおりである。

```math
\mathrm{wt}(x) = \sup_p \bigl( \mathrm{ev}_k(C_p, \underline 0 \frown \vec b) + 1 \bigr) \le \sup_p \omega^{m_p + 1} \le \omega^{\sup_p (m_p + 1)} = \omega^{\mathrm{wt}(x')}
```

$`\mathrm{rk}(t) = k`$ の場合：$`\mathrm{args}(t, p)`$ の型の階数は $`k`$ より小さい。$`M := \max(\mathrm{wt}(x'), \mathrm{mw}(\vec a'))`$ とする。補題 3 から $`x(p, \vec a) = \mathrm{ev}_k(C_p, \vec a \frown \vec b) \le \mathrm{mw}(\vec a) + \omega^{m_p}`$ である。$`\mathrm{mw}(\vec a) \le \omega^{\mathrm{mw}(\vec a')} \le \omega^M`$ で、$`m_p \lt \mathrm{wt}(x') \le M`$ から $`\omega^{m_p} \le \omega^M`$ である。事実 1 の 3 から $`x(p, \vec a) + 1 \le \omega^{M+1}`$ である。

$`\mathrm{rk}(t) \gt k`$ の場合：帰納法の仮定から $`x(p, \vec a) = \mathrm{ev}_k(C_p, \vec a \frown \vec b) \le \omega^{\mathrm{ev}_{k+1}(C_p, \vec a' \frown \vec b')} = \omega^{x'(p, \vec a')}`$ である。

$`\mathtt{allocBatch}`$ は、新しい値を 1 つずつ $`\mathtt{alloc}`$ と同じに扱う。$`\mathtt{first}`$ と $`\mathtt{next}`$ では、$`\mathrm{Lw}_k(\underline 0, \underline 0)`$ と系 2 から、帰納法の仮定を使える。次が出る。

```math
\sup_y \bigl( \mathrm{ev}_k(Q'_y, \sigma \frown [\underline 0]) + 1 \bigr) \le \sup_y \omega^{\mathrm{ev}_{k+1}(Q'_y, \sigma' \frown [\underline 0]) + 1} \le \omega^{\sup_y (\mathrm{ev}_{k+1}(Q'_y, \sigma' \frown [\underline 0]) + 1)}
```

$`\square`$

## 6.6 レベル $`V+1`$ の評価

**補題 5.** $`\Gamma \vdash_V Q : d`$ なら、すべての $`\Gamma`$ の評価の列 $`\sigma`$ について $`\mathrm{ev}_{V+1}(Q, \sigma) \le \mathrm{mw}(\sigma) + \omega^{d+1}`$ である。

**証明.** $`Q`$ についての帰納法で示す。$`\mu := \mathrm{mw}(\sigma)`$、$`\beta := \omega^{d+1}`$ とする。

$`\mathtt{call}`$ の場合：規則 (1) から $`\mathrm{rk}(\Gamma(f)) \le V \lt V + 1`$ なので、重みを使う。$`\mathrm{ev}_{V+1} \le \mu + 1 \le \mu + \beta`$ である。

ほかの命令では、$`Q`$ の段数を $`d+1`$ とし、続きと本体の段数が $`d`$ 以下であることを使う。示す上界は $`\mu + \omega^{d+2}`$ である。

$`\mathtt{alloc}`$ の場合：本体の段数は $`e \le d`$、続きの段数は $`d`$ である。$`\mathrm{mw}(\underline 0 \frown \sigma(\vec y)) \le \mu`$ なので、新しい評価の値 $`x`$ の重みは $`\mu + \beta + 1`$ 以下である。よって次のとおりである。

```math
\mathrm{ev}_{V+1} \le (\mu + (\beta + 1)) + \beta + 1 = \mu + (\beta + 1 + \beta + 1) \le \mu + \omega^{d+2}
```

最後の不等号は事実 1 の 2 から出る。

$`\mathtt{allocBatch}`$ の場合：本体の段数 $`e_i`$ は $`g \le d`$ 以下である。新しい値を 1 つ足すごとに、$`\mathrm{mw}`$ は高々 $`\beta + 1`$ だけ増える。よって $`\mathrm{mw}(\sigma^{(n)}) \le \mu + (\beta + 1) \cdot n`$ で、$`\mathrm{ev}_{V+1} \le \mu + ((\beta + 1) \cdot n + \beta + 1)`$ である。事実 1 の 2 から、これは $`\mu + \omega^{d+2}`$ 以下である。

$`\mathtt{first}`$ と $`\mathtt{next}`$ の場合：$`\mathrm{wt}(\underline 0) = 0`$ なので、各 $`y`$ で $`\mathrm{ev}_{V+1}(Q'_y, \sigma \frown [\underline 0]) + 1 \le \mu + \beta + 1 \le \mu + \omega^{d+2}`$ である。$`\square`$

## 6.7 $`c_D`$ の評価

**定理 1.** $`\mathrm{ev}_0(K_0) \lt \tau(V + 3)`$ である。

**証明.** $`K_0 = \langle c_D, [\,] \rangle`$ で、[第 4 章の定義 9](04-calculus.md#44-挑戦者) から $`[\,] \vdash_V c_D : V + 1`$ である。空の評価の列は、$`\mathrm{Lw}_k`$ も「$`k`$ で良い」も満たす。補題 4 を $`k = V, V-1, \ldots, 0`$ の順に使うと、次が出る。

```math
\mathrm{ev}_0(c_D, [\,]) \le \mathrm{tw}_{V+1}(\mathrm{ev}_{V+1}(c_D, [\,]))
```

補題 5 から $`\mathrm{ev}_{V+1}(c_D, [\,]) \le 0 + \omega^{V+2} \lt \omega^\omega = \tau(2)`$ である。事実 1 の 1 から $`\mathrm{tw}_{V+1}`$ は狭義に単調なので、次のとおりである。

```math
\mathrm{ev}_0(K_0) \lt \mathrm{tw}_{V+1}(\tau(2)) = \tau(V + 3)
```

$`\square`$

## 6.8 PrSS の種の下界

**定義 7.** 数列 $`A = (a_0, \ldots, a_{\ell-1})`$ について、$`\mathrm{sh}(A) := (0, a_0 + 1, \ldots, a_{\ell-1} + 1)`$ とする。数列 $`B`$ を $`k`$ 個つないだ数列を $`B^{\frown k}`$ と書く。

**例 3.** $`\mathrm{sh}(()) = (0) = T_0`$、$`\mathrm{sh}(T_m) = T_{m+1}`$、$`\mathrm{sh}((0,0)) = (0,1,1)`$ である。これは定義 7 から手で計算した。

**補題 6（展開の形）.** $`A = (a_0, \ldots, a_c)`$ を長さ $`c + 1`$ の数列とする。

1. $`A[0] = (a_0, \ldots, a_{c-1})`$ である。$`A[0]`$ は $`A[n]`$ の始めの部分である。
2. $`Y`$ が 0 で始まる数列なら、すべての数列 $`X`$ について $`(X \frown Y)[n] = X \frown Y[n]`$ である。
3. 番号 $`c`$ が親を持たないなら、$`\mathrm{sh}(A)[n] = \mathrm{sh}(A[n])^{\frown (n+1)}`$ である。親を持つなら、$`\mathrm{sh}(A)[n] = \mathrm{sh}(A[n])`$ である。
4. 番号 $`c`$ が親 $`b`$ を持つなら、悪い部分 $`B_0`$ について $`A[n+2] = A[n] \frown B_0 \frown B_0`$ で、$`A[n+2]`$ は $`A`$ より長い。
5. $`Y`$ が 0 で始まり、$`Y[n] \ne ()`$ なら、$`Y[n]`$ も 0 で始まる。

**証明.** [第 1 章の定義 3](01-prss.md#11-数列と展開) から確かめる。

1. 親が無ければ定義のとおりである。親 $`b`$ があれば $`A[0] = G\,B_0 = (a_0, \ldots, a_{c-1})`$ で、$`A[n] = G\,B_0 \cdots B_n`$ である。
2. $`Y`$ の項の $`X \frown Y`$ での親を調べる。値が正の項では、$`Y`$ の最初の項 0 が候補なので、最大の候補は $`Y`$ の中にある。値が 0 の項には候補が無い。よって最後の項の親は、$`Y`$ での親を $`X`$ の長さだけずらしたものである。良い部分の前に $`X`$ が付くだけである。
3. $`\mathrm{sh}(A)`$ の最後の番号 $`c + 1`$ の値は $`a_c + 1`$ である。番号 0（値 0）はいつも候補で、番号 $`j + 1`$ が候補であることは $`a_j \lt a_c`$ と同値である。よって親は、$`c`$ が親 $`b`$ を持てば $`b + 1`$、持たなければ 0 である。親が 0 なら、良い部分は $`()`$、悪い部分は $`\mathrm{sh}((a_0, \ldots, a_{c-1})) = \mathrm{sh}(A[n])`$ である。親が $`b + 1`$ なら、良い部分と悪い部分は $`A`$ のものに $`\mathrm{sh}`$ を施したものである。
4. $`A[n+2] = G\,B_0^{\frown (n+3)}`$ である。長さは $`b + (n+3)(c-b) \ge c + 2(c - b) \ge c + 2`$ である。
5. 1 から $`Y[0] = (a_0, \ldots, a_{c-1})`$ は $`Y[n]`$ の始めの部分である。$`c \ge 1`$ ならこれは 0 で始まる。$`c = 0`$ なら $`Y = (0)`$ で $`Y[n] = ()`$ である。$`\square`$

**補題 7.** $`A \in \mathcal G`$ とする。

1. $`A[n] \ne A`$ なら $`A[n] \lt A`$ で、$`\mathrm{ord}(A[n]) \lt \mathrm{ord}(A)`$ である。どの $`n`$ でも $`\mathrm{ord}(A[n]) \le \mathrm{ord}(A)`$ である。
2. $`A`$ の始めの部分は $`\mathcal G`$ に入る。真の始めの部分 $`X`$ は $`X \lt A`$ を満たす。
3. $`\beta \lt \mathrm{ord}(A)`$ なら、$`A[n] \ne A`$ かつ $`\beta \le \mathrm{ord}(A[n])`$ を満たす $`n`$ がある。
4. $`\mathrm{ord}(()) = 0`$ である。$`A \ne ()`$ なら $`\mathrm{ord}(A) \ge 1`$ である。

**証明.** 1 は定義から出る。2 は補題 6 の 1 を繰り返す。3：$`\mathrm{ord}(A)`$ は $`A`$ より下の始切片の順序型なので、$`\beta = \mathrm{ord}(Z)`$ を満たす $`Z \lt A`$ がある。$`A`$ から $`Z`$ への 1 歩の展開の列の最初の 1 歩を $`A \to A[n]`$ とすると、$`Z = A[n]`$ か $`Z \lt A[n]`$ である。4：$`()[n] = ()`$ なので $`()`$ より下に元は無い。$`A \ne ()`$ なら 2 から $`() \lt A`$ である。$`\square`$

**補題 8（つなぎ）.** $`Y \in \mathcal G`$ は 0 で始まり、$`X \frown Y \in \mathcal G`$ とする。このとき $`\mathrm{ord}(X) + \mathrm{ord}(Y) \le \mathrm{ord}(X \frown Y)`$ である。$`X`$ は補題 7 の 2 から $`\mathcal G`$ に入るので、$`\mathrm{ord}(X)`$ は定まる。

**証明.** $`Y`$ についての $`\lt`$ に沿った帰納法で示す。$`\mathrm{ord}(Y) = 0`$ なら補題 7 の 2 から出る。そうでないとき、すべての $`\beta \lt \mathrm{ord}(Y)`$ について $`\mathrm{ord}(X) + \beta \lt \mathrm{ord}(X \frown Y)`$ を示せばよい。補題 7 の 3 の $`n`$ をとる。補題 6 の 2 から $`(X \frown Y)[n] = X \frown Y[n] \ne X \frown Y`$ である。

- $`Y[n] = ()`$ なら $`\beta \le \mathrm{ord}(()) = 0`$ で、$`\mathrm{ord}(X) = \mathrm{ord}((X \frown Y)[n]) \lt \mathrm{ord}(X \frown Y)`$ である。
- そうでなければ $`Y[n]`$ は 0 で始まる（補題 6 の 5）。帰納法の仮定から $`\mathrm{ord}(X) + \beta \le \mathrm{ord}(X) + \mathrm{ord}(Y[n]) \le \mathrm{ord}(X \frown Y[n]) \lt \mathrm{ord}(X \frown Y)`$ である。$`\square`$

**系 3.** $`Z \in \mathcal G`$ が 0 で始まり、$`Z^{\frown k} \in \mathcal G`$（$`k \ge 1`$）なら、$`\mathrm{ord}(Z) \cdot k \le \mathrm{ord}(Z^{\frown k})`$ である。

**証明.** $`k`$ についての帰納法で、補題 8 を $`X = Z^{\frown (k-1)}`$、$`Y = Z`$ に使う。$`Z^{\frown (k-1)}`$ は補題 7 の 2 から $`\mathcal G`$ に入る。$`\square`$

**補題 9.** $`A \in \mathcal G`$ かつ $`\mathrm{sh}(A) \in \mathcal G`$ なら、$`\omega^{\mathrm{ord}(A)} \le \mathrm{ord}(\mathrm{sh}(A))`$ である。

**証明.** $`A`$ についての $`\lt`$ に沿った帰納法で示す。事実 1 の 4 から、$`\mathrm{ord}(\mathrm{sh}(A)) \ge 1`$（補題 7 の 4）と、すべての $`\beta \lt \mathrm{ord}(A)`$ と自然数 $`m`$ について $`\omega^\beta \cdot m \le \mathrm{ord}(\mathrm{sh}(A))`$ を示せばよい。補題 7 の 3 の $`n`$ をとる。$`A[n] \ne A`$ なので $`A \ne ()`$ である。$`A`$ の最後の番号を $`c`$ とする。

$`c`$ が親を持たない場合：どの $`n'`$ でも $`A[n'] = A' := (a_0, \ldots, a_{c-1})`$ である。補題 6 の 3 から $`\mathrm{sh}(A)[0] = \mathrm{sh}(A')`$ と $`\mathrm{sh}(A)[m] = \mathrm{sh}(A')^{\frown (m+1)}`$ は $`\mathcal G`$ に入る。帰納法の仮定、系 3、補題 7 の 1 から次のとおりである。

```math
\omega^\beta \cdot m \le \omega^{\mathrm{ord}(A')} \cdot (m + 1) \le \mathrm{ord}(\mathrm{sh}(A')) \cdot (m + 1) \le \mathrm{ord}(\mathrm{sh}(A)[m]) \le \mathrm{ord}(\mathrm{sh}(A))
```

$`c`$ が親を持つ場合：補題 6 の 4 から $`A[n+2]`$ は $`A`$ より長いので $`A[n+2] \ne A`$ である。$`A[n]`$ は $`A[n+2]`$ の真の始めの部分なので $`A[n] \lt A[n+2]`$ である。補題 6 の 3 から $`\mathrm{sh}(A[n+2]) = \mathrm{sh}(A)[n+2] \in \mathcal G`$ である。帰納法の仮定と事実 1 から次のとおりである。

```math
\omega^\beta \cdot m \le \omega^{\mathrm{ord}(A[n])} \cdot \omega \le \omega^{\mathrm{ord}(A[n+2])} \le \mathrm{ord}(\mathrm{sh}(A[n+2])) = \mathrm{ord}(\mathrm{sh}(A)[n+2]) \le \mathrm{ord}(\mathrm{sh}(A))
```

$`\square`$

**定理 2.** すべての $`h`$ について $`\tau(h) \le \mathrm{ord}(T_h)`$ である。

**証明.** $`h`$ についての帰納法で示す。$`T_0 = (0) \ne ()`$ なので $`\mathrm{ord}(T_0) \ge 1 = \tau(0)`$ である。$`\mathrm{sh}(T_h) = T_{h+1}`$ なので、補題 9 から $`\mathrm{ord}(T_{h+1}) \ge \omega^{\mathrm{ord}(T_h)} \ge \omega^{\tau(h)} = \tau(h+1)`$ である。$`\square`$

この章は下界だけを示す。$`\mathrm{ord}(T_h) = \tau(h)`$ が成り立つかどうかは、ここでは扱わない。

## 6.9 命題 1

**定理 3.** すべての提示 $`\varphi`$ と、$`\mathrm{Min}(\varphi)`$ の PA からのすべての導出 $`D`$ について、$`c_D`$ は $`h := V + 3`$ で命題 1 を満たす。

**証明.** 系 1 から、実行を 1 歩ずつのばす無限の列は無い。系 1、定理 1、定理 2 から次が成り立つ。

```math
\mathrm{ht}(\rho_0) \le \mathrm{ev}_0(K_0) \lt \tau(V + 3) \le \mathrm{ord}(T_{V+3})
```

[第 5 章の性質 1](05-machine.md#52-1-歩の降下) の 2 ⇒ 1 から、命題 1 が成り立つ。$`\square`$

**系 4.** [第 3 章の定理 2](03-main.md#33-prss-の下界の形) は、$`h := V + 3`$ として成り立つ。

**証明.** 定理 3 から、$`c_D`$ は $`h = V + 3`$ で命題 1 を満たす。[第 5 章の定理 1](05-machine.md#53-順位と埋め込み) から、第 3 章の定理 2 の単射 $`f`$ がある。$`\square`$

## このリポジトリでの使われ方

| 場所 | 使う結果 |
|---|---|
| [3 主定理と証明の形](03-main.md) の定理 1、定理 2、3.4 節 | 定理 3、系 4 |
| [5 実行と埋め込み](05-machine.md) の 5.2 節、5.4 節 | 定理 3（命題 1 が $`h = V + 3`$ で成り立つ） |
| [README](../README-ja.md) の「この資料が示すこと」、「証明の形」 | 定理 3、系 4 |
