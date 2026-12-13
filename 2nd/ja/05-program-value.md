段階2d（[プログラム](#program)と[値](#value)）：

記法：

- 有限列を $`[t_0, \ldots, t_{m-1}]`$ と書く。列 $`\Gamma`$ の後ろに列 $`\Delta`$ をつないだ列を $`\Gamma \frown \Delta`$ と書く。
- [type](04-type-row.md#type) の有限列を type 列と呼ぶ。type 列 $`\Gamma`$ の $`i`$ 番目（$`0`$ から数える）の成分を $`\Gamma(i)`$ と書き、$`i`$ を $`\Gamma`$ の位置と呼ぶ。位置の列 $`\vec{j} = [j_0, \ldots, j_{m-1}]`$ について、$`\Gamma(\vec{j}) := [\Gamma(j_0), \ldots, \Gamma(j_{m-1})]`$ とする。
- 自然数 $`V`$ を1つ固定し、row の上限と呼ぶ。$`V`$ は段階2f で $`D`$ から決める。

<a id="program"></a>定義（プログラム）：type 列 $`\Gamma`$ と自然数 $`d`$ について、プログラムの集合 $`\mathrm{Prog}(\Gamma, d)`$ を、次の規則1、2で同時に定める。プログラムは、この規則で作れるものだけである。$`\pi \in \mathrm{Prog}(\Gamma, d)`$ を「$`\pi`$ は type 列 $`\Gamma`$、段数 $`d`$ のプログラムである」と読む。各規則では、横線の上がすべて成り立つとき、横線の下が成り立つ。

<a id="instruction"></a>構文：$`\mathtt{call}`$ と $`\mathtt{alloc}`$ は、互いに異なる記号である。プログラムは、最初の成分がこの記号である組である（[質問](02-machine.md#question) $`\mathrm{next}(x) = (\mathrm{next}, x)`$ と同じ作り方）。プログラムの最初の成分を命令と呼ぶ。

- $`\mathtt{call}\ i\ p\ \vec{j}`$ は、4つの成分の組 $`(\mathtt{call}, i, p, \vec{j})`$ の略記である。
- $`\mathtt{alloc}\ t\ \vec{j}\ e\ (\pi_p)_{p \in \mathrm{Par}(t)}\ \pi'`$ は、6つの成分の組 $`(\mathtt{alloc}, t, \vec{j}, e, (\pi_p)_{p \in \mathrm{Par}(t)}, \pi')`$ の略記である。

$`\mathtt{call}\ i\ p\ \vec{j}`$ の成分：

| 成分 | 何であるか | 意味 |
|---|---|---|
| $`i`$ | 自然数（位置） | [呼び出す](#call-def)値の位置 |
| $`p`$ | [パラメータ](04-type-row.md#type) | 呼び出すときに渡すパラメータ |
| $`\vec{j}`$ | 位置の列 | 引数として渡す値の位置 |

$`\mathtt{alloc}\ t\ \vec{j}\ e\ (\pi_p)_{p \in \mathrm{Par}(t)}\ \pi'`$ の成分：

| 成分 | 何であるか | 意味 |
|---|---|---|
| $`t`$ | type | 作る値の type |
| $`\vec{j}`$ | 位置の列 | 新しい値が取り込む値の位置 |
| $`e`$ | 自然数 | プログラム $`\pi_p`$ の段数 |
| $`(\pi_p)_{p \in \mathrm{Par}(t)}`$ | プログラムの族 | 新しい値がパラメータ $`p`$ で呼び出されたときに実行するプログラム |
| $`\pi'`$ | プログラム | 続きのプログラム |

例えば $`\mathtt{call}\ 1\ \bullet\ [0]`$ は組 $`(\mathtt{call}, 1, \bullet, [0])`$ で、「位置 $`1`$ の値を、パラメータ $`\bullet`$ と位置 $`0`$ の値を渡して呼び出す」ことを表す。

規則1（$`\mathtt{call}`$）：$`d`$ は任意の自然数である。

```math
\dfrac{\Gamma(i) = t \qquad \mathrm{row}(t) \le V \qquad p \in \mathrm{Par}(t) \qquad \Gamma(\vec{j}) = \mathrm{args}(t, p)}{\mathtt{call}\ i\ p\ \vec{j} \in \mathrm{Prog}(\Gamma, d)}
```

規則2（$`\mathtt{alloc}`$）：$`t`$ は $`\llcorner n \in Y \lrcorner`$ の形でない type である。

```math
\dfrac{\mathrm{row}(t) \le V \qquad e \le d \qquad \pi_p \in \mathrm{Prog}(\mathrm{args}(t, p) \frown \Gamma(\vec{j}),\ e) \ \ (p \in \mathrm{Par}(t)) \qquad \pi' \in \mathrm{Prog}(\Gamma \frown [t],\ d)}{\mathtt{alloc}\ t\ \vec{j}\ e\ (\pi_p)_{p \in \mathrm{Par}(t)}\ \pi' \in \mathrm{Prog}(\Gamma, d + 1)}
```

- 規則1のプログラムは、「位置 $`i`$ の値を、パラメータ $`p`$ と、位置 $`\vec{j}`$ の値を渡して呼び出す」ことを表す。規則1には、続きのプログラムがない。
- 規則2のプログラムは、「type $`t`$ の新しい値を作って列の最後に置き、$`\pi'`$ に進む」ことを表す。新しい値は、位置 $`\vec{j}`$ の値を取り込む。新しい値がパラメータ $`p`$ で呼び出されると、$`\pi_p`$ を実行する。
- $`\mathrm{Par}(t)`$ が無限集合のとき、$`(\pi_p)_{p \in \mathrm{Par}(t)}`$ は無限個のプログラムの族である。プログラムは数学的な対象で、有限の文字列とは限らない。
- 命令は全部で8種類ある。ここでは $`\mathtt{call}`$ と $`\mathtt{alloc}`$ だけを定める。残りの6種類（$`\mathtt{allocBatch}`$、$`\mathtt{fresh}`$、$`\mathtt{pack}`$、$`\mathtt{unpack}`$、$`\mathtt{first}`$、$`\mathtt{next}`$）は、使う場所の段階2e と段階2f で規則を足す。
- 段数 $`d`$ と条件 $`e \le d`$ は段階3で使う。

<a id="ex9"></a>例9（$`\mathsf{P}`$ の type の値を作って呼び出す）：[例6](04-type-row.md#ex6)の[葉](03-z2-proof.md#proof) A3 の[論理式](03-z2-proof.md#formula) $`\chi \to (\theta \to \chi)`$（$`\chi = 0 \in X`$、$`\theta = \chi \to \chi`$）から作った type の値を作り、それを呼び出す。$`Y`$ を $`\mathbb{N}`$ の部分集合とし、次の type を考える。

```math
t_0 := \llcorner 0 \in Y \lrcorner, \qquad t_1 := \llcorner \mathsf{P}(t_0, t_0) \lrcorner, \qquad t_2 := \llcorner \mathsf{P}(t_1, t_0) \lrcorner, \qquad t_3 := \llcorner \mathsf{P}(t_0, t_2) \lrcorner
```

$`t_0, t_1, t_2, t_3`$ は、$`\chi`$、$`\theta`$、$`\theta \to \chi`$、$`\chi \to (\theta \to \chi)`$ から[例6](04-type-row.md#ex6)の規則で作った type で、[row](04-type-row.md#type) は $`0, 2, 3, 5`$ である（[例6](04-type-row.md#ex6)の表と同じ）。$`V \ge 5`$ とする。表から次が成り立つ。

```math
\mathrm{args}(t_3, \bullet) = [t_0, \llcorner \mathsf{K}\, t_2 \lrcorner], \qquad \mathrm{args}(t_2, \bullet) = [t_1, \llcorner \mathsf{K}\, t_0 \lrcorner], \qquad \mathrm{args}(\llcorner \mathsf{K}\, u \lrcorner, \bullet) = [u]
```

プログラム：次の2つを考える。

```math
\rho_\bullet := \mathtt{call}\ 1\ \bullet\ [2], \qquad \pi_\bullet := \mathtt{alloc}\ t_2\ [0]\ 0\ (\rho_\bullet)\ (\mathtt{call}\ 1\ \bullet\ [2])
```

- $`\rho_\bullet \in \mathrm{Prog}([t_1, \llcorner \mathsf{K}\, t_0 \lrcorner, t_0], 0)`$：規則1で、位置 $`1`$ の type は $`\llcorner \mathsf{K}\, t_0 \lrcorner`$、その row は $`1 \le V`$、$`\Gamma([2]) = [t_0] = \mathrm{args}(\llcorner \mathsf{K}\, t_0 \lrcorner, \bullet)`$ である。
- $`\mathtt{call}\ 1\ \bullet\ [2] \in \mathrm{Prog}([t_0, \llcorner \mathsf{K}\, t_2 \lrcorner, t_2], 0)`$：規則1で、位置 $`1`$ の type は $`\llcorner \mathsf{K}\, t_2 \lrcorner`$、その row は $`4 \le V`$、$`\Gamma([2]) = [t_2] = \mathrm{args}(\llcorner \mathsf{K}\, t_2 \lrcorner, \bullet)`$ である。
- $`\pi_\bullet \in \mathrm{Prog}([t_0, \llcorner \mathsf{K}\, t_2 \lrcorner], 1)`$：規則2で、$`t = t_2`$、$`\vec{j} = [0]`$、$`e = 0`$、$`d = 0`$ とする。$`\mathrm{args}(t_2, \bullet) \frown \Gamma([0]) = [t_1, \llcorner \mathsf{K}\, t_0 \lrcorner, t_0]`$ なので、上の2つから横線の上が成り立つ。

$`\pi_\bullet`$ は、位置 $`0`$ の値を取り込んだ $`t_2`$ の新しい値を作り、それを位置 $`1`$ の値に渡す。新しい値の[本体](#value) $`\rho_\bullet`$ は、受け取った位置 $`1`$ の値に、取り込んだ位置 $`2`$ の値を渡す。

実行：ここでは、下の[定義（値）](#value)と[定義（局面と1歩）](#configuration)で定める値、局面、1歩を先に使う。$`\mathit{a3} := ([\,], [\,], 1, (\pi_\bullet))`$ は $`t_3`$ の値である。$`z`$ を $`t_0`$ の値、$`\kappa = (\Delta', \vec{w}', e', (\pi'_\bullet))`$ を $`t_2`$ の[継続](#continuation)とする。$`\mathit{a3}`$ を $`z`$ と $`\kappa`$ で呼び出すと、次のように進む。1つ目の局面の type 列は $`[t_3, t_0, \llcorner \mathsf{K}\, t_2 \lrcorner]`$ で、$`\mathrm{row}(t_3) = 5 \le V`$、$`\Gamma([1, 2]) = \mathrm{args}(t_3, \bullet)`$ である。

```math
\langle \mathtt{call}\ 0\ \bullet\ [1, 2],\ [\mathit{a3}, z, \kappa] \rangle \to \langle \pi_\bullet,\ [z, \kappa] \rangle \to \langle \mathtt{call}\ 1\ \bullet\ [2],\ [z, \kappa, \mathit{const}_z] \rangle \to \langle \pi'_\bullet,\ [\mathit{const}_z] \frown \vec{w}' \rangle
```

| 1歩 | 命令 | すること | 1歩の前の値の列 | 1歩の後の値の列 |
|---|---|---|---|---|
| 1歩目 | $`\mathtt{call}\ 0\ \bullet\ [1, 2]`$ | 位置 $`0`$ の $`\mathit{a3}`$ を呼び出し、その本体 $`\pi_\bullet`$ に移る。$`\mathit{a3}`$ は値を取り込んでいないので、新しい列は渡した $`[z, \kappa]`$ だけである | $`[\mathit{a3}, z, \kappa]`$ | $`[z, \kappa]`$ |
| 2歩目 | $`\mathtt{alloc}\ t_2\ [0]\ 0\ (\rho_\bullet)\ \cdots`$ | 位置 $`0`$ の $`z`$ を取り込んだ $`t_2`$ の値 $`\mathit{const}_z := ([t_0], [z], 0, (\rho_\bullet))`$ を作り、列の最後に置く | $`[z, \kappa]`$ | $`[z, \kappa, \mathit{const}_z]`$ |
| 3歩目 | $`\mathtt{call}\ 1\ \bullet\ [2]`$ | 位置 $`1`$ の $`\kappa`$ を呼び出し、位置 $`2`$ の $`\mathit{const}_z`$ を渡す。$`\kappa`$ の本体 $`\pi'_\bullet`$ に移る | $`[z, \kappa, \mathit{const}_z]`$ | $`[\mathit{const}_z] \frown \vec{w}'`$ |

後で $`\mathit{const}_z`$ を、$`t_1`$ の値 $`y`$ と $`t_0`$ の継続 $`\kappa'' = (\Delta'', \vec{w}'', e'', (\pi''_\bullet))`$ で呼び出すと、次のように進む。

```math
\langle \mathtt{call}\ 0\ \bullet\ [1, 2],\ [\mathit{const}_z, y, \kappa''] \rangle \to \langle \rho_\bullet,\ [y, \kappa'', z] \rangle \to \langle \pi''_\bullet,\ [z] \frown \vec{w}'' \rangle
```

$`y`$ は使われず、$`\mathit{const}_z`$ が取り込んだ $`z`$ が $`\kappa''`$ に渡る。つまり $`\mathit{a3}`$ は、$`\chi`$ の値 $`z`$ を受け取ると、$`\theta`$ の値を使わずに $`z`$ を渡す $`\theta \to \chi`$ の値 $`\mathit{const}_z`$ を作る。JavaScript で書くと次の1行である。これは上の定義から手で確かめた。

```js
const a3 = (z, k) => k((y, k2) => k2(z));
```

<a id="value"></a>定義（値）：type $`s`$ の値とは、次の条件を満たす組 $`(\Delta, \vec{w}, e, (\pi_p)_{p \in \mathrm{Par}(s)})`$ である。値は、この条件で作れるものだけである。

- $`\Delta`$ は type 列で、$`\vec{w} = [w_0, \ldots, w_{m-1}]`$ は、各 $`w_i`$ が $`\Delta(i)`$ の値である列である。$`\vec{w}`$ を取り込んだ値と呼ぶ。
- $`e`$ は自然数で、保存した段数と呼ぶ。
- 各 $`p \in \mathrm{Par}(s)`$ について、$`\pi_p \in \mathrm{Prog}(\mathrm{args}(s, p) \frown \Delta, e)`$ である。$`\pi_p`$ を本体と呼ぶ。

<a id="continuation"></a>type $`\llcorner \mathsf{K}\, u \lrcorner`$ の値を、$`u`$ の継続と呼ぶ。type $`\llcorner n \in Y \lrcorner`$ では $`\mathrm{Par} = \emptyset`$ なので、本体の族は空である。よって $`\mathbf{0} := ([\,], [\,], 0, ())`$ は、$`n \notin Y`$ のときも $`\llcorner n \in Y \lrcorner`$ の値である。そのため $`\mathtt{alloc}`$ では $`\llcorner n \in Y \lrcorner`$ の値を作れないようにしてある。$`\llcorner n \in Y \lrcorner`$ の値は、段階2e と段階2f で定める命令だけが作る。

<a id="configuration"></a>定義（局面と1歩）：局面とは組 $`\langle \pi, \varepsilon \rangle`$ で、ある type 列 $`\Gamma`$ と自然数 $`d`$ について $`\pi \in \mathrm{Prog}(\Gamma, d)`$ であり、$`\varepsilon = [\varepsilon_0, \ldots, \varepsilon_{m-1}]`$ は、各 $`\varepsilon_i`$ が $`\Gamma(i)`$ の値である列であるものである。$`\Gamma`$ を局面の type 列と呼ぶ。位置の列 $`\vec{j}`$ について $`\varepsilon(\vec{j}) := [\varepsilon_{j_0}, \ldots, \varepsilon_{j_{m-1}}]`$ とする。局面の間の関係 $`\to`$（1歩）を、命令ごとに次で定める。

```math
\begin{aligned}
\langle \mathtt{call}\ i\ p\ \vec{j},\ \varepsilon \rangle &\to \langle \pi_p,\ \varepsilon(\vec{j}) \frown \vec{w} \rangle && (\varepsilon_i = (\Delta, \vec{w}, e, (\pi_q)_{q})), \cr
\langle \mathtt{alloc}\ t\ \vec{j}\ e\ (\pi_p)_{p}\ \pi',\ \varepsilon \rangle &\to \langle \pi',\ \varepsilon \frown [(\Gamma(\vec{j}), \varepsilon(\vec{j}), e, (\pi_p)_{p})] \rangle && (\Gamma \text{ は局面の type 列}).
\end{aligned}
```

<a id="call-def"></a>$`\mathtt{call}`$ の1歩を、値 $`\varepsilon_i`$ を呼び出すという。

図（$`\mathtt{call}`$ と $`\mathtt{alloc}`$ の役割）：

![call と alloc の役割](05-call-alloc.svg)

- 局面は、プログラム $`\pi`$ と値の列 $`\varepsilon`$ の組である。$`\pi`$ の最初の成分が、次に実行する命令である。命令は、値を $`\varepsilon`$ の中の位置で指す。
- $`\mathtt{alloc}`$ は値を作る命令である。1歩で、新しい値を $`\varepsilon`$ の最後に置き、続きのプログラム $`\pi'`$ に進む。前の値はすべて残る。新しい値は、位置 $`\vec{j}`$ の値を取り込み、本体 $`\pi_p`$ を持つ。
- $`\mathtt{call}`$ は値を使う命令である。1歩で、位置 $`i`$ の値 $`\varepsilon_i`$ の本体 $`\pi_p`$ に移る。新しい値の列は、渡した値 $`\varepsilon(\vec{j})`$ の後ろに、$`\varepsilon_i`$ が取り込んだ値 $`\vec{w}`$ をつないだ列である。渡さなかった値と、呼び出す前のプログラムは残らない。

例10（$`\mathtt{call}`$ と $`\mathtt{alloc}`$ が続く実行）：値の中身は書かずに、局面の進み方だけを見る。次の略記を使う。

- $`\mathtt{alloc}\ \vec{j}`$ は、位置 $`\vec{j}`$ の値を取り込む $`\mathtt{alloc}`$ 命令を表す。$`t`$、$`e`$、本体は省く。続きのプログラムの命令は、図の次の局面に書く。
- 値を $`v_1, v_2, \ldots`$ と書く。図の「列 0:v₁ 1:v₂」は、値の列の位置 $`0`$ が $`v_1`$、位置 $`1`$ が $`v_2`$ であることを表す。

最初の値の列を $`[v_1, v_2]`$ とする。最初のプログラムは、$`\mathtt{alloc}\ [1]`$、$`\mathtt{alloc}\ [0, 2]`$、$`\mathtt{call}\ 3\ \bullet\ [1]`$ をこの順に続けたものである（各 $`\mathtt{alloc}`$ の続きのプログラムが、次の命令から始まる）。2つの $`\mathtt{alloc}`$ が作る値を $`v_3, v_4`$ とする。$`v_3`$ の本体は $`\mathtt{call}\ 0\ \bullet\ [1]`$ である。$`v_4`$ の本体は、$`\mathtt{alloc}\ [0]`$、$`\mathtt{call}\ 2\ \bullet\ [3]`$ をこの順に続けたものである。$`v_4`$ の本体の $`\mathtt{alloc}`$ が作る値を $`v_5`$ とする。

```mermaid
flowchart TB
  K0["局面0<br/>命令 alloc [1]<br/>列 0:v₁ 1:v₂"]
  K1["局面1<br/>命令 alloc [0, 2]<br/>列 0:v₁ 1:v₂ 2:v₃"]
  K2["局面2<br/>命令 call 3 • [1]<br/>列 0:v₁ 1:v₂ 2:v₃ 3:v₄"]
  K3["局面3: v₄ の本体<br/>命令 alloc [0]<br/>列 0:v₂ 1:v₁ 2:v₃"]
  K4["局面4: v₄ の本体の続き<br/>命令 call 2 • [3]<br/>列 0:v₂ 1:v₁ 2:v₃ 3:v₅"]
  K5["局面5: v₃ の本体<br/>命令 call 0 • [1]<br/>列 0:v₅ 1:v₂"]
  K6["局面6: v₅ の本体<br/>列 0:v₂ 1:v₂"]
  K0 -->|"alloc: v₂ を取り込んだ v₃ を作る"| K1
  K1 -->|"alloc: v₁, v₃ を取り込んだ v₄ を作る"| K2
  K2 -->|"call: v₄ を呼び出し v₂ を渡す"| K3
  K3 -->|"alloc: v₂ を取り込んだ v₅ を作る"| K4
  K4 -->|"call: v₃ を呼び出し v₅ を渡す"| K5
  K5 -->|"call: v₅ を呼び出し v₂ を渡す"| K6
  V3["値 v₃<br/>取り込んだ値 v₂<br/>本体 call 0 • [1]"]
  V4["値 v₄<br/>取り込んだ値 v₁, v₃<br/>本体 alloc [0] → call 2 • [3]"]
  V5["値 v₅<br/>取り込んだ値 v₂<br/>本体 省略"]
  K0 -.->|作る| V3
  K1 -.->|作る| V4
  K3 -.->|作る| V5
```

| 1歩 | 命令 | 値の列の変化 |
|---|---|---|
| 局面0→1 | $`\mathtt{alloc}\ [1]`$ | 最後に $`v_3`$ を足す。$`v_3`$ は位置 $`1`$ の $`v_2`$ を取り込む |
| 局面1→2 | $`\mathtt{alloc}\ [0, 2]`$ | 最後に $`v_4`$ を足す。$`v_4`$ は位置 $`0, 2`$ の $`v_1, v_3`$ を取り込む |
| 局面2→3 | $`\mathtt{call}\ 3\ \bullet\ [1]`$ | 位置 $`3`$ の $`v_4`$ を呼び出し、$`v_4`$ の本体に移る。新しい列は、渡した $`[v_2]`$ の後ろに $`v_4`$ が取り込んだ $`[v_1, v_3]`$ をつないだ $`[v_2, v_1, v_3]`$ |
| 局面3→4 | $`\mathtt{alloc}\ [0]`$ | 最後に $`v_5`$ を足す。$`v_5`$ は位置 $`0`$ の $`v_2`$ を取り込む |
| 局面4→5 | $`\mathtt{call}\ 2\ \bullet\ [3]`$ | 位置 $`2`$ の $`v_3`$ を呼び出し、$`v_3`$ の本体に移る。新しい列は $`[v_5] \frown [v_2] = [v_5, v_2]`$ |
| 局面5→6 | $`\mathtt{call}\ 0\ \bullet\ [1]`$ | 位置 $`0`$ の $`v_5`$ を呼び出し、$`v_5`$ の本体に移る。新しい列は $`[v_2] \frown [v_2] = [v_2, v_2]`$ |

$`\mathtt{alloc}`$ の1歩では、前の値はすべて残る。$`\mathtt{call}`$ の1歩では、値の列は、渡した値と、呼び出した値が取り込んだ値だけになる。例えば局面4の $`v_1`$ は、局面5には残らない。

性質（1歩の後も局面）：$`\langle \pi, \varepsilon \rangle`$ が局面で $`\langle \pi, \varepsilon \rangle \to \langle \pi', \varepsilon' \rangle`$ なら、$`\langle \pi', \varepsilon' \rangle`$ も局面である。

証明：

- $`\mathtt{call}`$：$`\varepsilon_i`$ は $`t = \Gamma(i)`$ の値なので、$`\pi_p \in \mathrm{Prog}(\mathrm{args}(t, p) \frown \Delta, e)`$。$`\varepsilon(\vec{j}) \frown \vec{w}`$ の各成分は、$`\Gamma(\vec{j}) \frown \Delta = \mathrm{args}(t, p) \frown \Delta`$ の同じ位置の type の値である。
- $`\mathtt{alloc}`$：規則2の横線の上の条件から、新しい組は $`t`$ の値である。$`\pi' \in \mathrm{Prog}(\Gamma \frown [t], d)`$ で、$`\varepsilon \frown [\cdots]`$ の各成分は $`\Gamma \frown [t]`$ の同じ位置の type の値である。

性質（呼び出した側は残らない）：$`\mathtt{call}`$ の1歩の後の局面のプログラムは、呼び出した値の本体 $`\pi_p`$ である。規則1には続きのプログラムがないので、呼び出す前のプログラムの続きはどこにも残らない。$`\varepsilon`$ のうち、$`\vec{j}`$ で渡さなかった値も残らない。

よって、値は結果を呼び出した側に返さない。結果は、引数として受け取った継続を呼び出して渡す。例えば type $`\llcorner \mathsf{P}(s, u) \lrcorner`$ の値は、$`[s, \llcorner \mathsf{K}\, u \lrcorner]`$ の値を引数として受け取る。結果の $`u`$ の値 $`v`$ は、受け取った $`u`$ の継続をパラメータ $`\bullet`$ と引数 $`[v]`$ で呼び出して渡す（$`\mathrm{args}(\llcorner \mathsf{K}\, u \lrcorner, \bullet) = [u]`$）。これが、$`\mathsf{P}`$ の引数に $`\llcorner \mathsf{K}\, u \lrcorner`$ がある理由である。

性質（$`\mathtt{call}`$ までの $`\mathtt{alloc}`$ の数）：$`\pi \in \mathrm{Prog}(\Gamma, d)`$ とする。局面 $`\langle \pi, \varepsilon \rangle`$ からの1歩の列で、最初の $`\mathtt{call}`$ の1歩より前の $`\mathtt{alloc}`$ の1歩は、高々 $`d`$ 個である。

証明：規則2で、$`\mathtt{alloc}`$ の段数 $`d + 1`$ に対して、続きの $`\pi'`$ の段数は $`d`$ である。段数は自然数なので、$`\mathtt{alloc}`$ は高々 $`d`$ 回続く。

例11（恒等の値）：[例8](04-type-row.md#ex8)の type $`t := \llcorner \mathsf{P}(0 \in Y, 0 \in Y) \lrcorner`$ について、$`\mathrm{Par}(t) = \lbrace \bullet \rbrace`$、$`\mathrm{args}(t, \bullet) = [\llcorner 0 \in Y \lrcorner, \llcorner \mathsf{K}\,(0 \in Y) \lrcorner]`$ である。$`V \ge 2`$ とし、次の組を考える。

```math
\mathit{id} := ([\,], [\,], 0, (\pi_\bullet)), \qquad \pi_\bullet := \mathtt{call}\ 1\ \bullet\ [0]
```

$`\Gamma := \mathrm{args}(t, \bullet) \frown [\,]`$、$`u := \llcorner \mathsf{K}\,(0 \in Y) \lrcorner`$ とすると、次が成り立つ。

```math
\Gamma(1) = u, \qquad \mathrm{row}(u) = 1 \le V, \qquad \bullet \in \mathrm{Par}(u), \qquad \Gamma([0]) = [\llcorner 0 \in Y \lrcorner] = \mathrm{args}(u, \bullet)
```

よって規則1から $`\pi_\bullet \in \mathrm{Prog}(\Gamma, 0)`$ であり、$`\mathit{id}`$ は $`t`$ の値である。

$`\mathit{id}`$ は $`\mathtt{alloc}`$ で作れる。type 列 $`\Gamma''`$、自然数 $`d`$、$`\pi' \in \mathrm{Prog}(\Gamma'' \frown [t], d)`$ について、$`\mathtt{alloc}\ t\ [\,]\ 0\ (\pi_\bullet)\ \pi' \in \mathrm{Prog}(\Gamma'', d + 1)`$ である（規則2で、$`\mathrm{args}(t, \bullet) \frown \Gamma''([\,]) = \Gamma`$、$`0 \le d`$）。各 $`\varepsilon_i`$ が $`\Gamma''(i)`$ の値である列 $`\varepsilon`$ について、次の1歩がある。取り込む値はなく、作られる値は $`([\,], [\,], 0, (\pi_\bullet)) = \mathit{id}`$ である。

```math
\langle \mathtt{alloc}\ t\ [\,]\ 0\ (\pi_\bullet)\ \pi',\ \varepsilon \rangle \to \langle \pi',\ \varepsilon \frown [\mathit{id}] \rangle
```

$`z`$ を $`\llcorner 0 \in Y \lrcorner`$ の値、$`\kappa = (\Delta', \vec{w}', e', (\pi'_\bullet))`$ を $`\llcorner 0 \in Y \lrcorner`$ の継続とする。$`\mathit{id}`$ を $`z`$ と $`\kappa`$ で呼び出すと、次のように進む。

```math
\langle \mathtt{call}\ 0\ \bullet\ [1, 2],\ [\mathit{id}, z, \kappa] \rangle \to \langle \mathtt{call}\ 1\ \bullet\ [0],\ [z, \kappa] \rangle \to \langle \pi'_\bullet,\ [z] \frown \vec{w}' \rangle
```

1つ目の局面の type 列は $`[t, \llcorner 0 \in Y \lrcorner, u]`$ で、$`\mathrm{row}(t) = 2 \le V`$ である。つまり $`\mathit{id}`$ は、受け取った $`z`$ をそのまま $`\kappa`$ に渡す。$`\eta(X) = Y`$ のとき $`t = [\![0 \in X \to 0 \in X]\!]`$（[例8](04-type-row.md#ex8)）なので、$`\mathit{id}`$ は $`[\![0 \in X \to 0 \in X]\!]`$ の値である。段階2e では、このような値を証明から作る。これは上の定義から手で確かめた。
