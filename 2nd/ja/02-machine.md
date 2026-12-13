<a id="question"></a>定義（質問）：$`\mathtt{first}`$、$`\mathtt{skip}`$、$`\mathtt{next}`$、$`\ast`$ を、互いに異なり、数でも順序対でもない4つの記号とする。$`x \in \mathbb{N}`$ について、$`\mathtt{next}(x)`$ は順序対 $`(\mathtt{next}, x)`$ のこととする。質問の集合を $`C = \lbrace \mathtt{first}, \mathtt{skip} \rbrace \cup \lbrace \mathtt{next}(x) : x \in \mathbb{N} \rbrace`$ とする。$`\mathbb{N}`$ 上の線形順序 $`\prec`$ について、関数 $`\mathrm{Ans}`$ を、各質問 $`c \in C`$ に集合 $`\mathrm{Ans}(c) \subseteq \mathbb{N} \cup \lbrace \ast \rbrace`$ を対応させるものとして次で定める。$`\mathrm{Ans}(c)`$ の元を、質問 $`c`$ の答えという。

- $`\mathrm{Ans}(\mathtt{first}) = \mathbb{N}`$。
- $`\mathrm{Ans}(\mathtt{next}(x)) = \lbrace y \in \mathbb{N} : y \prec x \rbrace`$。
- $`\mathrm{Ans}(\mathtt{skip}) = \lbrace \ast \rbrace`$。

<a id="machine"></a>定義（機械）：$`\prec`$ を $`\mathbb{N}`$ 上の線形順序とする。$`\prec`$ についての機械とは、次の5つの組 $`(Q, q_0, \mathrm{mat}, \mathrm{ask}, \delta)`$ である。

- $`Q`$ は集合。$`Q`$ の元を状態という。
- $`q_0 \in Q`$。これを初めの状態という。
- $`\mathrm{mat} : Q \to \mathcal{M}`$ は関数。$`\mathrm{mat}(q)`$ を状態 $`q`$ の行列という。
- $`\mathrm{ask} : Q \to C`$ は関数。$`\mathrm{ask}(q)`$ を状態 $`q`$ の質問という。各状態の質問はただ1つに決まる。
- $`\delta`$ は、集合 $`\lbrace (q, a) : q \in Q,\ a \in \mathrm{Ans}(\mathrm{ask}(q)) \rbrace`$ から $`Q`$ への関数。$`\delta(q, a)`$ を、状態 $`q`$ で答え $`a`$ を受けたときの次の状態という。

定義（実行）：実行とは、列 $`q_0, a_0, q_1, a_1, \ldots, a_{k-1}, q_k`$（$`k \ge 0`$）で、各 $`i \lt k`$ について $`a_i \in \mathrm{Ans}(\mathrm{ask}(q_i))`$ かつ $`q_{i+1} = \delta(q_i, a_i)`$ となるもの。$`q_k`$ をこの実行の最後の状態という。$`\lbrace a_0, \ldots, a_{k-1} \rbrace \cap \mathbb{N}`$ を、この実行の答えの集合という。

$`h`$ を自然数とする。$`\prec`$ についての機械に対して、次の3条件を考える。

- (M1) $`\mathrm{mat}(q_0) \lt \mathrm{seed}(h)`$。
  - つまり、初めの状態の行列は、$`\mathrm{seed}(h)`$ に「行列が変わる[展開](../../1st/ja/01-bm4.md#13-展開)」を1回以上行って得られる行列である。
- (M2) すべての $`q \in Q`$ と $`a \in \mathrm{Ans}(\mathrm{ask}(q))`$ について、$`\mathrm{mat}(\delta(q, a)) \lt \mathrm{mat}(q)`$。
  - つまり、1歩ごとに、行列に「行列が変わる展開」を1回以上行う。
- (M3) すべての実行 $`q_0, a_0, q_1, a_1, \ldots, a_{k-1}, q_k`$ とすべての $`x \in \mathbb{N}`$ について、$`\mathrm{ask}(q_k) = \mathtt{next}(x) \Rightarrow x \in \lbrace a_0, \ldots, a_{k-1} \rbrace`$。
  - つまり、機械が $`\mathtt{next}(x)`$ と質問できるのは、$`x`$ がそれまでに受け取った答え $`a_0, \ldots, a_{k-1}`$ のどれかであるときだけである。$`\mathtt{first}`$ と $`\mathtt{skip}`$ にはこの制限はない。

補題2：$`\prec`$ を $`\mathbb{N}`$ 上の線形順序とする。$`\prec`$ についての機械が、ある $`h`$ について (M1)(M2)(M3) を満たすとする。このとき、写像 $`f : \mathbb{N} \to \lbrace B \in \mathcal{M} : B \lt \mathrm{seed}(h) \rbrace`$ で、すべての $`x, y \in \mathbb{N}`$ について $`y \prec x \Rightarrow f(y) \lt f(x)`$ を満たすものがある。

証明：数の列 $`(x_0, x_1, \ldots, x_l)`$（$`l \ge 0`$）が降下列であるとは、$`x_0 \prec x_1 \prec \cdots \prec x_l`$ であることとする（$`x_l`$ から $`x_0`$ へ向かって $`\prec`$ で下がる）。$`x \in \mathbb{N}`$ について、行列の集合 $`\mathrm{Reach}(x) \subseteq \mathcal{M}`$ を次で定める。$`B \in \mathrm{Reach}(x)`$ とは、$`x_0 = x`$ となる降下列 $`(x_0, \ldots, x_l)`$ と実行があって、実行の答えの集合が $`\lbrace x_0, \ldots, x_l \rbrace`$ に含まれ、実行の最後の状態 $`q`$ が $`\mathrm{mat}(q) = B`$ を満たすことである。$`f(x)`$ を $`\mathrm{Reach}(x)`$ の $`\lt`$ で最小の元とする。以下、$`B \le A`$ は「$`B = A`$ または $`B \lt A`$」とする。

- $`f(x)`$ が定まる：$`q_0`$ だけからなる列は、$`k = 0`$ の実行で、答えの集合は空である。これを降下列 $`(x)`$ と組にすると、$`\mathrm{mat}(q_0) \in \mathrm{Reach}(x)`$。よって $`\mathrm{Reach}(x)`$ は空でない。$`\mathcal{M}`$ 上の $`\lt`$ は整礎な線形順序なので、$`\mathrm{Reach}(x)`$ には $`\lt`$ で最小の元がある。
- $`f(x) \lt \mathrm{seed}(h)`$：$`\mathrm{mat}(q_0) \in \mathrm{Reach}(x)`$ なので $`f(x) \le \mathrm{mat}(q_0)`$。(M1) から $`\mathrm{mat}(q_0) \lt \mathrm{seed}(h)`$。
- $`y \prec x \Rightarrow f(y) \lt f(x)`$：$`f(x) \in \mathrm{Reach}(x)`$ なので、$`x_0 = x`$ となる降下列 $`(x_0, \ldots, x_l)`$ と実行があって、実行の答えの集合は $`\lbrace x_0, \ldots, x_l \rbrace`$ に含まれ、最後の状態 $`q`$ は $`\mathrm{mat}(q) = f(x)`$ を満たす。$`\mathrm{ask}(q)`$ に応じて、$`a \in \mathrm{Ans}(\mathrm{ask}(q))`$ を次のように選ぶ。
  - $`\mathrm{ask}(q) = \mathtt{first}`$ なら $`a = y`$。$`y \in \mathbb{N} = \mathrm{Ans}(\mathtt{first})`$。
  - $`\mathrm{ask}(q) = \mathtt{next}(x')`$ なら、(M3) から $`x'`$ は実行の答えの集合に入るので、ある $`i`$ で $`x' = x_i`$。$`i = 0`$ なら $`a = y`$、$`i \ge 1`$ なら $`a = x_{i-1}`$ とする。どちらも $`a \prec x'`$ なので、$`a \in \mathrm{Ans}(\mathtt{next}(x'))`$。
    - 注：$`\prec`$ は線形順序なので、推移律が成り立つ。よって $`i \ge 1`$ のときも、$`y \prec x_0 \prec \cdots \prec x_i`$ から $`y \prec x_i = x'`$ となり、$`a = y`$ と答えてよい。$`a = x_{i-1}`$ とするのは、推移律を使わない書き方である（Goucher の証明はこちら）。
  - $`\mathrm{ask}(q) = \mathtt{skip}`$ なら $`a = \ast`$。

  実行の後ろに $`a, \delta(q, a)`$ を付け足すと、新しい実行になる。その答えの集合は $`\lbrace y, x_0, \ldots, x_l \rbrace`$ に含まれる。$`y \prec x_0`$ なので、$`(y, x_0, \ldots, x_l)`$ は降下列である。よって $`\mathrm{mat}(\delta(q, a)) \in \mathrm{Reach}(y)`$ なので $`f(y) \le \mathrm{mat}(\delta(q, a))`$。(M2) から $`\mathrm{mat}(\delta(q, a)) \lt \mathrm{mat}(q) = f(x)`$。よって $`f(y) \lt f(x)`$。

例4（$`\mathrm{Reach}`$ と $`f`$）：この例の機械は、$`\mathrm{Reach}(x)`$ と $`f`$ を見るためだけのもので、[Z₂](03-z2-proof.md#z2) の[証明](03-z2-proof.md#proof)から作ったものではない。

- $`\prec`$ は自然数の普通の大小とする（$`y \prec x`$ は「$`y`$ は $`x`$ より小さい自然数」）。
- $`|\mathrm{BM4}| \gt \omega`$ である（ここでは証明しない）。$`\beta \le \omega`$ について、$`o(B) = \beta`$ となる $`B \in \mathcal{M}`$ を $`B_\beta`$ と書く。「[BM4](../../1st/ja/01-bm4.md) の[順序型](01-order-type.md#order-type)」の段落の $`F`$ について $`o(B) = F(B)`$ なので、(a) から $`B_\beta`$ はただ1つに決まる。(b) から $`B_0 \lt B_1 \lt B_2 \lt \cdots \lt B_\omega`$。

機械：$`Q = \lbrace q_0 \rbrace \cup \lbrace r_n : n \in \mathbb{N} \rbrace`$ とし、次の表で定める。この機械は、数を1つ答えさせ、そのあとは毎回、直前の答えより小さい数を答えさせる。

| 状態 | $`\mathrm{ask}`$ | $`\mathrm{mat}`$ | 答え $`a`$ のあとの状態 |
|---|---|---|---|
| $`q_0`$ | $`\mathtt{first}`$ | $`B_\omega`$ | $`\delta(q_0, a) = r_a`$ |
| $`r_n`$ | $`\mathtt{next}(n)`$ | $`B_n`$ | $`\delta(r_n, a) = r_a`$（$`a \prec n`$） |

- (M2)：$`B_a \lt B_\omega`$ で、$`a \prec n`$ なら $`B_a \lt B_n`$ なので成り立つ。
- (M3)：$`r_n`$ に着く実行の最後の答えは $`n`$ なので成り立つ。

実行の例：

| 実行 | 答えの集合 | 最後の行列 |
|---|---|---|
| $`q_0`$ | $`\emptyset`$ | $`B_\omega`$ |
| $`q_0, 7, r_7`$ | $`\lbrace 7 \rbrace`$ | $`B_7`$ |
| $`q_0, 5, r_5, 3, r_3`$ | $`\lbrace 3, 5 \rbrace`$ | $`B_3`$ |
| $`q_0, 5, r_5, 2, r_2`$ | $`\lbrace 2, 5 \rbrace`$ | $`B_2`$ |

$`\mathrm{Reach}(3)`$：$`x_0 = 3`$ の降下列は $`3 \prec x_1 \prec \cdots \prec x_l`$ なので、その元はすべて $`3`$ 以上である。

- 1行目の実行：答えの集合は空なので、降下列 $`(3)`$ に含まれる。$`B_\omega \in \mathrm{Reach}(3)`$。
- 2行目の実行：$`\lbrace 7 \rbrace \subseteq \lbrace 3, 7 \rbrace`$ で、$`(3, 7)`$ は降下列。$`B_7 \in \mathrm{Reach}(3)`$。
- 3行目の実行：$`\lbrace 3, 5 \rbrace`$ で、$`(3, 5)`$ は降下列。$`B_3 \in \mathrm{Reach}(3)`$。
- 4行目の実行：答え $`2`$ は $`3`$ より小さいので、どの降下列 $`(3, x_1, \ldots, x_l)`$ にも入らない。この実行からは $`B_2 \in \mathrm{Reach}(3)`$ は言えない。

$`r_n`$ に着く実行は、最後の答えが $`n`$ である。よって $`n \lt 3`$ の $`r_n`$ に着く実行は使えず、$`\mathrm{Reach}(3) = \lbrace B_\omega, B_3, B_4, B_5, \ldots \rbrace`$。その最小の元は $`B_3`$ なので、$`f(3) = B_3`$。同様に、すべての $`x`$ で $`f(x) = B_x`$。$`y \prec x`$ なら $`f(y) = B_y \lt B_x = f(x)`$ で、補題2のとおりである。

ここまでのまとめ：補題2の $`f`$ に補題1を使うと、$`\mathrm{otyp}(\prec) \le o(\mathrm{seed}(h))`$ となる。よって、残るのは次の主張である。

主張3：$`P`$ の各 $`\prec`$ に対して、ある $`h`$ と、$`\prec`$ についての機械で (M1)(M2)(M3) を満たすものがある。

主張3が示せれば、目標が言え、$`|Z_2| \le |\mathrm{BM4}|`$ となる。主張3の機械は、(d) の Z₂ の証明から作る。

(d) の[文](03-z2-proof.md#formula)との関係：ある実行の答えの集合を $`X`$ とする。$`\mathtt{first}`$ の答えは $`X`$ の元なので、$`X`$ が空でないことを示す。$`\mathtt{next}(x)`$ の答え $`y`$ は $`y \in X`$ かつ $`y \prec x`$ を満たすので、$`x`$ が $`X`$ の $`\prec`$ で最小の元ではないことを示す。

主張3の証明の流れ：$`\prec \in P`$ を1つ固定する。(d) から、$`\prec`$ を表す[算術の論理式](01-order-type.md#arith-formula) $`\varphi(y, x)`$ があり、Z₂ は (d) の文を証明できる。(d) の文を $`\mathrm{Min}(\varphi)`$ と書く。主張3の機械は、Z₂ による $`\mathrm{Min}(\varphi)`$ の証明 $`D`$ を1つ固定して、次の4段階で作る。各段階で使う言葉は、その段階で定義する。

1. Z₂ の証明とは何かを定義する。
2. $`D`$ を[プログラム](05-program-value.md#program)に書き換える。
3. プログラムを1歩ずつ実行する機械を作る。状態の行列 $`\mathrm{mat}`$ もここで定める。
4. (M1)(M2)(M3) を確かめる。
