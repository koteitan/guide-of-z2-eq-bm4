1. 記号：$`\mathrm{seed}(h)`$ は $`h`$ 行の BM4 行列 $`(0,\ldots,0)(1,\ldots,1)`$。標準形の行列とは、ある $`\mathrm{seed}(h)`$ から展開 $`A \mapsto A[n]`$（$`n`$ は毎回任意）をくりかえして得られる行列。標準形の行列 $`A, B`$ について、$`B \lt A`$ は「$`A`$ に、行列が変わる展開を1回以上くりかえすと $`B`$ になる」。

$`\mathbb{N} = \lbrace 0, 1, 2, \ldots \rbrace`$ を自然数全体の集合とする。どんな集合 $`S`$ と $`\prec`$（$`S`$ 上の整礎な線形順序）にも、ある順序数 $`\alpha`$ と写像 $`F : S \to \lbrace \beta : \beta \lt \alpha \rbrace`$ があって、次の2つが成り立つ。

- (a) $`F`$ は全単射：どの $`\beta \lt \alpha`$ についても、$`F(x) = \beta`$ となる $`x \in S`$ がちょうど1つある。
- (b) すべての $`x, y \in S`$ について、$`y \prec x \iff F(y) \lt F(x)`$。

理由：$`F(x)`$ を「$`y \prec x`$ であるすべての $`y`$ について $`F(y)`$ より大きい順序数」のうち最小のもの、と定義する。$`\prec`$ で小さい元から順に値を決めていく。たとえば $`\prec`$ で最小の元 $`x`$ では、$`y \prec x`$ となる $`y`$ がないので、どの順序数も条件を満たし、$`F(x) = 0`$ となる。

- すべての $`x`$ で $`F(x)`$ が定まる：$`F(x)`$ が定まらない $`x`$ 全体の集合を $`U`$ とし、$`U`$ が空でないと仮定する。$`\prec`$ は整礎なので、$`U`$ の中に $`\prec`$ で最小の元 $`m`$ がある。
  - $`y \prec m`$ とする。もし $`y \in U`$ なら、$`U`$ の中に $`m`$ より $`\prec`$ で小さい元 $`y`$ があることになり、$`m`$ が $`U`$ で最小であることに反する。よって $`y \notin U`$、つまり $`F(y)`$ は定まっている。
  - $`y \prec m`$ であるすべての $`y`$ で $`F(y)`$ が定まっているので、それらすべてより大きい順序数がある（例：それらの sup に $`1`$ を足したもの）。その中の最小のものとして $`F(m)`$ が定まる。これは $`m \in U`$ に反する。
  - よって $`U`$ は空で、すべての $`x`$ で $`F(x)`$ が定まる。
- $`y \prec x \Rightarrow F(y) \lt F(x)`$：$`F`$ の定義から。
- (b) の逆向き：$`F(y) \lt F(x)`$ とする。$`y = x`$ なら $`F(y) = F(x)`$、$`x \prec y`$ なら $`F(x) \lt F(y)`$ でどちらも矛盾するので、$`\prec`$ が線形順序であることから $`y \prec x`$。
- 1対1：$`x \ne y`$ なら $`x \prec y`$ か $`y \prec x`$ なので $`F(x) \ne F(y)`$。
- 隙間がない：$`\beta \lt F(x)`$ なら、ある $`y \prec x`$ について $`\beta = F(y)`$ となる。実際、$`F(x)`$ の最小性から $`\beta \le F(y)`$ となる $`y \prec x`$ がある。$`\beta = F(y)`$ なら終わり。$`\beta \lt F(y)`$ なら $`y`$ について同じことを使うと $`\beta = F(z)`$、$`z \prec y \prec x`$ となる（$`\prec`$ についての帰納法。整礎なので使える）。
- $`\alpha`$ を「$`F`$ の値にならない最小の順序数」とおく。隙間がないので $`\lbrace F(x) : x \in S \rbrace = \lbrace \beta : \beta \lt \alpha \rbrace`$。1対1とあわせて (a) が成り立つ。

この $`\alpha`$ はただ1つに決まる：$`\alpha'`$ と $`F'`$ も (a)(b) を満たすとすると、$`G(F(x)) = F'(x)`$ で定まる $`G : \lbrace \beta : \beta \lt \alpha \rbrace \to \lbrace \beta : \beta \lt \alpha' \rbrace`$ は全単射で、$`\beta \lt \gamma \iff G(\beta) \lt G(\gamma)`$ を満たす。このような $`G`$ は $`\beta`$ についての帰納法ですべての $`\beta`$ で $`G(\beta) = \beta`$ となるので、$`\alpha = \alpha'`$。

定義（$`\mathrm{otyp}`$）：集合 $`S`$ 上の整礎な線形順序 $`\prec`$ について、(a)(b) を満たす写像 $`F : S \to \lbrace \beta : \beta \lt \alpha \rbrace`$ が存在するような順序数 $`\alpha`$ を $`\mathrm{otyp}(S, \prec)`$ と書き、$`\prec`$ の順序型という。上の主張からそのような $`\alpha`$ は存在し、上の段落からただ1つなので、$`\mathrm{otyp}(S, \prec)`$ は1つの順序数に決まる。$`S = \mathbb{N}`$ のときは $`\mathrm{otyp}(\prec)`$ と略す。整礎でない線形順序には $`\mathrm{otyp}`$ を定めない。

以下の例1〜3では $`S = \mathbb{N}`$ とする。

例1：$`\prec`$ が普通の大小 $`\lt`$ のとき、$`F(n) = n`$ で $`\mathrm{otyp}(\prec) = \omega`$。

例2：$`y \prec x`$ を「$`y \ne 0`$ かつ（$`x = 0`$ または $`y \lt x`$）」で定める。このとき $`1 \prec 2 \prec 3 \prec \cdots`$ で、$`0`$ は他のすべての元より $`\prec`$ で大きい。$`n \ge 1`$ で $`F(n) = n-1`$、$`F(0) = \omega`$ となり、値の全体は $`\lbrace 0, 1, 2, \ldots, \omega \rbrace = \lbrace \beta : \beta \lt \omega+1 \rbrace`$ なので $`\mathrm{otyp}(\prec) = \omega + 1`$。

例3：$`y \prec x`$ を「（$`y`$ が偶数かつ $`x`$ が奇数）または（$`y`$ と $`x`$ の偶奇が同じで $`y \lt x`$）」で定める。このとき $`0 \prec 2 \prec 4 \prec \cdots \prec 1 \prec 3 \prec 5 \prec \cdots`$ で、偶数はすべての奇数より $`\prec`$ で小さい。$`F(2k) = k`$ となる。$`F(1)`$ は $`F(0), F(2), F(4), \ldots = 0, 1, 2, \ldots`$ のすべてより大きい最小の順序数なので $`F(1) = \omega`$ で、同様に $`F(2k+1) = \omega + k`$。値の全体は $`\lbrace 0, 1, 2, \ldots, \omega, \omega+1, \omega+2, \ldots \rbrace = \lbrace \beta : \beta \lt \omega \cdot 2 \rbrace`$ なので $`\mathrm{otyp}(\prec) = \omega \cdot 2`$。

BM4 の順序型：標準形の行列全体の集合を $`\mathcal{M}`$ とする。$`\mathcal{M}`$ 上の $`\lt`$（1行目で定めたもの）は整礎な線形順序である（Hunter が証明した。ここでは証明しない）。標準形の行列 $`A`$ について、$`o(A) = \mathrm{otyp}(\lbrace B \in \mathcal{M} : B \lt A \rbrace, \lt)`$、$`|\mathrm{BM4}| = \mathrm{otyp}(\mathcal{M}, \lt)`$ と定める。整礎な線形順序を部分集合に制限したものも整礎な線形順序なので、$`o(A)`$ も定まる。$`\mathcal{M}`$ についての (a)(b) の写像を $`F`$ とすると、$`o(A) = F(A)`$ である（$`F`$ を $`\lbrace B \in \mathcal{M} : B \lt A \rbrace`$ に制限すると、(b) と「隙間がない」から $`\lbrace \beta : \beta \lt F(A) \rbrace`$ への全単射で (b) を満たす）。特に $`o(A) = F(A) \lt |\mathrm{BM4}|`$。

定義（$`|Z_2|`$）：$`\mathbb{N}`$ 上の線形順序 $`\prec`$ で、次の (c)(d) を満たすもの全体の集合を $`P`$ とする。

- (c) $`\prec`$ は再帰的：$`x, y \in \mathbb{N}`$ を入力すると、$`y \prec x`$ かどうかを有限時間で正しく答えるプログラムがある。
- (d) Z₂ は「$`\prec`$ は整礎」を証明できる：$`\prec`$ を表す算術の論理式 $`\varphi(y, x)`$（$`0`$、$`+1`$、$`+`$、$`\times`$、$`=`$、論理記号、数についての量化子だけで書かれた式で、すべての $`x, y`$ について $`y \prec x \iff \varphi(y, x)`$ が真）があって、Z₂ は文 $`\forall X (\exists n (n \in X) \to \exists x (x \in X \land \forall y (\varphi(y, x) \to y \notin X)))`$ を証明できる。この文は「空でない集合 $`X`$ には $`\prec`$ で最小の元がある」を Z₂ の言葉で書いたもの。

Z₂ が証明できる文は本当に成り立つので、$`P`$ の各 $`\prec`$ は本当に整礎であり、$`\mathrm{otyp}(\prec)`$ が定まる。そこで $`|Z_2| = \sup \lbrace \mathrm{otyp}(\prec) : {\prec} \in P \rbrace`$ と定める。

目標：$`P`$ の各 $`\prec`$ に対して、ある $`h`$ で $`\mathrm{otyp}(\prec) \le o(\mathrm{seed}(h))`$ となることを示す。$`o(\mathrm{seed}(h)) \lt |\mathrm{BM4}|`$ なので、これが言えれば sup をとって $`|Z_2| \le |\mathrm{BM4}|`$ となる。

補題1：集合 $`S`$ 上の整礎な線形順序 $`\prec`$ と、集合 $`T`$ 上の整礎な線形順序 $`\lhd`$ があるとする。写像 $`g : S \to T`$ が、すべての $`x, y \in S`$ について $`y \prec x \Rightarrow g(y) \lhd g(x)`$ を満たすとする。このとき $`\mathrm{otyp}(S, \prec) \le \mathrm{otyp}(T, \lhd)`$。

証明：「理由」で定義した写像を、$`(S, \prec)`$ について $`F_S`$、$`(T, \lhd)`$ について $`F_T`$ とする。$`F_S`$ の値の全体は $`\lbrace \beta : \beta \lt \mathrm{otyp}(S, \prec) \rbrace`$、$`F_T`$ の値の全体は $`\lbrace \beta : \beta \lt \mathrm{otyp}(T, \lhd) \rbrace`$ である。

- すべての $`x \in S`$ で $`F_S(x) \le F_T(g(x))`$：成り立たない $`x`$ があると仮定し、そのうち $`\prec`$ で最小のものを $`m`$ とする。$`y \prec m`$ とすると、$`m`$ の最小性から $`F_S(y) \le F_T(g(y))`$ である。また $`g(y) \lhd g(m)`$ と、$`(T, \lhd)`$ についての (b) から $`F_T(g(y)) \lt F_T(g(m))`$ である。よって $`F_S(y) \lt F_T(g(m))`$。つまり $`F_T(g(m))`$ は「$`y \prec m`$ であるすべての $`y`$ について $`F_S(y)`$ より大きい順序数」の1つである。$`F_S(m)`$ はそのうち最小のものなので $`F_S(m) \le F_T(g(m))`$ となり、$`m`$ の選び方に反する。
- 結論：$`\beta \lt \mathrm{otyp}(S, \prec)`$ とする。(a) から $`\beta = F_S(x)`$ となる $`x \in S`$ があるので、$`\beta \le F_T(g(x)) \lt \mathrm{otyp}(T, \lhd)`$。もし $`\mathrm{otyp}(T, \lhd) \lt \mathrm{otyp}(S, \prec)`$ なら、$`\beta = \mathrm{otyp}(T, \lhd)`$ についてこれが成り立たず、矛盾する。よって $`\mathrm{otyp}(S, \prec) \le \mathrm{otyp}(T, \lhd)`$。

目標の言いかえ：補題1を、$`S = \mathbb{N}`$ と $`T = \lbrace B \in \mathcal{M} : B \lt \mathrm{seed}(h) \rbrace`$（$`\lhd`$ は $`\lt`$）に使う。$`\mathrm{otyp}(T, \lt) = o(\mathrm{seed}(h))`$ なので、目標は次から従う：$`P`$ の各 $`\prec`$ に対して、ある $`h`$ と写像 $`f : \mathbb{N} \to \lbrace B \in \mathcal{M} : B \lt \mathrm{seed}(h) \rbrace`$ があって、すべての $`x, y \in \mathbb{N}`$ について $`y \prec x \Rightarrow f(y) \lt f(x)`$。

定義（質問）：$`\mathtt{first}`$、$`\mathtt{skip}`$、$`\mathtt{next}`$、$`\ast`$ を、互いに異なり、数でも順序対でもない4つの記号とする。$`x \in \mathbb{N}`$ について、$`\mathtt{next}(x)`$ は順序対 $`(\mathtt{next}, x)`$ のこととする。質問の集合を $`C = \lbrace \mathtt{first}, \mathtt{skip} \rbrace \cup \lbrace \mathtt{next}(x) : x \in \mathbb{N} \rbrace`$ とする。$`\mathbb{N}`$ 上の線形順序 $`\prec`$ について、関数 $`\mathrm{Ans}`$ を、各質問 $`c \in C`$ に集合 $`\mathrm{Ans}(c) \subseteq \mathbb{N} \cup \lbrace \ast \rbrace`$ を対応させるものとして次で定める。$`\mathrm{Ans}(c)`$ の元を、質問 $`c`$ の答えという。

- $`\mathrm{Ans}(\mathtt{first}) = \mathbb{N}`$。
- $`\mathrm{Ans}(\mathtt{next}(x)) = \lbrace y \in \mathbb{N} : y \prec x \rbrace`$。
- $`\mathrm{Ans}(\mathtt{skip}) = \lbrace \ast \rbrace`$。

定義（機械）：$`\prec`$ を $`\mathbb{N}`$ 上の線形順序とする。$`\prec`$ についての機械とは、次の5つの組 $`(Q, q_0, \mathrm{mat}, \mathrm{ask}, \delta)`$ である。

- $`Q`$ は集合。$`Q`$ の元を状態という。
- $`q_0 \in Q`$。これを初めの状態という。
- $`\mathrm{mat} : Q \to \mathcal{M}`$ は関数。$`\mathrm{mat}(q)`$ を状態 $`q`$ の行列という。
- $`\mathrm{ask} : Q \to C`$ は関数。$`\mathrm{ask}(q)`$ を状態 $`q`$ の質問という。各状態の質問はただ1つに決まる。
- $`\delta`$ は、集合 $`\lbrace (q, a) : q \in Q,\ a \in \mathrm{Ans}(\mathrm{ask}(q)) \rbrace`$ から $`Q`$ への関数。$`\delta(q, a)`$ を、状態 $`q`$ で答え $`a`$ を受けたときの次の状態という。

定義（実行）：実行とは、列 $`q_0, a_0, q_1, a_1, \ldots, a_{k-1}, q_k`$（$`k \ge 0`$）で、各 $`i \lt k`$ について $`a_i \in \mathrm{Ans}(\mathrm{ask}(q_i))`$ かつ $`q_{i+1} = \delta(q_i, a_i)`$ となるもの。$`q_k`$ をこの実行の最後の状態という。$`\lbrace a_0, \ldots, a_{k-1} \rbrace \cap \mathbb{N}`$ を、この実行の答えの集合という。

$`h`$ を自然数とする。$`\prec`$ についての機械に対して、次の3条件を考える。

- (M1) $`\mathrm{mat}(q_0) \lt \mathrm{seed}(h)`$。
  - つまり、初めの状態の行列は、$`\mathrm{seed}(h)`$ に「行列が変わる展開」を1回以上行って得られる行列である。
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

例4（$`\mathrm{Reach}`$ と $`f`$）：この例の機械は、$`\mathrm{Reach}(x)`$ と $`f`$ を見るためだけのもので、Z₂ の証明から作ったものではない。

- $`\prec`$ は自然数の普通の大小とする（$`y \prec x`$ は「$`y`$ は $`x`$ より小さい自然数」）。
- $`|\mathrm{BM4}| \gt \omega`$ である（ここでは証明しない）。$`\beta \le \omega`$ について、$`o(B) = \beta`$ となる $`B \in \mathcal{M}`$ を $`B_\beta`$ と書く。「BM4 の順序型」の段落の $`F`$ について $`o(B) = F(B)`$ なので、(a) から $`B_\beta`$ はただ1つに決まる。(b) から $`B_0 \lt B_1 \lt B_2 \lt \cdots \lt B_\omega`$。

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

(d) の文との関係：ある実行の答えの集合を $`X`$ とする。$`\mathtt{first}`$ の答えは $`X`$ の元なので、$`X`$ が空でないことを示す。$`\mathtt{next}(x)`$ の答え $`y`$ は $`y \in X`$ かつ $`y \prec x`$ を満たすので、$`x`$ が $`X`$ の $`\prec`$ で最小の元ではないことを示す。

主張3の証明の流れ：$`\prec \in P`$ を1つ固定する。(d) から、$`\prec`$ を表す算術の論理式 $`\varphi(y, x)`$ があり、Z₂ は (d) の文を証明できる。(d) の文を $`\mathrm{Min}(\varphi)`$ と書く。主張3の機械は、Z₂ による $`\mathrm{Min}(\varphi)`$ の証明 $`D`$ を1つ固定して、次の4段階で作る。各段階で使う言葉は、その段階で定義する。

1. Z₂ の証明とは何かを定義する。
2. $`D`$ をプログラムに書き換える。
3. プログラムを1歩ずつ実行する機械を作る。状態の行列 $`\mathrm{mat}`$ もここで定める。
4. (M1)(M2)(M3) を確かめる。

段階1（Z₂ の証明）：定義は [第2章](ja/02-z2.md) の定義1〜5 と同じである。ここでは形だけを書く。

定義（Z₂ の言語）：

- 変数は2種類ある。数の変数 $`x, y, n, \ldots`$ と、集合の変数 $`X, Y, \ldots`$ である。
- 数の項は、$`0`$ と数の変数から、$`S`$（$`+1`$ のこと）、$`+`$、$`\cdot`$ で作る。集合の項は集合の変数だけである。
- 原子論理式は、数の項 $`t, u`$ と集合の変数 $`X, Y`$ について、$`t = u`$、$`X = Y`$、$`t \in X`$ である。
- 論理式は、原子論理式から、$`\bot`$、$`\top`$、$`\lnot`$、$`\land`$、$`\lor`$、$`\to`$、$`\leftrightarrow`$ と、数の変数または集合の変数についての $`\forall`$、$`\exists`$ で作る。自由変数を持たない論理式を文という。
- 算術の論理式とは、集合の変数を含まない論理式である。

定義（Z₂ の公理）：次の文である。

- 算術の7つの公理：$`\forall x \, \lnot (S x = 0)`$、$`\forall x \forall y \, (S x = S y \to x = y)`$、$`\forall x \, (x = 0 \lor \exists y \, (x = S y))`$、$`\forall x \, (x + 0 = x)`$、$`\forall x \forall y \, (x + S y = S(x + y))`$、$`\forall x \, (x \cdot 0 = 0)`$、$`\forall x \forall y \, (x \cdot S y = x \cdot y + x)`$。
- 外延性：$`\forall X \forall Y \, (\forall n \, (n \in X \leftrightarrow n \in Y) \to X = Y)`$。
- 帰納法：$`\forall X \, ((0 \in X \land \forall n \, (n \in X \to S n \in X)) \to \forall n \, (n \in X))`$。
- 内包：論理式 $`\psi(n, \vec p)`$ ごとに、$`\exists X \, \forall n \, (n \in X \leftrightarrow \psi(n, \vec p))`$ の全称閉包。$`\psi`$ は集合の量化子を含んでよく、$`X`$ は $`\psi`$ に現れない。

定義（Z₂ の証明）：

- 文脈とは、変数とその種類（数か集合か）の有限列である。判断とは、文脈 $`F`$ と、自由変数が $`F`$ の中にある論理式 $`\psi`$ の組で、$`F \vdash \psi`$ と書く。
- 証明とは、判断を頂点とする有限の木で、各頂点が次の6つの規則のどれかで作られているものである。
  - 木の各頂点で、子の判断が前提、親の判断が結論である。根は証明全体の結論である。葉は、子を持たない規則（論理公理、Z₂ の公理）で作られた頂点である。

| 規則 | 子の判断 | 親の判断 |
|---|---|---|
| 論理公理（logical axiom） | なし | $`F \vdash \psi`$（$`\psi`$ は [第2章の表](ja/02-z2.md#23-証明体系) の27個の図式 A1〜A20、Q1〜Q5、E1、E2 のどれかの例） |
| Z₂ の公理（Z₂ axiom） | なし | $`F \vdash \sigma`$（$`\sigma`$ は Z₂ の公理） |
| 三段論法（modus ponens, MP） | $`F \vdash \psi`$ と $`F \vdash \psi \to \chi`$ | $`F \vdash \chi`$ |
| 汎化（generalization, Gen） | $`F, x \vdash \psi`$ | $`F \vdash \forall x \, \psi`$ |
| 強め（strengthening） | $`F, x \vdash \psi`$（$`x`$ は $`\psi`$ に現れない） | $`F \vdash \psi`$ |
| 代入（substitution） | $`F \vdash \psi`$ | $`F' \vdash \psi[\tau]`$（$`\tau`$ は $`F`$ の各変数に $`F'`$ 上の同じ種類の項を対応させる） |

- 「Z₂ は文 $`\sigma`$ を証明できる」とは、根が $`\vdash \sigma`$（文脈が空）である証明があることである。

例5（小さな証明）：$`\chi := 0 \in X`$、$`\theta := \chi \to \chi`$ とする。次の木は $`\vdash \forall X \, (0 \in X \to 0 \in X)`$ の証明である。横線の上が子（前提）、下が親（結論）、横線の右がその規則である。上に何もない横線は、子を持たない規則（ここでは論理公理）である。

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

koteitan 理解ライン
