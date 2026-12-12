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

koteitan 理解ライン

---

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
- (M2) すべての $`q \in Q`$ と $`a \in \mathrm{Ans}(\mathrm{ask}(q))`$ について、$`\mathrm{mat}(\delta(q, a)) \lt \mathrm{mat}(q)`$。つまり、1歩ごとに、行列に「行列が変わる展開」を1回以上行う。
- (M3) 実行の最後の状態 $`q_k`$ について $`\mathrm{ask}(q_k) = \mathtt{next}(x)`$ なら、$`x`$ はその実行の答えの集合に入る。
