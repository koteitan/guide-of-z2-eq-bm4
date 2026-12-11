1. 記号：$\mathrm{seed}(h)$ は $h$ 行の BM4 行列 $(0,\ldots,0)(1,\ldots,1)$。標準形の行列とは、ある $\mathrm{seed}(h)$ から展開 $A \mapsto A[n]$（$n$ は毎回任意）をくりかえして得られる行列。標準形の行列 $A, B$ について、$B < A$ は「$A$ に、行列が変わる展開を1回以上くりかえすと $B$ になる」。$o(A)$ は $A$ より小さい標準形の行列全体の順序型、$|\mathrm{BM4}|$ は標準形の行列全体の順序型。

$\mathbb{N} = \lbrace 0, 1, 2, \ldots \rbrace$ を自然数全体の集合とする。どんな $\prec$（$\mathbb{N}$ 上の整礎な線形順序）にも、ある順序数 $\alpha$ と写像 $F : \mathbb{N} \to \lbrace \beta : \beta < \alpha \rbrace$ があって、次の2つが成り立つ。

- (a) $F$ は全単射：どの $\beta < \alpha$ についても、$F(x) = \beta$ となる $x \in \mathbb{N}$ がちょうど1つある。
- (b) すべての $x, y \in \mathbb{N}$ について、$y \prec x \iff F(y) < F(x)$。

理由：$F(x)$ を「$y \prec x$ であるすべての $y$ について $F(y)$ より大きい順序数」のうち最小のもの、と定義する。$\prec$ で小さい元から順に値を決めていく。たとえば $\prec$ で最小の元 $x$ では、$y \prec x$ となる $y$ がないので、どの順序数も条件を満たし、$F(x) = 0$ となる。

- すべての $x$ で $F(x)$ が定まる：$F(x)$ が定まらない $x$ 全体の集合を $U$ とし、$U$ が空でないと仮定する。$\prec$ は整礎なので、$U$ の中に $\prec$ で最小の元 $m$ がある。
  - $y \prec m$ とする。もし $y \in U$ なら、$U$ の中に $m$ より $\prec$ で小さい元 $y$ があることになり、$m$ が $U$ で最小であることに反する。よって $y \notin U$、つまり $F(y)$ は定まっている。
  - $y \prec m$ であるすべての $y$ で $F(y)$ が定まっているので、それらすべてより大きい順序数がある（例：それらの sup に $1$ を足したもの）。その中の最小のものとして $F(m)$ が定まる。これは $m \in U$ に反する。
  - よって $U$ は空で、すべての $x$ で $F(x)$ が定まる。
- $y \prec x \Rightarrow F(y) < F(x)$：$F$ の定義から。
- (b) の逆向き：$F(y) < F(x)$ とする。$y = x$ なら $F(y) = F(x)$、$x \prec y$ なら $F(x) < F(y)$ でどちらも矛盾するので、$\prec$ が線形順序であることから $y \prec x$。
- 1対1：$x \ne y$ なら $x \prec y$ か $y \prec x$ なので $F(x) \ne F(y)$。
- 隙間がない：$\beta < F(x)$ なら、ある $y \prec x$ について $\beta = F(y)$ となる。実際、$F(x)$ の最小性から $\beta \le F(y)$ となる $y \prec x$ がある。$\beta = F(y)$ なら終わり。$\beta < F(y)$ なら $y$ について同じことを使うと $\beta = F(z)$、$z \prec y \prec x$ となる（$\prec$ についての帰納法。整礎なので使える）。
- $\alpha$ を「$F$ の値にならない最小の順序数」とおく。隙間がないので $\lbrace F(x) : x \in \mathbb{N} \rbrace = \lbrace \beta : \beta < \alpha \rbrace$。1対1とあわせて (a) が成り立つ。

この $\alpha$ はただ1つに決まる：$\alpha'$ と $F'$ も (a)(b) を満たすとすると、$G(F(x)) = F'(x)$ で定まる $G : \lbrace \beta : \beta < \alpha \rbrace \to \lbrace \beta : \beta < \alpha' \rbrace$ は全単射で、$\beta < \gamma \iff G(\beta) < G(\gamma)$ を満たす。このような $G$ は $\beta$ についての帰納法ですべての $\beta$ で $G(\beta) = \beta$ となるので、$\alpha = \alpha'$。

定義（$\mathrm{otyp}$）：$\mathbb{N}$ 上の整礎な線形順序 $\prec$ について、(a)(b) を満たす写像 $F : \mathbb{N} \to \lbrace \beta : \beta < \alpha \rbrace$ が存在するような順序数 $\alpha$ を $\mathrm{otyp}(\prec)$ と書き、$\prec$ の順序型という。上の主張からそのような $\alpha$ は存在し、上の段落からただ1つなので、$\mathrm{otyp}(\prec)$ は1つの順序数に決まる。整礎でない線形順序には $\mathrm{otyp}$ を定めない。

例1：$\prec$ が普通の大小 $<$ のとき、$F(n) = n$ で $\mathrm{otyp}(\prec) = \omega$。

例2：$y \prec x$ を「$y \ne 0$ かつ（$x = 0$ または $y < x$）」で定める。このとき $1 \prec 2 \prec 3 \prec \cdots$ で、$0$ は他のすべての元より $\prec$ で大きい。$n \ge 1$ で $F(n) = n-1$、$F(0) = \omega$ となり、値の全体は $\lbrace 0, 1, 2, \ldots, \omega \rbrace = \lbrace \beta : \beta < \omega+1 \rbrace$ なので $\mathrm{otyp}(\prec) = \omega + 1$。

例3：$y \prec x$ を「（$y$ が偶数かつ $x$ が奇数）または（$y$ と $x$ の偶奇が同じで $y < x$）」で定める。このとき $0 \prec 2 \prec 4 \prec \cdots \prec 1 \prec 3 \prec 5 \prec \cdots$ で、偶数はすべての奇数より $\prec$ で小さい。$F(2k) = k$ となる。$F(1)$ は $F(0), F(2), F(4), \ldots = 0, 1, 2, \ldots$ のすべてより大きい最小の順序数なので $F(1) = \omega$ で、同様に $F(2k+1) = \omega + k$。値の全体は $\lbrace 0, 1, 2, \ldots, \omega, \omega+1, \omega+2, \ldots \rbrace = \lbrace \beta : \beta < \omega \cdot 2 \rbrace$ なので $\mathrm{otyp}(\prec) = \omega \cdot 2$。

定義（$|Z_2|$）：$\mathbb{N}$ 上の線形順序 $\prec$ で、次の (c)(d) を満たすもの全体の集合を $P$ とする。

- (c) $\prec$ は再帰的：$x, y \in \mathbb{N}$ を入力すると、$y \prec x$ かどうかを有限時間で正しく答えるプログラムがある。
- (d) Z₂ は「$\prec$ は整礎」を証明できる：$\prec$ を表す算術の論理式 $\varphi(y, x)$（$0$、$+1$、$+$、$\times$、$=$、論理記号、数についての量化子だけで書かれた式で、すべての $x, y$ について $y \prec x \iff \varphi(y, x)$ が真）があって、Z₂ は文 $\forall X (\exists n (n \in X) \to \exists x (x \in X \land \forall y (\varphi(y, x) \to y \notin X)))$ を証明できる。この文は「空でない集合 $X$ には $\prec$ で最小の元がある」を Z₂ の言葉で書いたもの。

Z₂ が証明できる文は本当に成り立つので、$P$ の各 $\prec$ は本当に整礎であり、$\mathrm{otyp}(\prec)$ が定まる。そこで $|Z_2| = \sup \lbrace \mathrm{otyp}(\prec) : {\prec} \in P \rbrace$ と定める。

koteitan 理解ライン

---

注釈（一般的な定義との関係）：(d) の文を $\mathrm{WF}(\prec)$ と書く。

- 教科書（Pohlers、Rathjen など）の標準的な定義は $|T| = \sup \lbrace \mathrm{otyp}(\prec) : {\prec} \text{ は原始再帰的な整列順序で、} T \text{ は } \mathrm{WF}(\prec) \text{ を証明できる} \rbrace$ である。原始再帰的とは、回数が先に決まる繰り返しだけのプログラムで計算できること。上の定義は Lean リポジトリの定義（`z2Ordinal`）に合わせていて、次の2点が違う。(c) が原始再帰的ではなく再帰的であること。(d) の $\varphi$ が $\prec$ を計算するプログラムから決まる式ではなく、$\mathbb{N}$ で $\prec$ を表す算術の論理式なら何でもよいこと。両者が同じ値になることは標準的な議論で示せるが、Lean では形式化されていない。$\mathrm{WF}(\prec)$ の代わりに論理式ごとの超限帰納法を使う流儀もあるが、Z₂ は全論理式について内包公理を持つので同じ値になる。
- (c) は一般的な定義では要件だが、ここでは外しても主定理は変わらない。$|Z_2| \le |\mathrm{BM4}|$ の証明（Lean の `z2_le_bm4`）は (c) を使わない。逆向きの証明で作る順序は (c) を満たす。よって (c) があってもなくても sup は $|\mathrm{BM4}|$ になる。
- 本当に必要なのは、(d) の $\varphi$ が算術の論理式（集合の量化子を含まない）であること。集合の量化子を許すと、次の例（Kreisel）で定義が意味をなさなくなる。任意の再帰的な整列順序 $\triangleleft$ をとり、$x \prec y :\iff (\mathrm{WF}(\triangleleft) \land x \triangleleft y) \lor (\lnot \mathrm{WF}(\triangleleft) \land x < y)$ と定める。Z₂ は場合分けだけで $\mathrm{WF}(\prec)$ を証明できる（$\mathrm{WF}(\triangleleft)$ なら $\prec$ は $\triangleleft$ と同じで整礎、そうでなければ $\prec$ は $<$ と同じで整礎）。$\mathbb{N}$ では $\mathrm{WF}(\triangleleft)$ が真なので $\prec$ は $\triangleleft$ と同じであり、$\prec$ は再帰的で $\mathrm{otyp}(\prec) = \mathrm{otyp}(\triangleleft)$ となる。$\triangleleft$ は任意に選べるので、sup は $\omega_1^{\mathrm{CK}}$（再帰的な整列順序の順序型すべての sup）になり、どの理論でも同じ値になって理論の強さを測れない。この $\prec$ は $\mathbb{N}$ では再帰的なので (c) ではこの例を防げず、防いでいるのは (d) の「算術の論理式」という条件である。

目標：$P$ の各 $\prec$ に対して、ある $h$ で $\mathrm{otyp}(\prec) \le o(\mathrm{seed}(h))$ となることを示す。$o(\mathrm{seed}(h)) < |\mathrm{BM4}|$ なので、これが言えれば sup をとって $|Z_2| \le |\mathrm{BM4}|$ となる。
