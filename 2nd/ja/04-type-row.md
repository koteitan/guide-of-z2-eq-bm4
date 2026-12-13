段階2（[証明](03-z2-proof.md#proof)を[プログラム](05-program-value.md#program)に書き換える）：次の順に進む。

- 段階2a：$`D`$ を、[外延性](03-z2-proof.md#axiom)の公理を使わない証明に取り替える。
- 段階2b：[type](#type) と、type の [row](#type) を定義する。
- 段階2c：[論理式](03-z2-proof.md#formula) $`A`$ から type $`[\![A]\!]`$ を定める。
- 段階2d：プログラムと[値](05-program-value.md#value)を定義する。
- 段階2e：証明からプログラムを作る。
- 段階2f：挑戦者をつなぎ、1つのプログラム $`c_D`$ を作る。

段階2a（外延性を除く）：

定義（点ごとの等しさ）：[集合の変数](03-z2-proof.md#variable) $`X, Y`$ について、$`X \doteq Y`$ を論理式 $`\forall n \, (n \in X \leftrightarrow n \in Y)`$ の略記とする。論理式 $`A`$ の中の集合の等式 $`X = Y`$ をすべて $`X \doteq Y`$ に置き換えた論理式を $`A^{\doteq}`$ と書く。

性質（外延性を除く）：[Z₂](03-z2-proof.md#z2) が[文](03-z2-proof.md#formula) $`\sigma`$ を証明できるなら、外延性の公理を使わずに $`\sigma^{\doteq}`$ を証明できる。

証明の概略（ここでは概略だけを書く）：$`\sigma`$ の証明の木の各頂点の[判断](03-z2-proof.md#proof) $`F \vdash \psi`$ を、$`F \vdash \psi^{\doteq}`$ に置き換える。置き換えた木が証明になるように、次のように直す。

- 外延性の公理は $`\forall X \forall Y \, (X \doteq Y \to X \doteq Y)`$ に変わる。これは[論理公理](03-z2-proof.md#proof)と規則だけで証明できる。
- 論理公理 E1、E2 のうち集合の等式を含む例は、$`\doteq`$ についての同じ形の論理式に変わる。これは論理式の構成についての帰納法で証明できる。
- ほかの公理は、置き換えても同じ種類の公理の例である。規則は置き換えと交換する。

$`\mathrm{Min}(\varphi)`$ は集合の等式を含まないので、$`\mathrm{Min}(\varphi)^{\doteq} = \mathrm{Min}(\varphi)`$。よって以下、$`D`$ は外延性の公理を使わないとする。外延性を除く理由は段階2e で述べる。

これから行うこと（段階2b〜段階2f の概要）：以下の「プログラム」「値」「[呼び出す](05-program-value.md#call-def)」は段階2d で定義する。ここでは、それらを何のために使うかだけを書く。

- プログラムは、[命令](05-program-value.md#instruction)を1つずつ実行する手順である。値は、プログラムと、そのプログラムが使う値の列との組である。値を呼び出すとは、値の中のプログラムの実行に移ることである。
- 段階2e で、証明 $`D`$ の各判断 $`F \vdash A`$ に、type $`[\![A]\!]`$ の値を作るプログラムを対応させる。そのために、論理式 $`A`$ ごとに type $`[\![A]\!]`$ を決めておく（段階2b、段階2c）。
- type は、その type の値を呼び出すときに何を渡すかを決める（段階2b の $`\mathrm{Par}`$ と $`\mathrm{args}`$）。
- type には row という自然数がある。値を呼び出すときに渡す値の type の row は、呼び出す値の type の row より小さい（段階2b の性質）。段階3では、row $`r`$ の type の値を呼び出す[1歩](05-program-value.md#configuration)を、行列の行 $`r`$ を使う[展開](../../1st/ja/01-bm4.md#13-展開)で行う。こうして、1歩ごとに行列が小さくなる（(M2)）。
- 段階2f で、挑戦者（$`\mathtt{first}`$ と $`\mathtt{next}`$ を使う部分）をつなぎ、[機械](02-machine.md#machine)が実行する1つのプログラム $`c_D`$ を作る。

段階2b（type と row）：

数 $`n \in \mathbb{N}`$ と集合 $`Y \subseteq \mathbb{N}`$ をまとめて要素という。要素の種類は、数か集合のどちらかである。種類 $`k`$ の要素全体を $`\mathrm{Dom}(k)`$ と書く。$`\mathrm{Dom}(\text{数}) = \mathbb{N}`$、$`\mathrm{Dom}(\text{集合})`$ は $`\mathbb{N}`$ の部分集合全体である。

<a id="type"></a>定義（type、row、パラメータ、引数の type）：$`\bullet`$ を記号とし、$`[\,]`$ を空の列とする。次の表の番号1〜6の規則で、type $`t`$ と、その row $`\mathrm{row}(t) \in \mathbb{N}`$、パラメータの集合 $`\mathrm{Par}(t)`$、各 $`p \in \mathrm{Par}(t)`$ についての引数の type の列 $`\mathrm{args}(t, p)`$ を同時に定める。type は、この規則で作れるものだけである。type は $`\llcorner \cdots \lrcorner`$ で囲んで書き、論理式と区別する。

| 番号 | type $`t`$ | 作れる条件 | $`\mathrm{row}(t)`$ | $`\mathrm{Par}(t)`$ | $`\mathrm{args}(t, p)`$ |
|---|---|---|---|---|---|
| 1 | $`\llcorner \bot \lrcorner`$ | なし | $`0`$ | $`\lbrace \bullet \rbrace`$ | $`[\,]`$ |
| 2 | $`\llcorner n \in Y \lrcorner`$ | $`n`$ は数、$`Y`$ は集合 | $`0`$ | $`\emptyset`$ | なし |
| 3 | $`\llcorner a = b \lrcorner`$ | $`a, b`$ は同じ種類の要素 | $`0`$ | $`a \ne b`$ なら $`\lbrace \bullet \rbrace`$、$`a = b`$ なら $`\emptyset`$ | $`[\,]`$ |
| 4 | $`\llcorner \mathsf{K}\, u \lrcorner`$ | $`u`$ は type | $`\mathrm{row}(u) + 1`$ | $`\lbrace \bullet \rbrace`$ | $`[u]`$ |
| 5 | $`\llcorner \mathsf{P}(s, u) \lrcorner`$ | $`s, u`$ は type | $`\max(\mathrm{row}(s), \mathrm{row}(u) + 1) + 1`$ | $`\lbrace \bullet \rbrace`$ | $`[s, \llcorner \mathsf{K}\, u \lrcorner]`$ |
| 6 | $`\llcorner \forall x \, s(x) \lrcorner`$ | $`k`$ は要素の種類。$`s`$ は、定義域が $`\mathrm{Dom}(k)`$ で、値がすべて type である関数。$`\mathrm{row}(s(p))`$ は $`p \in \mathrm{Dom}(k)`$ によらない | $`\mathrm{row}(s(p)) + 2`$ | $`\mathrm{Dom}(k)`$ | $`[\llcorner \mathsf{K}\, s(p) \lrcorner]`$ |

- 番号6の type $`\llcorner \forall x \, s(x) \lrcorner`$ は、組 $`(k, s)`$ のことである。文字 $`x`$ は書き方のためのもので、意味を持たない。
- 番号4〜6の $`\mathrm{row}(t)`$ の式は、その規則で使う type（$`u`$、$`s`$、$`s(p)`$）の row を使う。これらの type は先に作られているので、その row も先に定まっている。
- 「row」という名前は、段階3で、type の row の数を [BM4](../../1st/ja/01-bm4.md) の行列の行の番号として使うことによる。

各 type の役割：各 type が何をするためのものかを、言葉で説明する。ここでは、段階2d で定義する[値](05-program-value.md#value)、[呼び出す](05-program-value.md#call-def)、[継続](05-program-value.md#continuation)、[本体](05-program-value.md#value)を先に使う。type $`t`$ の値を、$`t`$ の証拠とも呼ぶ。パラメータを持たない type の値を、札と呼ぶ。type $`\llcorner \mathsf{P}(s, u) \lrcorner`$ を $`s \to u`$、$`\llcorner \forall x \, s(x) \lrcorner`$ を $`\forall x \, s(x)`$、$`\llcorner n \in Y \lrcorner`$ を $`n \in Y`$ とも書く（段階2c で、論理式 $`A \to B`$、$`\forall x \, A`$、$`n \in Y`$ はこれらの type になる）。

- 5（$`\to`$）：$`s \to u`$ の証拠は、「$`s`$ の証拠を $`u`$ の証拠に変えるもの」である。値は結果を返さないので、$`u`$ の証拠を渡す相手（$`\llcorner \mathsf{K}\, u \lrcorner`$ の値）も一緒に受け取る。[例9](05-program-value.md#ex9)の $`\mathit{a3}`$ がこれである。
- 6（$`\forall`$）：$`\forall x \, s(x)`$ の証拠は、「どの要素 $`p`$ についても $`s(p)`$ の証拠を作るもの」である。どの $`p`$ で使うかを、パラメータとして受け取る。$`p`$ は数または集合なので、本体は $`p`$ ごとに1つずつ、無限にある。
- 4（$`\mathsf{K}`$）：5 と 6 で、結果を渡す相手である。
- 2（$`\in`$）：$`n \in Y`$ の証拠は札で、呼び出せない（パラメータがない）。$`n \in Y`$ の札は、特別な命令（段階2e、段階2f で定義する $`\mathtt{first}`$、$`\mathtt{next}`$、$`\mathtt{pack}`$）だけが作る。
- 1（$`\bot`$）：矛盾の証拠である。証明から作るプログラムの中で $`\bot`$ の値を呼び出すのは、「矛盾が起きた」として、その先へ進むときである。
- 3（$`=`$）：$`a = b`$ のときは札、$`a \ne b`$ のときは $`\bot`$ と同じ扱い（パラメータ $`\bullet`$ だけで、引数がない）である。

<a id="ex6"></a>例6（row は論理式の入れ子の複雑性）：$`Y`$ を $`\mathbb{N}`$ の部分集合とする。この例では、[例5](03-z2-proof.md#ex5)の論理式から次の3つの規則で type を作る。

- $`0 \in X`$ からは、番号2の type $`\llcorner 0 \in Y \lrcorner`$ を作る。
- $`A \to B`$ からは、$`A`$ と $`B`$ から作った type を $`s, u`$ として、番号5の type $`\llcorner \mathsf{P}(s, u) \lrcorner`$ を作る。
- $`\forall X \, A`$ からは、番号6の type $`(k, s)`$ を作る。$`k`$ は集合で、$`s(Z)`$ は、上の2つの規則で $`Y`$ の代わりに $`Z`$ を使って $`A`$ から作った type である。

論理式から作った type の row を、その論理式の row と呼ぶ。段階2c では、この作り方をすべての論理式に広げる。

row は、論理式の形（$`\to`$ や $`\forall`$ がどれだけ入れ子になっているか）だけから決まる数である。証明木の中のどの高さに論理式があるかとは関係がない。[例5](03-z2-proof.md#ex5)の木（$`\chi = 0 \in X`$、$`\theta = \chi \to \chi`$）の各頂点の論理式の row は次のとおりである。

| 頂点 | 論理式 | row |
|---|---|---|
| [根](03-z2-proof.md#proof)（Gen） | $`\forall X \, (\chi \to \chi)`$ | $`2 + 2 = 4`$ |
| MP | $`\theta`$ | $`\max(0, 0 + 1) + 1 = 2`$ |
| MP | $`(\chi \to \theta) \to \theta`$ | $`\max(4, 2 + 1) + 1 = 5`$ |
| [葉](03-z2-proof.md#proof)（A2） | $`\chi \to \theta`$ | $`\max(0, 2 + 1) + 1 = 4`$ |
| 葉（A3） | $`\chi \to (\theta \to \chi)`$ | $`\max(0, 3 + 1) + 1 = 5`$ |
| 葉（A1） | $`(\chi \to (\theta \to \chi)) \to ((\chi \to \theta) \to \theta)`$ | $`\max(5, 5 + 1) + 1 = 7`$ |

ここで $`\chi`$ の row $`0`$、$`\theta`$ の row $`2`$、$`\theta \to \chi`$ の row $`\max(2, 0 + 1) + 1 = 3`$ を使った。葉の A1 の row $`7`$ は、根の row $`4`$ より大きい。これは番号5の式から手で計算した。

$`\mathrm{Par}`$ と $`\mathrm{args}`$ は、段階2d で値の呼び出しを定義するときに使う。

性質（引数の row は小さい）：type $`t`$、$`p \in \mathrm{Par}(t)`$、$`\mathrm{args}(t, p)`$ の成分 $`s`$ について、$`\mathrm{row}(s) \lt \mathrm{row}(t)`$。

証明：表の番号ごとに確かめる。

- 番号4：$`\mathrm{row}(u) \lt \mathrm{row}(u) + 1 = \mathrm{row}(\llcorner \mathsf{K}\, u \lrcorner)`$。
- 番号5：$`\mathrm{row}(\llcorner \mathsf{P}(s, u) \lrcorner) = \max(\mathrm{row}(s), \mathrm{row}(\llcorner \mathsf{K}\, u \lrcorner)) + 1`$ なので、$`\mathrm{row}(s)`$ と $`\mathrm{row}(\llcorner \mathsf{K}\, u \lrcorner)`$ はどちらもこれより小さい。
- 番号6：$`\mathrm{row}(\llcorner \mathsf{K}\, s(p) \lrcorner) = \mathrm{row}(s(p)) + 1 \lt \mathrm{row}(s(p)) + 2 = \mathrm{row}(\llcorner \forall x \, s(x) \lrcorner)`$。
- 番号1〜3：$`\llcorner \bot \lrcorner`$ と $`\llcorner a = b \lrcorner`$ の引数の type の列は空、$`\llcorner n \in Y \lrcorner`$ にはパラメータがないので、確かめることはない。

段階2c（[論理式の読み](#reading)）：

<a id="reading"></a>定義（論理式の読み）：論理式 $`A`$ と、割り当て $`\eta`$（$`A`$ の各自由変数に、その[変数](03-z2-proof.md#variable)と同じ種類の要素を値として与える関数）について、type $`[\![A]\!]`$ を $`A`$ の構成についての再帰で定める。

- $`[\![\bot]\!] = \llcorner \bot \lrcorner`$、$`[\![\top]\!] = \llcorner \mathsf{P}(\bot, \bot) \lrcorner`$。
- [原子論理式](03-z2-proof.md#atomic)（段階1の Z₂ の言語の定義） $`t \in X`$、$`t = u`$、$`X = Y`$ は、[項](03-z2-proof.md#term)を $`\eta`$ で要素に変えた type $`\llcorner n \in Y \lrcorner`$、$`\llcorner a = b \lrcorner`$ にする。
- $`[\![A \to B]\!] = \llcorner \mathsf{P}([\![A]\!], [\![B]\!]) \lrcorner`$、$`[\![\lnot A]\!] = \llcorner \mathsf{P}([\![A]\!], \bot) \lrcorner`$。
- $`[\![\forall x \, A]\!] = \llcorner \forall x \, [\![A]\!] \lrcorner`$。これは番号6の type $`(k, s)`$ で、$`k`$ は $`x`$ の種類、$`s(p)`$ は、$`\eta`$ の $`x`$ での値を $`p`$ に変えた割り当てで読んだ $`[\![A]\!]`$ である。
- $`\land`$、$`\lor`$、$`\leftrightarrow`$、$`\exists`$ は、次の論理式に書き直してから読む：$`A \land B`$ は $`\lnot (A \to \lnot B)`$、$`A \lor B`$ は $`\lnot A \to \lnot \lnot B`$、$`A \leftrightarrow B`$ は $`(A \to B) \land (B \to A)`$、$`\exists x \, A`$ は $`\lnot \forall x \, \lnot A`$。

例7（項を $`\eta`$ で要素に変える）：$`\eta(x) = 3`$、$`\eta(X) = \lbrace 0, 2, 4, \ldots \rbrace`$（偶数全体）、$`\eta(Y) = \lbrace 1, 3, 5, \ldots \rbrace`$（奇数全体）とする。項は次の要素に変わる。

| 項 | 要素 | 計算 |
|---|---|---|
| $`0`$ | $`0`$ | 記号 $`0`$ は数 $`0`$ にする |
| $`x`$ | $`3`$ | 変数は $`\eta`$ の値にする：$`\eta(x) = 3`$ |
| $`S 0`$ | $`1`$ | $`S`$ は $`+1`$ にする：$`0 + 1`$ |
| $`S S 0`$ | $`2`$ | $`(0 + 1) + 1`$ |
| $`x + S 0`$ | $`4`$ | $`+`$ は足し算にする：$`3 + 1`$ |
| $`(x \cdot x) + S 0`$ | $`10`$ | $`\cdot`$ は掛け算にする：$`3 \cdot 3 + 1`$ |
| $`X`$ | $`\lbrace 0, 2, 4, \ldots \rbrace`$ | 変数は $`\eta`$ の値にする：$`\eta(X)`$ |

よって、原子論理式の読みは次の type になる。

| 原子論理式 | type |
|---|---|
| $`x + S 0 \in X`$ | $`\llcorner 4 \in \lbrace 0, 2, 4, \ldots \rbrace \lrcorner`$ |
| $`S S 0 = x`$ | $`\llcorner 2 = 3 \lrcorner`$ |
| $`x = S S S 0`$ | $`\llcorner 3 = 3 \lrcorner`$ |
| $`X = Y`$ | $`\llcorner \lbrace 0, 2, 4, \ldots \rbrace = \lbrace 1, 3, 5, \ldots \rbrace \lrcorner`$ |

原子論理式の読みは番号2、3の type なので、その row は $`\eta`$ によらず $`0`$ である。$`[\![\bot]\!]`$ と $`[\![\top]\!]`$ の row も $`\eta`$ によらない。番号4〜6の row の式は、使う type の row だけで決まる。よって、$`A`$ の構成についての帰納法で、$`\mathrm{row}([\![A]\!])`$ は $`\eta`$ によらない。特に $`\forall`$ の読みで $`\mathrm{row}(s(p))`$ は $`p`$ によらないので、番号6の条件を満たす。

<a id="ex8"></a>例8（type と row）：[例5](03-z2-proof.md#ex5)の論理式で、$`\eta(X) = Y`$ とする。

- $`[\![0 \in X]\!] = \llcorner 0 \in Y \lrcorner`$ で、row は $`0`$。
- $`[\![0 \in X \to 0 \in X]\!] = \llcorner \mathsf{P}(0 \in Y, 0 \in Y) \lrcorner`$ で、row は $`\max(0, 0 + 1) + 1 = 2`$。パラメータは $`\bullet`$ だけで、引数の type は $`[\llcorner 0 \in Y \lrcorner, \llcorner \mathsf{K}\,(0 \in Y) \lrcorner]`$、row は $`0`$ と $`1`$。
- $`[\![\forall X \, (0 \in X \to 0 \in X)]\!]`$ は番号6の type $`(k, s)`$ で、$`k`$ は集合、$`s(Y) = \llcorner \mathsf{P}(0 \in Y, 0 \in Y) \lrcorner`$。row は $`2 + 2 = 4`$。

これは上の定義から手で計算した。

koteitan 理解ライン

---
