[←← Root](../README.md) | [← Previous](04-bm4-wo.md) | [English](05-upper-calculus.md) | [Japanese](../ja/05-upper-calculus.md) | [Next →](06-upper-machine.md)

# 5. Upper bound 1: turning derivations into programs

Prerequisites

| Chapter | Terms used here |
|---|---|
| [2 Z₂](02-z2.md) | language, axioms of Z₂, logical axioms, derivation, standard model $`\mathbb N_2`$, $`\mathrm{Min}(\varphi)`$, presentation |
| [3 Main theorem and the shape of the proof](03-main.md) | Theorem 2 |

Chapters 5 and 6 prove [Theorem 2 of chapter 3](03-main.md#33-shape-of-the-upper-bound) (the upper bound). Fix a [presentation](02-z2.md#25-the-minimum-principle-and-presentations) $`\varphi`$ and a [derivation](02-z2.md#23-proof-system) $`D : \mathrm{Z}_2 \vdash \mathrm{Min}(\varphi)`$ of its [minimum principle](02-z2.md#25-the-minimum-principle-and-presentations). The plan is as follows.

1. Turn $`D`$ into a typed program (this chapter).
2. Connect that program with an opponent that tries to refute $`\mathrm{Min}(\varphi)`$ (the challenger) (section 5.5 of this chapter).
3. Run the connected program on a machine. A state of the machine holds a BM4 array. At each step the array strictly decreases in the [BM4 order](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-order) (chapter 6).
4. From the decreasing arrays, build an order embedding of $`(\mathbb N, \prec_\varphi)`$ into BM4 (chapter 6).

All arguments of these two chapters take place in the [standard model](02-z2.md#24-models) $`\mathbb N_2`$. The set domain of $`\mathbb N_2`$ is the collection $`\mathcal P(\mathbb N)`$ of all subsets of $`\mathbb N`$ ([Definition 7 of chapter 2](02-z2.md#24-models)).

## 5.1 Removing extensionality

**Definition 1 (pointwise equality).** For set terms $`X, Y`$, let $`X \doteq Y := \forall n \, (n \in X \leftrightarrow n \in Y)`$. The **translation** $`A^{\doteq}`$ of a formula $`A`$ is the formula obtained by replacing every set equation $`X = Y`$ with $`X \doteq Y`$.

**Property 1.** If $`D : \mathrm{Z}_2 \vdash \sigma`$, then there is a derivation $`D' : \mathrm{Z}_2 \vdash \sigma^{\doteq}`$ that does not use the [axiom of extensionality](02-z2.md#22-axioms).

**Proof sketch.** Use induction on $`D`$.

- The translation of the axiom of extensionality is $`\forall X \, \forall Y \, (X \doteq Y \to X \doteq Y)`$. It is derivable by logic alone.
- The translation of the substitution axiom (E1) for set equations is derivable by induction on the construction of formulas, by transporting along $`\doteq`$.
- The translation of every other axiom is again an axiom of Z₂. The rules commute with the translation. $`\square`$

Since $`\varphi`$ is [arithmetical](02-z2.md#21-language), $`\mathrm{Min}(\varphi)`$ contains no set equation. Hence $`\mathrm{Min}(\varphi)^{\doteq} = \mathrm{Min}(\varphi)`$. So we may replace $`D`$ with a derivation that does not use extensionality.

## 5.2 Types and rows

A value of a program is a procedure that does something when it is called. A value never "returns an answer". A value also receives, as a value, the recipient of its answer. A value that receives an answer is called a **continuation**. This style of writing is called continuation-passing style (CPS).

**Definition 2 (types).** We define types and their **row** $`\mathrm{row}`$ as follows. Let $`\mathrm{ar}(r, s) := \max(r, s+1) + 1`$.

| Type | Row | Reading |
|---|---|---|
| $`\bot`$ | $`0`$ | false |
| $`n \in X`$ | $`0`$ | atom. Its values are called "tokens". They cannot be called |
| $`a = b`$ | $`0`$ | atom |
| $`\mathsf K \, t`$ | $`\mathrm{row}(t) + 1`$ | continuation that receives a value of $`t`$ |
| $`\mathsf P(t, u)`$ | $`\mathrm{ar}(\mathrm{row}(t), \mathrm{row}(u))`$ | procedure that receives a value of $`t`$ and a continuation of $`\mathsf K\,u`$ |
| $`\forall x \, t(x)`$ | $`r + 2`$ (the row of $`t(x)`$ is $`r`$) | procedure that receives an element $`p`$ and a continuation of $`\mathsf K\,t(p)`$ |

$`n`$ is a number, $`X`$ is a set, and $`a, b`$ are values of the same sort.

**Definition 3 (arguments of a call).** We define the sequence $`\mathrm{args}(t)`$ of the types of the arguments that are passed when a value of type $`t`$ is called, as follows.

- $`\bot`$: no arguments.
- $`\mathsf K\,u`$: $`[u]`$.
- $`\mathsf P(t, u)`$: $`[t, \mathsf K\,u]`$.
- $`\forall x \, t(x)`$: $`[\mathsf K\,t(p)]`$, together with an element $`p`$.
- $`a = b`$: it can be called only when a proof of $`a \ne b`$ is supplied. No arguments.
- $`n \in X`$: it cannot be called.

**Property 2.** Every type in $`\mathrm{args}(t)`$ has a row strictly smaller than $`\mathrm{row}(t)`$.

**Proof.** We have $`\mathrm{row}(u) \lt \mathrm{row}(u) + 1`$. For $`\mathsf P(t, u)`$, we have $`\mathrm{row}(t) \lt \mathrm{ar}`$ and $`\mathrm{row}(\mathsf K\,u) = \mathrm{row}(u) + 1 \lt \mathrm{ar}`$. For $`\forall`$, we have $`r + 1 \lt r + 2`$. $`\square`$

**Definition 4 (reading of formulas).** For a formula $`A`$ and an assignment $`\eta`$ of values to its free variables, we define the type $`[\![A]\!]`$ as follows.

- $`[\![\bot]\!] = \bot`$ and $`[\![\top]\!] = \mathsf P(\bot, \bot)`$. For atoms $`t \in u`$ and $`t = u`$, the type is the type of the atom whose terms are evaluated by $`\eta`$.
- $`[\![\lnot A]\!] = \mathsf P([\![A]\!], \bot)`$ and $`[\![A \to B]\!] = \mathsf P([\![A]\!], [\![B]\!])`$.
- $`[\![A \land B]\!] = \lnot (A \to \lnot B)`$ and $`[\![A \lor B]\!] = \lnot A \to \lnot\lnot B`$, where each right side stands for its reading. $`[\![A \leftrightarrow B]\!]`$ is the reading of the $`\land`$ of the two implications.
- $`[\![\forall x \, A]\!] = \forall x \, [\![A]\!]`$ and $`[\![\exists x \, A]\!] = \lnot \forall x \, \lnot A`$, where the right side of the second equation stands for its reading.

$`\mathrm{rk}(A) := \mathrm{row}([\![A]\!])`$ is called the **rank** of $`A`$. Atoms have rank 0. We have $`\mathrm{rk}(A \to B) = \mathrm{ar}(\mathrm{rk}\,A, \mathrm{rk}\,B)`$ and $`\mathrm{rk}(\forall x \, A) = \mathrm{rk}(A) + 2`$. The reading commutes with substitution.

**Example 1.** Let $`r := \mathrm{rk}(\varphi)`$. The ranks of the parts of $`\mathrm{Min}(\varphi)`$ are as follows.

| Formula | Rank |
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

We computed this table by hand from Definition 4. For example, the rank of $`\lnot A`$ is $`\max(\mathrm{rk}\,A, 1) + 1`$, and the rank of $`\exists x \, A`$ is $`\max(\mathrm{rk}\,A, 1) + 4`$.

## 5.3 Commands

**Definition 5 (programs).** A program has a sequence $`\Gamma`$ of variable types (the context), a row bound $`V`$, and a **depth** $`d`$. A program begins with one of the following commands. Every type has row at most $`V`$.

| Command | Action | Depth |
|---|---|---|
| $`\mathtt{call}\ f\ p\ \vec x`$ | calls a value $`f`$ of type $`t`$ with an element $`p`$ and arguments $`\vec x : \mathrm{args}(t)`$ | any $`d`$ |
| $`\mathtt{alloc}`$ | creates one value (a body and a sequence of captured variables) and continues | $`d + 1`$ |
| $`\mathtt{allocBatch}`$ | creates $`n`$ values at once and continues. $`n`$ is arbitrary | $`d + 1`$ |
| $`\mathtt{fresh}\ r\ D`$ | creates a new set name $`Y`$ and a mark that says "$`n \in Y`$ means $`D(n)`$" | $`d + 1`$ |
| $`\mathtt{pack}\ n\ m\ v`$ | makes a token of $`n \in Y`$ from a mark $`m`$ and a value $`v`$ of $`D(n)`$ | $`d + 1`$ |
| $`\mathtt{unpack}\ n\ m\ \mathit{tok}\ k`$ | takes the value of $`D(n)`$ out of a token of $`n \in Y`$ and passes it to the continuation $`k`$ | any $`d`$ |
| $`\mathtt{first}\ Y`$ | asks the oracle for one element of $`Y`$ | $`d + 1`$ |
| $`\mathtt{next}\ R\ x\ \mathit{tok}`$ | asks the oracle for an element $`y`$ of $`Y`$ that satisfies $`R(y, x)`$ | $`d + 1`$ |

- The types of the values created by $`\mathtt{alloc}`$ and the row $`r + 2`$ of the mark of $`\mathtt{fresh}`$ are at most $`V`$.
- The body of a value created by $`\mathtt{alloc}`$ is a program of depth at most $`d`$.
- The rest of the program after $`\mathtt{first}`$ or $`\mathtt{next}`$ receives the oracle's answer $`y`$ and the receipt token $`y \in Y`$ for it.
- The depth is an upper bound on the number of depth-using commands that can be executed before the next $`\mathtt{call}`$ or $`\mathtt{unpack}`$.

Programs have no command that "halts". Every program continues by calling some value. Execution stops only when $`\mathtt{next}`$ has no answer.

## 5.4 Compiling derivations

**Definition 6 (producers).** A **producer** of a formula $`A`$ is a pair of a natural number $`N`$ and the following family of programs. For each $`V, d \ge N`$, each context $`\Gamma`$, and each variable $`k : \mathsf K\,[\![A]\!]`$ of $`\Gamma`$, there is a program with row bound $`V`$ and depth $`d`$. This program passes a value of $`[\![A]\!]`$ to $`k`$. It may, however, call other values on the way. $`N`$ is called the **upper bound** of the producer.

**Theorem 1 (compilation).** From a derivation $`D : \mathrm{Z}_2 \vdash \sigma`$ that does not use extensionality, one can build a producer $`\mathrm{comp}(D)`$ of $`\sigma`$. Its upper bound is determined by recursion on the tree of $`D`$.

**Proof sketch.** We build a producer for each rule of derivations.

- **Modus ponens**: From a producer $`x`$ of $`A`$ and a producer $`f`$ of $`A \to B`$, we build a producer of $`B`$. Suppose that $`k : \mathsf K\,[\![B]\!]`$ is given. With $`\mathtt{alloc}`$, we create a continuation $`\kappa`$ that receives a value $`g`$ of $`[\![A \to B]\!]`$. The body of $`\kappa`$ creates a continuation $`\kappa'`$ that receives a value $`u`$ of $`[\![A]\!]`$ and performs $`\mathtt{call}\ g\ [u, k]`$. Then the body runs the program of $`x`$ with $`\kappa'`$. Finally, we run the program of $`f`$ with $`\kappa`$. The upper bound is the sum of the upper bounds of $`x`$ and $`f`$ and $`\mathrm{rk}(A) + \mathrm{rk}(A \to B) + 4`$.
- **Generalization**: We create a value of $`\forall x \, [\![A]\!]`$. When its body receives an element $`x`$, it runs the program of the premise with the assignment of $`x`$.
- **Substitution, strengthening**: The upper bound does not change. In strengthening, we assign one element of the domain to the variable that is removed.
- **Logical axioms**: The propositional axioms are given by fixed program templates. For example, for $`(\lnot A \to A) \to A`$, the program creates a value $`e : \lnot A`$ that captures the current continuation. When $`e`$ receives a value $`u`$ of $`A`$, it discards its own continuation and passes $`u`$ to the captured continuation. The quantifier axioms and the equality axioms are also given by templates. For the substitution axiom of equality, we split cases in the metatheory by whether $`x = y`$.
- **Arithmetic axioms**: For a type $`t`$ that contains no set, we build by recursion on the construction of $`t`$ a program that creates a value of $`t`$ if $`t`$ is true, and a program that receives a value of $`t`$ and discards it if it is false. The upper bound is $`3\,\mathrm{row}(t) + 2`$. The arithmetic axioms are true in $`\mathbb N`$, so we use the first program.
- **Induction**: We create a value of $`\forall X \, ((0 \in X \land \forall i \, (i \in X \to i+1 \in X)) \to \forall n \, n \in X)`$. The body at an element $`n`$ creates $`n`$ continuations $`\kappa_0, \ldots, \kappa_{n-1}`$ with one $`\mathtt{allocBatch}`$. $`\kappa_i`$ receives a token of $`i \in X`$. It uses the induction step and passes a token of $`i+1 \in X`$ to $`\kappa_{i+1}`$. $`\kappa_n`$ is the given continuation. The depth is 2, independently of $`n`$.
- **Comprehension**: We create a value of $`\exists X \, \forall n \, (n \in X \leftrightarrow D(n))`$. With $`\mathtt{fresh}\ r\ D`$, we create a name $`Y`$ and a mark $`m`$. $`n \in Y \to D(n)`$ is given by $`\mathtt{unpack}`$, and $`D(n) \to n \in Y`$ is given by $`\mathtt{pack}`$. The parameters are closed by generalization. $`\square`$

**[Explanation]** The reading $`[\![\cdot]\!]`$ is a double-negation translation. The axioms of classical logic are realized by capturing continuations. The only evidence that something is an element of a name $`Y`$ is a token. Tokens cannot be called. Extensionality is removed because a value of extensionality would have to produce $`\bot`$ from evidence that consists of tokens.

## 5.5 The challenger

Let $`R`$ be a relation on $`\mathbb N`$ that satisfies $`R(y, x) \Rightarrow \mathbb N_2 \models \varphi(y, x)`$. In chapter 6 we take $`R := \prec_\varphi`$.

**Definition 7 (the challenger).** Reserve one name $`P`$. The **challenger** is a continuation that receives a value $`\mu`$ of $`[\![\mathrm{Min}(\varphi)]\!]`$ and does the following.

1. It specializes $`\mu`$ at $`X = P`$.
2. With $`\mathtt{first}\ P`$, it receives $`x_0`$ and a token $`x_0 \in P`$ from the oracle. With these it builds a value of $`\exists n \, (n \in P)`$ and passes it to $`\mu`$.
3. The proof sends back, for some $`x`$, a pair of a token $`x \in P`$ and a value $`\nu`$ of "$`x`$ is minimal". With $`\mathtt{next}\ R\ x`$, the challenger receives $`y`$ (with $`R(y, x)`$) and a token $`y \in P`$ from the oracle.
4. By $`R(y, x)`$, $`\varphi(y, x)`$ is true. It builds a value of $`[\![\varphi(y, x)]\!]`$ by the same method as for the arithmetic axioms. It specializes $`\nu`$ at $`y`$ and applies the result to that value, and it obtains a value of $`\lnot\, y \in P`$. It applies this value to the token $`y \in P`$ and reaches a value of $`\bot`$.

**Definition 8 (the row bound).**

```math
V := N(\mathrm{comp}(D)) + 3\,\mathrm{rk}(\varphi) + 2 + \mathrm{rk}(\varphi) + 64
```

We run the program of the producer $`\mathrm{comp}(D)`$ with the challenger as the continuation and with depth $`V`$. We combine this into one program $`c_D`$ with the empty context, row bound $`V`$, and depth $`V + 1`$.

$`V`$ is determined by $`D`$ and $`\varphi`$ alone. It does not depend on the oracle's answers.

To keep answering the challenger's $`\mathtt{next}`$ is to keep claiming that $`P`$ is an infinite descending sequence of $`R`$. The proof of $`\mathrm{Min}(\varphi)`$ eventually claims a minimal element. Each time it does so, the challenger asks for a smaller element. In chapter 6 we show that this execution is accompanied by a descent of BM4 arrays.

## Use in this repository

| Used in | Terms used |
|---|---|
| [6 Upper bound 2](06-upper-machine.md) | type, row, Property 2, command, depth, token, mark, oracle, challenger, $`V`$, $`c_D`$ |
| README "Shape of the proof" | Theorem 1, Definition 7 |
