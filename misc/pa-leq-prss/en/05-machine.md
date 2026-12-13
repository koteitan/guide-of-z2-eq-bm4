[←← Root](../README.md) | [← Previous](04-calculus.md) | [English](05-machine.md) | [Japanese](../ja/05-machine.md) | [Next →](06-descent.md)

# 5. Executions and embedding

Prerequisites

| Chapter | Terms used here |
|---|---|
| [1 PrSS](01-prss.md) | parent, ancestor $`\prec_0`$, expansion, bad root, bad part, copy, seed $`T_h`$, generated sequence $`\mathcal G`$, the PrSS order |
| [3 Main theorem and the shape of the proof](03-main.md) | Theorem 2, Lemma 1 |
| [4 Turning derivations into programs](04-calculus.md) | type, rank, Property 1, program, value, configuration, step, context of a configuration, token, oracle, Property 2, challenger, $`V`$, $`c_D`$ |
| [Main guide 1 BM4](../../../1st/en/01-bm4.md) | parent $`\mathrm{par}_k`$, ancestor $`\prec_k`$, expansion |
| [Main guide 6 BM4 lower bound 2](../../../1st/en/06-bm4-lower-machine.md) | record, active column, pivot, call expansion, Lemma 2, Theorem 1 |

This chapter defines the executions of the program $`c_D`$ of [chapter 4](04-calculus.md#44-the-challenger) (section 5.1). It states Proposition 1, which assigns sequences of PrSS to executions (section 5.2). [Chapter 6](06-descent.md) proves Proposition 1. Using Proposition 1, it proves [Theorem 2 of chapter 3](03-main.md#33-shape-of-the-prss-lower-bound) (section 5.3). Finally, it gives the reason why Proposition 1 cannot be shown by the method of the main guide (section 5.4).

Below, $`\lt`$ is the PrSS order, and $`\le`$ means "equal or $`\lt`$". Let $`R := \prec_\varphi`$.

## 5.1 Executions

**Definition 1 (executions).** The **initial configuration** is $`K_0 := \langle c_D, [\,] \rangle`$. Its context is empty.

- An **execution** $`\rho`$ is a finite sequence of steps $`K_0 \to K_1 \to \cdots \to K_j`$ that starts from $`K_0`$. For a step of $`\mathtt{first}`$ or $`\mathtt{next}`$, the execution also includes its answer. We call $`j`$ the length of $`\rho`$.
- The context of each configuration is determined step by step, as written after [Definition 6 of chapter 4](04-calculus.md#42-programs-and-values). The context of $`K_0`$ is empty.
- We write $`\mathrm{rep}(\rho)`$ for the set of the oracle's answers in the steps of an execution $`\rho`$.
- The execution obtained by appending to $`\rho`$ a step from the last configuration of $`\rho`$ is called the execution that **extends $`\rho`$ by one step**.

**Lemma 1 (the numbers of tokens are past answers).** Let $`\rho`$ be an execution, let $`\langle Q, \varepsilon \rangle`$ be its last configuration, and let $`\Gamma`$ be the context of that configuration.

1. If $`\Gamma(i) = \llcorner n \in P \lrcorner`$, then $`n \in \mathrm{rep}(\rho)`$.
2. Let $`(\Delta, \vec w, g, C)`$ be a value in $`\varepsilon`$ or a value captured by such a value (including values reached by following captures repeatedly). If $`\Delta(i) = \llcorner n \in P \lrcorner`$, then $`n \in \mathrm{rep}(\rho)`$.

**Proof.** By induction on the length of $`\rho`$. In $`K_0`$, both the context and $`\varepsilon`$ are empty. We check each step as follows.

- $`\mathtt{call}\ f\ p\ \vec x`$: The new context is $`\mathrm{args}(t, p) \frown \Delta = \Gamma(\vec x) \frown \Delta`$. The entries of $`\Gamma(\vec x)`$ satisfy the condition by 1, and the entries of $`\Delta`$ satisfy it by 2. Each value of the new $`\varepsilon`$ is an old value or a value captured by an old value.
- $`\mathtt{alloc}`$ and $`\mathtt{allocBatch}`$: The added type $`t`$ is not of the form $`\llcorner n \in P \lrcorner`$. The entries of the context $`\Gamma(\vec y)`$ or $`\Gamma_i(\vec y_i)`$ of a new value satisfy the condition by 1.
- $`\mathtt{first}`$ and $`\mathtt{next}`$: The added type is $`\llcorner y \in P \lrcorner`$, and $`y`$ is the answer of this step. The context of the added value $`\mathbf 0`$ is empty. $`\square`$

## 5.2 One-step descent

**Proposition 1 (one-step descent in PrSS).** There are a natural number $`h`$ and an assignment of a generated sequence $`\mathrm{arr}(\rho) \in \mathcal G`$ to each execution $`\rho`$ from $`c_D`$ such that the following hold.

1. For the execution $`\rho_0`$ of length 0, $`\mathrm{arr}(\rho_0) \lt T_h`$.
2. For an execution $`\rho'`$ that extends an execution $`\rho`$ by one step, $`\mathrm{arr}(\rho') \lt \mathrm{arr}(\rho)`$.

[Theorem 3 of chapter 6](06-descent.md#69-proposition-1) proves Proposition 1 with $`h := V + 3`$. This section and section 5.3 use only the fact that Proposition 1 holds.

For the $`c_D`$ of Z₂, [chapter 6 of the main guide](../../../1st/en/06-bm4-lower-machine.md) shows the claim obtained from Proposition 1 by replacing PrSS with BM4 and $`T_h`$ with $`E_{V+3}`$ (Theorem 1 and Property 1 of chapter 6 of the main guide). The arrays used there have $`V+2`$ rows.

The following property restates what Proposition 1 claims. For a generated sequence $`A`$, let $`\mathrm{ord}(A) := \mathrm{otp}(\{A' \in \mathcal G \mid A' \lt A\}, \lt)`$.

**Property 1 (a restatement of Proposition 1).** For a natural number $`h`$, the following two are equivalent.

1. Proposition 1 holds with this $`h`$.
2. There is no infinite sequence of executions in which each execution extends the previous execution by one step. Moreover, for the height $`\mathrm{ht}`$ of executions defined by the following recursion, $`\mathrm{ht}(\rho_0) \lt \mathrm{ord}(T_h)`$.

```math
\mathrm{ht}(\rho) := \sup \{ \mathrm{ht}(\rho') + 1 \mid \rho' \text{ extends } \rho \text{ by one step} \}
```

**Proof.**

- 1 ⇒ 2: If $`A \lt A'`$, then $`\mathrm{ord}(A) \lt \mathrm{ord}(A')`$. At each step, $`\mathrm{ord}(\mathrm{arr}(\rho))`$ strictly decreases, so there is no infinite sequence. Hence $`\mathrm{ht}`$ is defined by a well-founded recursion. We show $`\mathrm{ht}(\rho) \le \mathrm{ord}(\mathrm{arr}(\rho))`$ by induction along the recursion that defines $`\mathrm{ht}`$. For a $`\rho'`$ that extends it by one step, $`\mathrm{ht}(\rho') + 1 \le \mathrm{ord}(\mathrm{arr}(\rho')) + 1 \le \mathrm{ord}(\mathrm{arr}(\rho))`$. Hence $`\mathrm{ht}(\rho_0) \le \mathrm{ord}(\mathrm{arr}(\rho_0)) \lt \mathrm{ord}(T_h)`$.
- 2 ⇒ 1: When $`\rho`$ is extended by one step, $`\mathrm{ht}`$ strictly decreases. So $`\mathrm{ht}(\rho) \le \mathrm{ht}(\rho_0) \lt \mathrm{ord}(T_h)`$ for every execution. The initial segment below $`T_h`$ is a well-order, and its order type is $`\mathrm{ord}(T_h)`$. Hence there is exactly one $`A \lt T_h`$ that satisfies $`\mathrm{ord}(A) = \mathrm{ht}(\rho)`$. We let $`\mathrm{arr}(\rho)`$ be this sequence. When an execution is extended by one step, $`\mathrm{ht}`$ decreases, so $`\mathrm{arr}`$ also decreases. $`\square`$

That is, Proposition 1 is the claim that "every execution of $`c_D`$ is finite, and the height of the tree of executions is smaller than the order type below $`T_h`$ in PrSS". The machine of the main guide is a mechanism that bounds this height by arrays of BM4. Chapter 6 bounds this height by an ordinal evaluation, and it compares the evaluation with the seeds of PrSS.

## 5.3 Ranking and embedding

A sequence of numbers $`(x_0, x_1, \ldots, x_m)`$ is a **descending sequence** if $`R(x_i, x_{i+1})`$ for $`i \lt m`$.

**Definition 2 (ranking).** We use the $`h`$ and the $`\mathrm{arr}`$ of Proposition 1. Let $`\mathrm{reach}(x, A)`$ mean that there exist a descending sequence $`(x, x_1, \ldots, x_m)`$ and an execution $`\rho`$ that satisfy the following.

- $`\mathrm{rep}(\rho) \subseteq \{x, x_1, \ldots, x_m\}`$.
- $`\mathrm{arr}(\rho) = A`$.

Let $`f(x)`$ be the least $`A`$ in the PrSS order such that $`\mathrm{reach}(x, A)`$ holds.

The execution $`\rho_0`$ of length 0 satisfies $`\mathrm{rep}(\rho_0) = \emptyset`$, so $`\mathrm{reach}(x, \mathrm{arr}(\rho_0))`$ holds. Hence the least one exists by [Lemma 1 of chapter 3](03-main.md#32-preliminaries-on-prss). Every $`f(x)`$ is at most $`\mathrm{arr}(\rho_0)`$, so it is smaller than $`T_h`$ by item 1 of Proposition 1.

**Lemma 2.** If $`R(y, x)`$, then $`f(y) \lt f(x)`$.

**Proof.** Take a descending sequence $`(x, x_1, \ldots, x_m)`$ and an execution $`\rho`$ that give $`f(x)`$. Let $`\langle Q, \varepsilon \rangle`$ be the last configuration of $`\rho`$. The sequence $`(y, x, x_1, \ldots, x_m)`$ is also a descending sequence. For the command of $`Q`$, we choose the following answer.

- $`\mathtt{first}`$: the answer $`y`$.
- $`\mathtt{next}\ R\ x'\ \mathit{tok}`$: In the context, the type of $`\mathit{tok}`$ is $`\llcorner x' \in P \lrcorner`$. By item 1 of Lemma 1, $`x' \in \mathrm{rep}(\rho) \subseteq \{x, x_1, \ldots, x_m\}`$. If $`x' = x`$, the answer is $`y`$. If $`x' = x_i`$, the answer is the element one before $`x_i`$ in the sequence $`(y, x, x_1, \ldots, x_m)`$. Either answer satisfies $`R(\cdot, x')`$.
- Other commands: the unique step. This step exists by [item 3 of Property 2 of chapter 4](04-calculus.md#42-programs-and-values).

Let $`\rho'`$ be the execution that extends $`\rho`$ by this step. Every answer lies in $`\{y, x, x_1, \ldots, x_m\}`$, so $`\mathrm{reach}(y, \mathrm{arr}(\rho'))`$ holds. By item 2 of Proposition 1, $`f(y) \le \mathrm{arr}(\rho') \lt \mathrm{arr}(\rho) = f(x)`$. $`\square`$

**Theorem 1 ([Theorem 2 of chapter 3](03-main.md#33-shape-of-the-prss-lower-bound)).** $`f`$ is injective, and for all $`x, y`$, $`x \prec_\varphi y \iff f(x) \lt f(y)`$.

**Proof.** "$`\Rightarrow`$" is Lemma 2. "$`\Leftarrow`$": suppose that $`f(x) \lt f(y)`$. If $`x = y`$, then $`f(x) \lt f(x)`$, which contradicts well-foundedness. If $`y \prec_\varphi x`$, then $`f(y) \lt f(x)`$, and by transitivity $`f(x) \lt f(x)`$. By condition 3 (trichotomy) of a [presentation](02-pa.md#24-the-minimum-principle-and-presentations), $`x \prec_\varphi y`$. Injectivity: if $`x \ne y`$, then $`x \prec_\varphi y`$ or $`y \prec_\varphi x`$ by trichotomy, and $`f(x) \ne f(y)`$ by Lemma 2. $`\square`$

As in the main guide, this proof does not use the transitivity of $`\prec_\varphi`$. The well-ordering of PrSS is used for taking a least element (the definition of $`f`$) and for refuting $`f(x) \lt f(x)`$. Proposition 1 is used for the last inequality $`\mathrm{arr}(\rho') \lt \mathrm{arr}(\rho)`$ of Lemma 2.

## 5.4 Why Proposition 1 cannot be shown by the method of the main guide

In chapter 6 of the main guide, the BM4 array itself is the heap.

- A value created by the machine (a **record**) is placed on a column of the array. A reference to a value of type $`u`$ is represented by the ancestor relation in row $`\mathrm{row}(u)`$ ([Definition 2 of chapter 6 of the main guide](../../../1st/en/06-bm4-lower-machine.md#61-worlds-and-the-heap)). $`\mathrm{row}(u)`$ corresponds to the rank $`\mathrm{rk}(u)`$ of this document.
- When a value of type $`t`$ is called, the column $`b`$ of the record of that value is made the **pivot** of the active column $`a`$ in row $`r := \mathrm{row}(t)`$. Being the pivot means that $`b = \mathrm{par}_r(a)`$ and $`a`$ has no parent in any row above $`r`$.
- Then the **call expansion** $`M' := (M \upharpoonright a)[e+2]`$ is performed. The new active column is the first column of the copy $`B_1`$ ([Definition 5 of chapter 6 of the main guide](../../../1st/en/06-bm4-lower-machine.md#62-geometry-of-calls)).
- The ranks of the arguments are smaller than $`r`$ ([Property 1 of chapter 4](04-calculus.md#41-types-and-ranks)). The arguments are visible from the new active column as ancestors in rows $`k \lt r`$ (item 2 of Lemma 2 of chapter 6 of the main guide). The values captured by the called value are visible in all rows (item 3 of the same lemma).

This mechanism uses the fact that one column has different ancestors in different rows. The only ancestor relation of a PrSS sequence is $`\prec_0`$. By the following two properties, arguments cannot be passed with one row.

**Property 2.** In a sequence $`A`$, if $`b \lt i \lt a`$ and $`b = \mathrm{par}(a)`$, then $`i`$ is not an ancestor of $`a`$.

**Proof.** If $`i \prec_0 a`$, then $`a_i \lt a_a`$. Since $`\mathrm{par}(a)`$ is the largest $`j`$ with $`j \lt a`$ and $`a_j \lt a_a`$, we get $`\mathrm{par}(a) \ge i \gt b`$, which contradicts the assumption. $`\square`$

**Property 3.** Suppose that the last index $`c`$ of $`A`$ has a parent $`b`$, and let $`n \ge 1`$. The term at index $`c`$ of $`A[n]`$ is the first term $`a_b`$ of the copy $`B_1`$. The ancestors of index $`c`$ in $`A[n]`$ are the same as the ancestors of $`b`$ in $`A`$.

**Proof.** If $`b \lt i \lt c`$, then $`a_i \ge a_c`$. This is because $`b`$ is the largest $`j \lt c`$ with $`a_j \lt a_c`$. Hence $`a_i \ge a_c \gt a_b`$. The indices $`b`$ to $`c - 1`$ of $`A[n]`$ hold $`B_0`$, and its terms are at least $`a_b`$. Therefore the parent of index $`c`$ in $`A[n]`$ is the largest $`j \lt b`$ with $`a_j \lt a_b`$, that is, $`\mathrm{par}(b)`$ in $`A`$. The part before index $`b`$ is the same as in $`A`$, so the further ancestors are also the same. $`\square`$

If a call of the main guide is performed with one row, the following happens. Suppose that the record $`b`$ of the called value is made the parent of the active column $`a`$. Then, by Property 2, the arguments placed after $`b`$ are not ancestors of $`a`$. After the call expansion, by Property 3, no term of the bad part $`B_0`$ is an ancestor of the new active column. In either case, the arguments are not visible from the called side.

**Example 3 (PrSS).** Let $`A = (0,1,2,2)`$. Let the record of the called value be index 1, let the argument be index 2, and let the active index be 3.

- $`\mathrm{par}(3) = 1`$. The ancestors of index 3 are 1 and 0, and the argument index 2 is not an ancestor.
- The call expansion is $`A[2] = (0,1,2,1,2,1,2)`$ ([Example 1 of chapter 1](01-prss.md#11-sequences-and-expansion)).
- The term at the new active index 3 is 1, and its only ancestor is index 0.

We computed this by hand and also checked it with a program.

**Example 4 (BM4, 2 rows).** Let $`M = (0,0)(1,1)(2,2)(3,2)`$. Let the record of the called value be column 1, let the argument be column 2, and let the active column be 3. $`M`$ is the expansion of $`E_3[3] = (0,0)(1,1)(2,2)(3,3)`$ by $`[1]`$, so it is a generated array.

- The parent of column 3 is $`\mathrm{par}_0(3) = 2`$ in row 0 and $`\mathrm{par}_1(3) = 1`$ in row 1. Hence column 1 is the pivot of column 3 in row 1. The argument column 2 is an ancestor of column 3 in row 0, and it is not an ancestor in row 1.
- The call expansion is $`M[2] = (0,0)(1,1)(2,2)(3,1)(4,2)(5,1)(6,2)`$. The bad root is column 1, $`G = (0,0)`$, $`B_0 = (1,1)(2,2)`$, and the increment is $`(2,1)`$. Only the entries in row 0 ascend, and $`B_q = (1+2q, 1)(2+2q, 2)`$.
- The new active column 3 is $`(3,1)`$. Its ancestors in row 0 are 2, 1 and 0, so the argument column 2 is visible. Its only ancestor in row 1 is column 0. This is the same as the row-1 ancestor of column 1 in $`M`$.

We computed this by hand from Definition 4 of chapter 1 of the main guide. We also checked it with a program that carries out Definition 4 as it is written.

In Example 4, the argument (rank 0) is visible in row 0, and the captured value is visible in row 1. The PrSS of Example 3 has only row 0, so it cannot do the same. The machine of the main guide uses one row for each rank $`0, \ldots, V`$ of types, and it also uses row $`V+1`$ for fuel. Hence, to execute the $`c_D`$ of PA on the machine of the main guide, arrays with $`V+2`$ rows are needed as well. What the method of the main guide gives as it is, is an embedding into BM4 below $`E_{V+3}`$, not below $`T_h`$.

To show Proposition 1, a method other than making the arguments visible through the ancestor relation is needed. [Chapter 6](06-descent.md) shows Proposition 1 by assigning ordinal evaluations to configurations and by lowering the level of the evaluation one rank of types at a time. The following known results are related. Chapter 6 does not use them.

- W. A. Howard, Assignment of ordinals to terms for primitive recursive functionals of finite type, in: Intuitionism and Proof Theory (J. Myhill, A. Kino, R. E. Vesley eds.), North-Holland, 1970, pp. 443–458. Howard assigned ordinals smaller than $`\varepsilon_0`$ to the terms of Gödel's system T (in combinator form), so that the ordinal decreases at each reduction step.
- G. Wilken, A. Weiermann, Derivation lengths classification of Gödel's T extending Howard's assignment, Logical Methods in Computer Science 8(1:19), 2012 ([arXiv:1203.0115](https://arxiv.org/abs/1203.0115)). Based on Howard's assignment, they studied the lengths of reductions of T in λ form.

## Use in this repository

| Used in | Terms used |
|---|---|
| [3 Main theorem and the shape of the proof](03-main.md) | Proposition 1, Theorem 1 |
| [6 Proof of the one-step descent](06-descent.md) | initial configuration $`K_0`$, execution, extending by one step, Proposition 1, $`\mathrm{ord}`$, $`\mathrm{ht}`$, Property 1 |
| README "What this document shows" | Proposition 1, Property 1, Theorem 1, section 5.4 |
