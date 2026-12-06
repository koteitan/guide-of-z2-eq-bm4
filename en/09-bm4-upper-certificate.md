[←← Root](../README.md) | [← Previous](08-bm4-upper-models.md) | [English](09-bm4-upper-certificate.md) | [Japanese](../ja/09-bm4-upper-certificate.md) | [Next →](10-bm4-upper-soundness.md)

# 9. BM4 upper bound 3: certificates and the checker

Prerequisites

| Chapter | Terms used here |
|---|---|
| [1 BM4](01-bm4.md) | ancestor $`\prec_k`$, expansion, height |
| [2 Z₂](02-z2.md) | arithmetical formula |
| [3 Well-ordering of BM4](03-bm4-wo.md) | label frame, stable representation, finite reflection principle, finite row support, expansion theorem (Theorem 1), Example 2 |
| [8 BM4 upper bound 2](08-bm4-upper-models.md) | pair $`\langle i, x \rangle`$, $`\beta`$ function, diagram $`(w, e)`$, $`\mathrm{Mark}`$ |

Chapter 10 shows that one step of [expansion](01-bm4.md#13-expansion) decreases the upper bound inside each [model](02-z2.md#24-models) of Z₂. For this, we record the inferences made by the proof of the [expansion theorem of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem) as a finite table written in numbers. We call this table a **certificate**. Whether a certificate is correct can be checked by an [arithmetical formula](02-z2.md#21-language). This chapter states the form of certificates and the existence of certificates in $`\mathbb N`$. Their meaning inside models is treated in chapter 10.

## 9.1 Diagrams

**Definition 1 (diagrams).** A **diagram** is a pair of numbers $`(w, e)`$. We call $`w`$ the width and $`e`$ the table of marks.

```math
\mathrm{Mark}(e, k, i, j) :\iff \beta(e, \langle k, \langle i, j \rangle \rangle) = 1
```

$`\mathrm{Mark}(e, k, i, j)`$ is read as "column $`i`$ is a $`k`$-[ancestor](01-bm4.md#12-parents-and-ancestors) of column $`j`$".

**Definition 2 (diagrams of arrays).** A **diagram of height $`h`$** of an array $`A`$ is a pair $`(w, e)`$ with $`w = |A|`$ that satisfies the following for $`k \lt h`$ and $`i, j \lt |A|`$.

```math
\mathrm{Mark}(e, k, i, j) \iff i \prec_k j
```

The marks for $`k \ge h`$ can be anything.

**Example 1.** The diagram of height 2 of $`E_2 = (0,0)(1,1)`$ has width 2 and has the marks $`\mathrm{Mark}(e, 0, 0, 1)`$ and $`\mathrm{Mark}(e, 1, 0, 1)`$. The diagram of height 2 of $`E_2[1] = (0)(1)`$ has width 2 and has only the mark $`\mathrm{Mark}(e', 0, 0, 1)`$. These were computed by hand from the definition.

## 9.2 Labels, requests and items

Everything that appears in a certificate is a number.

**Definition 3 (labels).** We call the following numbers **labels**.

- $`0`$: the upper bound of the original diagram.
- $`\mathrm{col}(i) := S \langle 0, i \rangle`$: column $`i`$ of the original diagram.
- $`\mathrm{img}(r, j) := S \langle 1, \langle \mathrm{key}(r), j \rangle \rangle`$: the $`j`$-th element of the image of request $`r`$.

**Definition 4 (requests).** A **request** is a tuple of numbers $`r = (k, a, b, n, \mathit{lo}, m, \mathit{hi})`$.

- $`k`$ is a row, $`a`$ is the lower end, and $`b`$ is the upper end.
- $`\mathit{lo}`$ is the lower word of length $`n`$, and $`\mathit{hi}`$ is the upper word of length $`m`$. Both are coded with the $`\beta`$ function. We write $`\mathit{lo}_i := \beta(\mathit{lo}, i)`$ and $`\mathit{hi}_j := \beta(\mathit{hi}, j)`$.
- We set $`\mathrm{key}(r) := \langle k, \langle a, \langle b, \langle \langle n, \mathit{lo} \rangle, \langle m, \mathit{hi} \rangle \rangle \rangle \rangle \rangle`$.

A request $`r`$ represents an input $`(m, \alpha, \beta, X, Y)`$ of the [finite reflection principle of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem). The row $`m`$ corresponds to $`k`$, $`\alpha`$ to $`a`$, $`\beta`$ to $`b`$, $`X`$ to $`\mathit{lo}`$, and $`Y`$ to $`\mathit{hi}`$. The image label $`\mathrm{img}(r, j)`$ represents the witness $`g_j`$. An image label contains the whole request in its code. Therefore, however many times the same request is used, it refers to the same image labels.

**Definition 5 (items).** We call the rows of a certificate **items**.

- $`\mathsf F_0(x, y) := \langle 0, \langle 0, \langle x, y \rangle \rangle \rangle`$ is read as "$`x \lt y`$".
- $`\mathsf F_{k+1}(x, y) := \langle 0, \langle k+1, \langle x, y \rangle \rangle \rangle`$ is read as "$`x \lhd_k y`$".
- $`\mathsf R(r) := \langle 1, \mathrm{key}(r) \rangle`$ is read as "request $`r`$ is usable".

**Definition 6 (valid requests).** Let $`K`$ be a collection of items. A request $`r = (k, a, b, n, \mathit{lo}, m, \mathit{hi})`$ is **valid** over $`K`$ if all of the following hold.

1. $`\mathsf F_{k+1}(a, b) \in K`$.
2. $`\mathit{lo}`$ and $`\mathit{hi}`$ are words of lengths $`n`$ and $`m`$.
3. For $`i \lt n`$, $`\mathsf F_0(\mathit{lo}_i, a) \in K`$.
4. For $`j \lt m`$, $`\mathsf F_0(a, \mathit{hi}_j) \in K`$ or $`a = \mathit{hi}_j`$. Also, $`\mathsf F_0(\mathit{hi}_j, b) \in K`$.
5. For $`j \lt m`$, $`\mathrm{img}(r, j)`$ is larger, as a number, than $`a`$, $`b`$, all $`\mathit{lo}_i`$ and all $`\mathit{hi}_i`$.

Condition 5 is a condition only on the sizes of numbers. In $`\mathbb N`$, it holds automatically by $`\langle i, j \rangle \ge i, j`$. It is used in chapter 10, when the values of labels are defined by recursion on the size of codes.

## 9.3 Rules

**Definition 7 (rules).** Fix an original diagram $`(w, e)`$ and a height $`h`$. Let $`K`$ be the collection of items already obtained. Each row of the following table states that the conclusion item may be obtained when the condition holds.

| Name | Condition | Conclusion |
|---|---|---|
| Order | $`i \lt j \lt w`$ | $`\mathsf F_0(\mathrm{col}(i), \mathrm{col}(j))`$ |
| Upper bound | $`i \lt w`$ | $`\mathsf F_0(\mathrm{col}(i), 0)`$ |
| Ancestor | $`k \lt h`$, $`i, j \lt w`$, $`\mathrm{Mark}(e, k, i, j)`$ | $`\mathsf F_{k+1}(\mathrm{col}(i), \mathrm{col}(j))`$ |
| Transitivity | $`\mathsf F_s(x, y) \in K`$, $`\mathsf F_s(y, z) \in K`$ | $`\mathsf F_s(x, z)`$ |
| Forgetting | $`\mathsf F_{k+1}(x, y) \in K`$ | $`\mathsf F_0(x, y)`$ |
| Preparation | $`r`$ is valid over $`K`$ | $`\mathsf R(r)`$ |
| Preceding order | $`\mathsf R(r) \in K`$, $`i \lt n`$, $`j \lt m`$ | $`\mathsf F_0(\mathit{lo}_i, \mathrm{img}(r, j))`$ |
| Image upper bound | $`\mathsf R(r) \in K`$, $`j \lt m`$ | $`\mathsf F_0(\mathrm{img}(r, j), a)`$ |
| Preceding row | $`\mathsf R(r) \in K`$, $`i \lt n`$, $`j \lt m`$, $`\mathsf F_{l+1}(\mathit{lo}_i, \mathit{hi}_j) \in K`$ | $`\mathsf F_{l+1}(\mathit{lo}_i, \mathrm{img}(r, j))`$ |
| Inside | $`\mathsf R(r) \in K`$, $`i, j \lt m`$, $`\mathsf F_s(\mathit{hi}_i, \mathit{hi}_j) \in K`$ | $`\mathsf F_s(\mathrm{img}(r, i), \mathrm{img}(r, j))`$ |
| Boundary | $`\mathsf R(r) \in K`$, $`j \lt m`$, $`l \lt k`$, $`\mathsf F_{l+1}(\mathit{hi}_j, b) \in K`$ | $`\mathsf F_{l+1}(\mathrm{img}(r, j), a)`$ |

In the rows with requests, $`r = (k, a, b, n, \mathit{lo}, m, \mathit{hi})`$.

- The first three are facts that can be read from the representation of the original diagram.
- Transitivity and forgetting are the transitive laws of the [label frame](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem) and $`x \lt_k y \Rightarrow x \lt y`$.
- The last five are the five conditions on the witness in [Definition 4 of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem). In them, $`g_j`$ is replaced by $`\mathrm{img}(r, j)`$.

Every rule uses only facts that hold and derives facts that hold. No negated fact appears.

## 9.4 Tables and acceptance

**Definition 8 (tables).** For numbers $`n`$ and $`p`$, let $`\mathrm{Seen}(p, t, v) :\iff \exists i \lt t \; \beta(p, i) = v`$. $`(n, p)`$ is a **table** for the diagram $`(w, e)`$ and the height $`h`$ if, for every $`i \lt n`$, the item $`\beta(p, i)`$ is obtained by one rule from $`K = \{v \mid \mathrm{Seen}(p, i, v)\}`$. We write this as $`\mathrm{Trace}_{h,w,e}(n, p)`$.

**Definition 9 (conclusions).** We define $`\mathrm{Concl}_{h,w',e'}(n, p, L, b')`$ as follows. Let $`L_i := \beta(L, i)`$.

- $`L`$ is a word of length $`w'`$.
- $`\mathrm{Seen}(p, n, \mathsf F_0(b', 0))`$.
- For $`i \lt w'`$, $`\mathrm{Seen}(p, n, \mathsf F_0(L_i, b'))`$.
- For $`i \lt j \lt w'`$, $`\mathrm{Seen}(p, n, \mathsf F_0(L_i, L_j))`$.
- For $`k \lt h`$ and $`i, j \lt w'`$, if $`\mathrm{Mark}(e', k, i, j)`$, then $`\mathrm{Seen}(p, n, \mathsf F_{k+1}(L_i, L_j))`$.

**Definition 10 (acceptance).**

```math
\mathrm{Acc}(h; w, e; w', e') :\iff \exists n \, \exists p \, \exists L \, \exists b' \, \bigl( \mathrm{Trace}_{h,w,e}(n, p) \land \mathrm{Concl}_{h,w',e'}(n, p, L, b') \bigr)
```

$`\mathrm{Acc}`$ is read as "from the labels that represent the original diagram below the upper bound $`0`$, the rules give labels $`L`$ that represent the target diagram $`(w', e')`$ below the upper bound $`b'`$, and they also give $`b' \lt 0`$".

**Property 1.** $`\mathrm{Acc}(h; w, e; w', e')`$ can be written as a formula with only number quantifiers.

**Proof sketch.** Labels, requests, items, words and tables are all numbers. The conditions of the rules can be written with only equality, the order of numbers $`\exists d \, (x + S d = y)`$, the $`\beta`$ function and number quantifiers. The $`\beta`$ function can be defined with $`+`$, $`\cdot`$ and number quantifiers. $`\square`$

No well-order, no [row relation](08-bm4-upper-models.md#83-transfinite-recursion-inside-a-model-and-row-relations) and no value of a label appears in $`\mathrm{Acc}`$. Choosing the points of the image of a copy needs set quantifiers. A certificate only writes an image with the name $`\mathrm{img}(r, j)`$. It does not choose points. The points are chosen later, inside a model (chapter 10).

## 9.5 Examples

**Example 2.** We make a certificate of height 2 for the two diagrams of Example 1. It writes out the inference of [Example 2 of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem) as it is. Let the requests be the following two. $`()`$ is the word of length 0.

```math
r_1 := (1, \mathrm{col}(0), \mathrm{col}(1), 0, (), 1, (\mathrm{col}(0))), \qquad
r_2 := (1, \mathrm{col}(0), \mathrm{col}(1), 1, (\mathrm{img}(r_1, 0)), 1, (\mathrm{col}(0)))
```

The table has the following 11 rows.

| Row | Item | Rule | Rows used |
|---|---|---|---|
| 0 | $`\mathsf F_0(\mathrm{col}(0), \mathrm{col}(1))`$ | Order | |
| 1 | $`\mathsf F_0(\mathrm{col}(0), 0)`$ | Upper bound | |
| 2 | $`\mathsf F_2(\mathrm{col}(0), \mathrm{col}(1))`$ | Ancestor ($`k = 1`$) | |
| 3 | $`\mathsf F_1(\mathrm{col}(0), \mathrm{col}(1))`$ | Ancestor ($`k = 0`$) | |
| 4 | $`\mathsf R(r_1)`$ | Preparation | 2, 0 |
| 5 | $`\mathsf F_0(\mathrm{img}(r_1, 0), \mathrm{col}(0))`$ | Image upper bound | 4 |
| 6 | $`\mathsf F_1(\mathrm{img}(r_1, 0), \mathrm{col}(0))`$ | Boundary ($`l = 0`$) | 4, 3 |
| 7 | $`\mathsf R(r_2)`$ | Preparation | 2, 5, 0 |
| 8 | $`\mathsf F_0(\mathrm{img}(r_1, 0), \mathrm{img}(r_2, 0))`$ | Preceding order | 7 |
| 9 | $`\mathsf F_0(\mathrm{img}(r_2, 0), \mathrm{col}(0))`$ | Image upper bound | 7 |
| 10 | $`\mathsf F_1(\mathrm{img}(r_1, 0), \mathrm{img}(r_2, 0))`$ | Preceding row ($`l = 0`$) | 7, 6 |

The entry of the upper word of $`r_1`$ and $`r_2`$ is $`\mathrm{col}(0)`$. It is equal to the lower end $`a = \mathrm{col}(0)`$. Hence the first half of condition 4 of Definition 6 is satisfied by $`a = \mathit{hi}_0`$.

The conclusion is given by $`L := (\mathrm{img}(r_1, 0), \mathrm{img}(r_2, 0))`$ and $`b' := \mathrm{col}(0)`$.

- $`\mathsf F_0(b', 0)`$ is row 1.
- The facts that $`L_0, L_1`$ are below $`b'`$ are rows 5 and 9.
- $`L_0 \lt L_1`$ is row 8.
- $`\mathsf F_1(L_0, L_1)`$ for the mark $`\mathrm{Mark}(e', 0, 0, 1)`$ is row 10.

Hence $`\mathrm{Acc}(2; 2, e; 2, e')`$ holds. In the notation of [Example 2 of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem), $`\mathrm{img}(r_1, 0)`$ corresponds to $`\mu_0`$, $`\mathrm{img}(r_2, 0)`$ to $`\mu_1`$, and $`\mathrm{col}(0)`$ to $`\lambda_0`$. This table was made by hand.

## 9.6 Existence of certificates in ℕ

**Theorem 1 (existence of certificates).** Let $`A`$ be a [generated array](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation), and assume $`\mathrm{ht}(A) \le h`$ and $`A[n] \ne A`$. Let $`(w, e)`$ be the diagram of height $`h`$ of $`A`$, and let $`(w', e')`$ be the diagram of height $`h`$ of $`A[n]`$. Then $`\mathrm{Acc}(h; w, e; w', e')`$ holds in $`\mathbb N`$.

**Proof.** We build a label frame from the rules of certificates.

- Labels are the numbers built from $`0`$, $`\mathrm{col}(i)`$ and $`\mathrm{img}(r, j)`$.
- We define $`x \lt y`$ by "there is a table that ends with $`\mathsf F_0(x, y)`$".
- We define $`x \lt_k y`$ by "$`k \lt h`$, and there is a table that ends with $`\mathsf F_{k+1}(x, y)`$".

We check that this frame satisfies the assumptions of [Theorem 1 of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem).

- By the forgetting rule, $`x \lt_k y \Rightarrow x \lt y`$. Hence it is a label frame.
- By the transitivity rule, $`\lt`$ and $`\lt_k`$ are transitive.
- If $`x \lt_k y`$, then $`k \lt h`$, so the frame has [finite row support](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem).
- Finite reflection principle: for an input $`(m, \alpha, \beta, X, Y)`$, take the request $`r := (m, \alpha, \beta, |X|, X, |Y|, Y)`$. By the assumptions on the input, $`r`$ is valid. The preparation rule gives $`\mathsf R(r)`$. Let $`g_j := \mathrm{img}(r, j)`$. The five conditions on the witness are obtained, respectively, by one application of each of the last five rules.

The sequence obtained by joining two tables is also a table. This is because the rules are monotone in $`K`$.

Let the representation of the original array $`A`$ be $`\rho(i) := \mathrm{col}(i)`$. By the order rule and the upper bound rule, $`\rho`$ is increasing and is bounded by $`0`$. The ancestor relations of $`A`$ exist only in rows $`k \lt \mathrm{ht}(A) \le h`$. So, by the ancestor rule, $`\rho`$ is a [stable representation](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem).

By [Theorem 1 of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem), there are a label $`\beta' \lt 0`$ and a stable representation $`\lambda`$ of $`A[n]`$ bounded by $`\beta'`$. We join the tables of all the needed facts into one table $`(n, p)`$. With $`L := (\lambda(0), \ldots, \lambda(w'-1))`$ and $`b' := \beta'`$, the conclusion holds. $`\square`$

The proof does not use whether $`\lt`$ of this frame is well-founded. This is because [Theorem 1 of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem) does not assume well-foundedness.

## Use in this repository

| Used in | Terms used |
|---|---|
| [10 BM4 upper bound 4](10-bm4-upper-soundness.md) | label, request, item, rule, table, $`\mathrm{Acc}`$, Property 1, Theorem 1 |
| README "Shape of the proof" | certificate, $`\mathrm{Acc}`$ |
