[←← Root](../README.md) | [← Previous](09-bm4-upper-certificate.md) | [English](10-bm4-upper-soundness.md) | [Japanese](../ja/10-bm4-upper-soundness.md) | [Next →](11-bm4-upper-assembly.md)

# 10. BM4 upper bound 4: soundness inside models and the minimum principle

Prerequisites

| Chapter | Terms used here |
|---|---|
| [2 Z₂](02-z2.md) | arithmetical formula, $`\mathrm{Min}(\varphi)`$ |
| [7 BM4 upper bound 1](07-bm4-upper-order.md) | $`\mathrm{dec}`$, $`\mathrm{Act}_h`$, $`\sqsubset_h`$, Property 2 |
| [8 BM4 upper bound 2](08-bm4-upper-models.md) | least number principle, well-order of $`M`$, row relation $`\lhd_k`$, Lemma 1, Lemma 2, Property 3, $`\mathrm{Rep}`$, forward, Theorem 2 |
| [9 BM4 upper bound 3](09-bm4-upper-certificate.md) | label, request, item, rule, table, $`\mathrm{Acc}`$, Theorem 1 |

This chapter first shows that [certificates](09-bm4-upper-certificate.md) are correct inside any [model](02-z2.md#24-models) $`M`$ of Z₂ (sections 10.1 to 10.3). Next, it defines the [presentation](02-z2.md#25-the-minimum-principle-and-presentations) $`\varphi_h`$ (section 10.4) and shows that $`\mathrm{Min}(\varphi_h)`$ is true in every model (section 10.5).

## 10.1 Values of labels

Let $`M`$ be a model of Z₂, let $`W`$ be a [well-order](08-bm4-upper-models.md#82-charts-and-order-types) of $`M`$, and let $`E`$ be its [row relation](08-bm4-upper-models.md#83-transfinite-recursion-inside-a-model-and-row-relations). Let $`h`$ be a number of $`M`$, and assume that $`\mathrm{Rep}(w, e; f, b)`$ holds ([Definition 8 of chapter 8](08-bm4-upper-models.md#88-the-seed-and-initial-representations)).

**Definition 1 (values).** We define the assignment $`D`$ from labels to their values by the following three clauses.

- $`D(0) = b`$.
- If $`i \lt w`$, then $`D(\mathrm{col}(i)) = f_i`$.
- If $`r = (k, a, b_r, n, \mathit{lo}, m, \mathit{hi})`$, $`j \lt m`$, and all entries of $`r`$ are smaller as numbers than $`\mathrm{img}(r, j)`$, then $`D(\mathrm{img}(r, j)) = v_j`$. Here $`v`$ is the least as a number among the words that satisfy the following.
  - $`D(a)`$, $`D(b_r)`$, $`D(\mathit{lo}_i)`$ and $`D(\mathit{hi}_j)`$ are all defined.
  - $`v`$ satisfies the conditions on the image (the four conditions of [Lemma 2 of chapter 8](08-bm4-upper-models.md#83-transfinite-recursion-inside-a-model-and-row-relations)) that the reflection by $`D(a) \lhd_k D(b_r)`$ gives from the lower tuple $`D(\mathit{lo})`$ and the upper tuple $`D(\mathit{hi})`$.

**Property 1.** A $`D`$ that satisfies Definition 1 exists as a set of $`M`$. Each label has at most one value.

**Proof sketch.** The third clause reads only the values of labels that are smaller as numbers than $`\mathrm{img}(r, j)`$. Hence $`D`$ is determined by recursion on the size of codes. We build the well-order of $`M`$ that orders all pairs $`\langle x, y \rangle`$ by the first component, and use [Lemma 1 of chapter 8](08-bm4-upper-models.md#83-transfinite-recursion-inside-a-model-and-row-relations). The uniqueness of values follows from the fact that the coding of labels is injective and the fact that the least word is unique. $`\square`$

For each [request](09-bm4-upper-certificate.md#92-labels-requests-and-items), exactly one image word $`v`$ is chosen. Every image label of the same request has an entry of the same $`v`$ as its value. The choice is "the least as a number", so no choice function is used.

## 10.2 Rules preserve truth

**Definition 2 (true items).**

- $`\mathsf F_0(x, y)`$ is **true** if $`D(x)`$ and $`D(y)`$ are defined and $`D(x) \lt_W D(y)`$.
- $`\mathsf F_{k+1}(x, y)`$ is true if $`D(x) \lt_W D(y)`$ and $`D(x) \lhd_k D(y)`$.
- $`\mathsf R(r)`$ is true if $`r`$ satisfies condition 5 of Definition 6 (chapter 9) and the least word $`v`$ of Definition 1 exists.

The collection of all true [items](09-bm4-upper-certificate.md#92-labels-requests-and-items) is a set of $`M`$, by [comprehension](02-z2.md#22-axioms) with the parameters $`W`$, $`E`$ and $`D`$.

**Lemma 1 (one rule).** If all items of $`K`$ are true and an item $`v`$ is obtained from $`K`$ by one [rule](09-bm4-upper-certificate.md#93-rules), then $`v`$ is true.

**Proof.** We check each rule.

- Order, upper bound, ancestor: these are the conditions of $`\mathrm{Rep}(w, e; f, b)`$. For the ancestor rule, $`f_i \lt_W f_j`$ also follows from $`f_i \lhd_k f_j`$.
- Transitivity: $`\lt_W`$ and $`\lhd_k`$ are transitive ([Property 3 of chapter 8](08-bm4-upper-models.md#83-transfinite-recursion-inside-a-model-and-row-relations)). Since each value of $`D`$ is unique, the middle points coincide.
- Forgetting: we drop the $`\lhd_k`$ part.
- Preparation: since $`\mathsf F_{k+1}(a, b_r)`$ is true, $`D(a) \lhd_k D(b_r)`$. Since the items of the lower word and the upper word are true, the values satisfy the assumptions of [Lemma 2 of chapter 8](08-bm4-upper-models.md#83-transfinite-recursion-inside-a-model-and-row-relations). By Lemma 2, an image word exists. By the [least number principle](08-bm4-upper-models.md#81-coding-inside-a-model), a least word exists.
- Preceding order, image upper bound, preceding row, inside, boundary: the least word $`v`$ satisfies the four conditions of [Lemma 2 of chapter 8](08-bm4-upper-models.md#83-transfinite-recursion-inside-a-model-and-row-relations). Since $`D(\mathrm{img}(r, j)) = v_j`$, each conclusion is one of those conditions.

Every use of $`\mathsf R(r)`$ refers to the same $`v`$. Therefore the "inside" facts between different images also do not contradict each other. $`\square`$

**Lemma 2 (the first wrong row).** If $`\mathrm{Trace}_{h,w,e}(n, p)`$ holds in $`M`$, then all items of the table are true. $`n`$ may be nonstandard.

**Proof.** We build, by comprehension, the set $`B`$ of the indices $`i \lt n`$ of the rows that have a false item. Assume that $`B`$ is not empty. Take its least element $`i`$ by the least number principle. All items of the rows before $`i`$ are true. The item of row $`i`$ is obtained from them by one rule, so it is true by Lemma 1. This contradicts $`i \in B`$. $`\square`$

## 10.3 Transfer of bounds

**Theorem 1 (transfer of bounds).** Assume that $`\mathrm{Rep}(w, e; f, b)`$ and $`\mathrm{Acc}(h; w, e; w', e')`$ hold in $`M`$. Then there are $`d \lt_W b`$ and a word $`g`$ such that $`\mathrm{Rep}(w', e'; g, d)`$ holds.

**Proof.** Let $`n, p, L, b'`$ be the witnesses of $`\mathrm{Acc}`$. Take the $`D`$ of Definition 1. By Lemma 2, all items of the table are true.

- Since $`\mathsf F_0(b', 0)`$ is true, $`d := D(b') \lt_W D(0) = b`$.
- Let $`g_i := D(L_i)`$. Since $`\mathsf F_0(L_i, b')`$ is true, the value is defined and $`g_i \lt_W d`$. The word $`g`$ is built by comprehension.
- For $`i \lt j`$, $`\mathsf F_0(L_i, L_j)`$ is true, so $`g_i \lt_W g_j`$.
- For a mark $`\mathrm{Mark}(e', k, i, j)`$, $`\mathsf F_{k+1}(L_i, L_j)`$ is true, so $`g_i \lhd_k g_j`$. $`\square`$

One certificate can be used for every representation of the original [diagram](09-bm4-upper-certificate.md#91-diagrams). This is because a certificate does not look at $`W`$, $`E`$ or $`f`$.

## 10.4 The presentation φ_h

Let the height $`h`$ be a natural number of the metatheory, and let $`\bar h`$ be its numeral. By [Property 2 of chapter 7](07-bm4-upper-order.md#71-codes-of-arrays), we take formulas with only number quantifiers that express the graphs of the following [primitive recursive](07-bm4-upper-order.md#71-codes-of-arrays) functions. For a condition $`P`$, we write $`\chi(P)`$ for the value that is 1 if $`P`$ is true and 0 if it is false.

- $`n \mapsto \chi(\mathrm{Act}_h(n))`$.
- $`n \mapsto |\mathrm{dec}(n)|`$ (the number of columns).
- $`(m, n, k) \mapsto \chi(\mathrm{dec}(m) = \mathrm{dec}(n)[k] \ne \mathrm{dec}(n))`$.
- $`(c, k, i, j) \mapsto`$ the value of $`\chi`$ for "in $`\mathrm{dec}(c)`$, column $`i`$ is a $`k`$-ancestor of column $`j`$".

We do not use what these formulas mean in an $`M`$ other than $`\mathbb N`$.

**Definition 3 (parts of φ_h).** Each of the following is a formula with only number quantifiers.

- $`\mathrm{good}(x)`$: the formula for the graph of $`\mathrm{Act}_h(x)`$.
- $`\mathrm{raw}(y, x)`$: $`\mathrm{good}(x)`$, and $`\mathrm{dec}(y) = \mathrm{dec}(x)[k] \ne \mathrm{dec}(x)`$ for some $`k`$.
- $`\mathrm{cand}(x, d)`$: $`d = \langle w, e \rangle`$, $`w = |\mathrm{dec}(x)|`$, and the following two hold for all $`k \lt \bar h`$ and $`i, j \lt w`$.
  - $`\mathrm{Mark}(e, k, i, j) \to i \lt j`$.
  - $`\mathrm{Mark}(e, k, i, j) \leftrightarrow`$ (in $`\mathrm{dec}(x)`$, column $`i`$ is a $`k`$-ancestor of column $`j`$).
- $`\mathrm{canon}(x, d)`$: $`\mathrm{cand}(x, d) \land \forall c \lt d \; \lnot \mathrm{cand}(x, c)`$.
- $`\mathrm{act}(x)`$: $`\mathrm{good}(x) \land \exists d \; \mathrm{canon}(x, d)`$.
- $`\mathrm{step}(y, x)`$: $`\mathrm{raw}(y, x)`$, and for some $`d_y, d_x`$, $`\mathrm{canon}(y, d_y)`$, $`\mathrm{canon}(x, d_x)`$, $`d_x = \langle w, e \rangle`$, $`d_y = \langle u, f \rangle`$ and $`\mathrm{Acc}(\bar h; w, e; u, f)`$.
- $`\mathrm{Path}(y, x)`$: there are $`n \ne 0`$ and a sequence $`c`$ coded with $`\beta`$ such that $`\beta(c, 0) = y`$, $`\beta(c, n) = x`$, and $`\mathrm{step}(\beta(c, i), \beta(c, i+1))`$ for all $`i \lt n`$.

We call the first condition of $`\mathrm{cand}`$ the **forward guard**. We call a $`d`$ that satisfies $`\mathrm{cand}(x, d)`$ a **description** of $`x`$.

**Definition 4 (φ_h).**

```math
\varphi_h(y, x) :\iff
\bigl( \lnot \mathrm{act}(y) \land \lnot \mathrm{act}(x) \land y \lt x \bigr)
\lor \bigl( \lnot \mathrm{act}(y) \land \mathrm{act}(x) \bigr)
\lor \bigl( \mathrm{act}(y) \land \mathrm{act}(x) \land \mathrm{Path}(y, x) \bigr)
```

**Property 2.** $`\varphi_h`$ is an [arithmetical formula](02-z2.md#21-language).

**Proof.** Each part has only number quantifiers (for $`\mathrm{Acc}`$, see [Property 1 of chapter 9](09-bm4-upper-certificate.md#94-tables-and-acceptance)). The free variables are only two number variables, so neither set terms nor $`\in`$ appear. $`\square`$

**Property 3.** In $`\mathbb N`$, $`\varphi_h(y, x) \iff y \sqsubset_h x`$ for all $`y, x`$.

**Proof.** We read each part in $`\mathbb N`$.

- $`\mathrm{good}(x) \iff \mathrm{Act}_h(x)`$.
- Each $`x`$ has a description. The diagram of height $`h`$ of $`\mathrm{dec}(x)`$ is a description. Since ancestors are on the left, the forward guard holds automatically. By the least number principle, there is also a description for $`\mathrm{canon}`$. Hence $`\mathrm{act}(x) \iff \mathrm{Act}_h(x)`$.
- When $`\mathrm{raw}(y, x)`$, the height of $`\mathrm{dec}(x)`$ is at most $`h`$, so $`\mathrm{Acc}`$ holds by [Theorem 1 of chapter 9](09-bm4-upper-certificate.md#96-existence-of-certificates-in-ℕ). Hence $`\mathrm{step}(y, x) \iff \mathrm{raw}(y, x)`$.
- $`\mathrm{Path}`$ is the transitive closure of $`\mathrm{step}`$. When $`\mathrm{Act}_h(y)`$ and $`\mathrm{Act}_h(x)`$, the arrays along the [expansion](01-bm4.md#13-expansion) path from $`\mathrm{dec}(x)`$ to $`\mathrm{dec}(y)`$ have height at most $`h`$. If we take the values of $`\mathrm{code}`$ as their codes, each stage of the path satisfies $`\mathrm{step}`$. Hence $`\mathrm{Path}(y, x) \iff \mathrm{dec}(y) \lt \mathrm{dec}(x)`$.

This is the same as [Definition 3 of chapter 7](07-bm4-upper-order.md#72-the-padded-order). $`\square`$

In $`\mathbb N`$, the forward guard and the certificate condition exclude nothing. They are included in order to prove the minimum principle in nonstandard models.

## 10.5 The minimum principle in every model

**Lemma 3 (uniqueness of descriptions).** In $`M`$, for each $`x`$, there is at most one $`d`$ that satisfies $`\mathrm{canon}(x, d)`$.

**Proof.** If $`d \lt d'`$ both satisfy $`\mathrm{canon}`$, this contradicts the condition $`\forall c \lt d' \; \lnot \mathrm{cand}(x, c)`$ of $`d'`$. $`\square`$

By Lemma 3, two adjacent stages of a path use the same description for their common point.

**Lemma 4 (path minimum).** Assume that inside $`M`$ there are a relation $`\mathrm{step}`$ and a "ranking" relation $`\mathrm{rk}(x, \alpha)`$ to points of $`W`$, and that both are sets of $`M`$. Assume the following.

```math
\mathrm{rk}(x, \alpha) \land \mathrm{step}(y, x) \implies \exists \gamma \lt_W \alpha \; \mathrm{rk}(y, \gamma)
```

Let $`X`$ be a set of $`M`$ that contains an element with a rank. Then there is an $`x \in X`$ such that no $`y \in X`$ satisfies $`\mathrm{Path}(y, x)`$.

**Proof.** We build $`Q := X \cup \{z \mid \exists y \in X \; \mathrm{Path}(y, z)\}`$ by comprehension. We build, by comprehension, the set $`R`$ of the ranks that elements of $`Q`$ have. Since $`R`$ is not empty, it has a least element $`\alpha`$ for $`W`$, and there is a $`z \in Q`$ that satisfies $`\mathrm{rk}(z, \alpha)`$.

- In $`Q`$, $`z`$ has no point before it for $`\mathrm{step}`$. If $`\mathrm{step}(u, z)`$ and $`u \in Q`$, then by the assumption $`u`$ has a rank smaller than $`\alpha`$. This contradicts the minimality of $`\alpha`$.
- Suppose that there is a $`y \in X`$ with $`\mathrm{Path}(y, z)`$. Taking the last stage of the sequence, we get a $`u`$ with $`\mathrm{step}(u, z)`$ that satisfies $`u = y`$ or $`\mathrm{Path}(y, u)`$. In either case $`u \in Q`$, which contradicts the previous bullet.
- Since $`z \in Q`$, either $`z \in X`$, or $`\mathrm{Path}(y, z)`$ for some $`y \in X`$. The latter was excluded by the previous bullet. Hence $`z \in X`$. $`\square`$

To take the last stage, we use only the predecessor axiom, which gives $`n = S(n')`$ from $`n \ne 0`$, and properties of the $`\beta`$ coding. Even if the length of the path is nonstandard, no induction along the path is needed.

**Theorem 2 (minimum principle).** Let $`M`$ be a model of Z₂. Then $`M \models \mathrm{Min}(\varphi_h)`$.

**Proof.** We apply [Theorem 2 of chapter 8](08-bm4-upper-models.md#88-the-seed-and-initial-representations) to $`H = h`$. There are a well-order $`W`$ of $`M`$, a row relation $`E`$ of height $`\overline{h+1}`$ and a point $`p`$ such that every [forward](08-bm4-upper-models.md#88-the-seed-and-initial-representations) diagram of height $`\bar h`$ has a representation below $`p`$.

We define the ranking as follows. $`\mathrm{rk}(x, \alpha)`$ means that there are $`d`$ and $`g`$ with $`\mathrm{canon}(x, d)`$ and $`\mathrm{Rep}(d; g, \alpha)`$. This is a set of $`M`$.

- If $`\mathrm{act}(x)`$, then the description $`d`$ of $`x`$ satisfies the forward guard. Hence $`\mathrm{rk}(x, p)`$.
- Assume $`\mathrm{rk}(x, \alpha)`$ and $`\mathrm{step}(y, x)`$. By Lemma 3, the description $`d_x`$ in $`\mathrm{step}`$ is the same as the description in the ranking. By $`\mathrm{Acc}`$ and Theorem 1, $`\mathrm{Rep}(d_y; g', \gamma)`$ for some $`\gamma \lt_W \alpha`$. Hence $`\mathrm{rk}(y, \gamma)`$.

Take a nonempty set $`X`$.

- When $`X`$ has an element that is not $`\mathrm{act}`$: by the least number principle, take the element $`x`$ among them that is least as a number. The only $`y`$ that satisfy $`\varphi_h(y, x)`$ are those that are not $`\mathrm{act}`$ and satisfy $`y \lt x`$. Hence $`x`$ is minimal in $`X`$.
- When all elements of $`X`$ are $`\mathrm{act}`$: all elements have ranks. Take $`x \in X`$ by Lemma 4. For $`y \in X`$, $`\varphi_h(y, x)`$ means $`\mathrm{Path}(y, x)`$, so there is no such $`y`$.

In both cases, $`X`$ has a minimal element for $`\varphi_h`$. $`\square`$

This proof does not use the meaning of $`\mathrm{good}`$ or $`\mathrm{raw}`$ at nonstandard points. It uses only the forward guard, the uniqueness of descriptions, and the soundness of certificates (Theorem 1).

## Use in this repository

| Used in | Terms used |
|---|---|
| [11 BM4 upper bound 5](11-bm4-upper-assembly.md) | $`\varphi_h`$, Property 2, Property 3, Theorem 2 |
| README "Shape of the proof" | Theorem 1, Theorem 2 |
