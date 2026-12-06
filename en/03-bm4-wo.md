[←← Root](../README.md) | [← Previous](02-z2.md) | [English](03-bm4-wo.md) | [Japanese](../ja/03-bm4-wo.md) | [Next →](04-main.md)

# 3. Well-ordering of BM4

Prerequisites

| Chapter | Terms used here |
|---|---|
| (none) | ordinal, well-founded, order type |
| [1 BM4](01-bm4.md) | parent, ancestor $`\prec_k`$, expansion, $`m_0`$, bad root, good part, bad part, ascending entry, seed, $`\mathcal G`$, the BM4 relation $`\lt`$ |

This chapter shows that the [BM4 relation](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation) $`(\mathcal G, \lt)`$ is a **strict well-order** (Theorem 2). This means that $`\lt`$ is well-founded and transitive, and for $`A, B \in \mathcal G`$ one of $`A = B`$, $`A \lt B`$ and $`B \lt A`$ holds. The method follows Hunter's proof of the well-ordering of BMS. We attach "labels" to the columns of an array, and we show that the upper bound of the labels strictly decreases under [expansion](01-bm4.md#13-expansion). As labels we use ordinals of the metatheory.

Of the results of this chapter, chapter 6 uses Lemma 2 and Lemma 3 of section 3.2 and the well-ordering (Theorem 2). Chapter 9 uses Theorem 1 of section 3.4 (the expansion theorem) for label frames that are not necessarily well-founded.

## 3.1 Positions in an expansion

Let $`A`$ be a [valid array](01-bm4.md#11-arrays), and assume that its last column $`c`$ has a [parent](01-bm4.md#12-parents-and-ancestors) in some row. Let $`m_0`$, the [bad root](01-bm4.md#13-expansion) $`r`$, $`G = A_0 \cdots A_{r-1}`$ and $`B_0 = A_r \cdots A_{c-1}`$ be as in [chapter 1](01-bm4.md#13-expansion), and let $`L := c - r \ge 1`$.

**Definition 1 (positions in copies).** We write $`B_q[l]`$ for column $`r + qL + l`$ of $`A[n]`$ ($`q \le n`$, $`l \lt L`$). It is the $`l`$-th column of $`B_q`$. The length of $`A[n]`$ is $`r + (n+1)L`$.

$`\mathrm{trim}`$ removes only bottom rows that are 0 in every column. If $`x \prec_k t`$, then $`A_t[k] \gt A_x[k] \ge 0`$, so a row that has an [ancestor](01-bm4.md#12-parents-and-ancestors) relation is not removed. A removed row has no parents. Hence $`\mathrm{trim}`$ does not change the parents and ancestors in the remaining rows. Below, we may consider ancestors in the array before $`\mathrm{trim}`$.

**Lemma 1 (characterization of ancestors).** Assume that every column has an entry in row $`k`$. Let $`I_k(t) := \{m \mid \forall l \lt k \; m \prec_l t\}`$. Then the following holds.

```math
x \prec_k t \iff x \lt t \land x \in I_k(t) \land A_x[k] \lt A_t[k] \land \forall m \, \bigl( x \lt m \lt t \land m \in I_k(t) \to A_x[k] \lt A_m[k] \bigr)
```

That is, the $`k`$-ancestors of $`t`$ are the positions of the "updates of the minimum" smaller than $`A_t[k]`$, when the entries in row $`k`$ of the columns of $`I_k(t)`$ are read from right to left.

**Proof sketch.** Follow the definition of the parent one step at a time. $`\mathrm{par}_k(t)`$ is the largest position in $`I_k(t)`$ with an entry smaller than $`A_t[k]`$. Its parent has the same form. $`\square`$

## 3.2 Ancestry between copies

**Lemma 2 (ancestors of copies).** In the notation above, take any $`n`$ and any row $`k`$. All ancestors are taken in $`A[n]`$.

1. For $`x \lt r`$ and $`l \lt L`$, $`x \prec_k B_0[l] \iff x \prec_k B_n[l]`$.
2. For $`l, l' \lt L`$, $`B_0[l] \prec_k B_0[l'] \iff B_n[l] \prec_k B_n[l']`$.
3. If $`n \gt 0`$ and $`k \lt m_0`$, then for $`l \lt L`$, $`r + l \prec_k c`$ holds in $`A`$ if and only if $`B_{n-1}[l] \prec_k B_n[0]`$ holds.
4. For $`0 \lt l \lt L`$, the parent of $`B_n[l]`$ in row $`k`$ lies in $`G`$ or in $`B_n`$.
5. For $`p \lt q \lt n`$ and $`l, l' \lt L`$, $`B_p[l] \prec_k B_q[l'] \iff B_p[l] \prec_k B_{q+1}[l']`$.

**Proof sketch.** We prove the five statements simultaneously by strong induction on the row $`k`$. The proof mainly uses Lemma 1.

- In item 2, membership in $`I_k`$ transfers by the induction hypothesis for lower rows. The comparison of entries is the same in $`B_0`$ and $`B_n`$, because the two compared columns [ascend](01-bm4.md#13-expansion) in the same way.
- In item 3, we compare the entries of $`B_{n-1}[l]`$ and $`B_n[0]`$ in row $`k`$. If $`k \lt m_0`$, this is the comparison of $`A_{r+l}[k] + (n-1)\Delta_k`$ and $`A_r[k] + n\Delta_k`$. Since $`\Delta_k = A_c[k] - A_r[k]`$, this is the same as the comparison of $`A_{r+l}[k]`$ and $`A_c[k]`$.
- In items 4 and 5, assume a parent in an earlier copy. Then item 3 gives a candidate for the parent in row $`m_0`$ to the right of $`r`$ in $`A`$. This contradicts the fact that $`r`$ is the largest candidate. $`\square`$

**Lemma 3 (reading ancestry between copies from the original array).** Let $`i \lt j \le n`$ and $`u, v \lt L`$. In $`A[n]`$ the following holds.

```math
B_i[u] \prec_k B_j[v] \iff k \lt m_0 \land (r + u \prec_k c \text{ in } A) \land (v = 0 \lor r \prec_k r + v \text{ in } A)
```

Also, when $`j \le i`$, the ancestor relation from a column of $`G`$ or $`B_0`$ to $`B_0[t]`$ agrees with the relation from the column at the same position in $`G`$ or $`B_j`$ to $`B_j[t]`$.

**Proof.** "$`\Rightarrow`$": by items 3 and 5 of Lemma 2, an ancestor path that crosses copies passes through $`B_j[0]`$. Hence $`k \lt m_0`$ and $`r + u \prec_k c`$. If $`v \ne 0`$, then $`r \prec_k r+v`$ follows from $`B_j[0] \prec_k B_j[v]`$ by item 2 of Lemma 2. "$`\Leftarrow`$": by item 3 of Lemma 2, we get $`B_i[u] \prec_k B_{i+1}[0]`$. Since $`k \lt m_0`$, we have $`B_{i+1}[0] \prec_k B_j[0]`$. By item 2 of Lemma 2, we have $`B_j[0] \prec_k B_j[v]`$. We combine these by transitivity. The second part is items 1 and 2 of Lemma 2. $`\square`$

**Example 1.** For $`A = (0,0)(1,1)(2,1)`$ we have $`c = 2`$, $`m_0 = 1`$, $`r = 0`$ and $`L = 2`$ ([Example 3 of chapter 1](01-bm4.md#13-expansion)). In $`A[1] = (0,0)(1,1)(2,0)(3,1)`$, $`B_0`$ consists of columns 0 and 1, and $`B_1`$ consists of columns 2 and 3. Lemma 3 implies the following.

- $`k = 0`$: in $`A`$, columns 0 and 1 are both 0-ancestors of column 2, and $`0 \prec_0 1`$. Hence every column of $`B_0`$ is a 0-ancestor of every column of $`B_1`$.
- $`k = 1`$: $`k \lt m_0`$ does not hold, so no column of $`B_0`$ is a 1-ancestor of a column of $`B_1`$.

We check this directly in $`A[1]`$. Row 0 is $`0, 1, 2, 3`$, so the 0-ancestors of column 3 are columns 2, 1 and 0. In row 1, the parent of column 3 is column 2, the largest of the 0-ancestors 2, 1 and 0 whose entry in row 1 is smaller than 1. Column 2 has no parent in row 1. Hence the only 1-ancestor of column 3 is column 2. This agrees with what Lemma 3 implies. This example was computed by hand.

## 3.3 Comparison of siblings and trichotomy

**Lemma 4 (expansions of the same array are comparable).** If $`m \le n`$, then $`A[m] = A[n]`$ or $`A[m] \lt A[n]`$.

**Proof.** $`A[0]`$ is obtained from $`A`$ by removing the last column and applying $`\mathrm{trim}`$. Removing the last $`L`$ columns of $`A[n+1]`$ one column at a time gives $`A[n]`$. Removing one column is the expansion by $`[0]`$, so $`A[n]`$ is obtained from $`A[n+1]`$ by $`L`$ one-step expansions. $`\square`$

**Lemma 5 (endpoints of paths are comparable).** Assume that no infinite sequence of one-step expansions starts from the array $`X`$. Let $`Y`$ and $`Z`$ be obtained from $`X`$ by some number of expansions (zero included). Then $`Y = Z`$, $`Y \lt Z`$ or $`Z \lt Y`$.

**Proof.** We use well-founded induction on $`X`$. If one path has length 0, the endpoint of the other path is at most $`X`$. Assume that both paths start with a proper step, $`X \to X[i]`$ and $`X \to X[j]`$. By Lemma 4, $`X[i]`$ and $`X[j]`$ are equal or comparable. If they are equal, we use the induction hypothesis at $`X[i]`$. If $`X[i] \lt X[j]`$, we put the path from $`X[j]`$ to $`X[i]`$ in front of one of the paths, and we use the induction hypothesis at $`X[j]`$. $`\square`$

**Corollary 1 (trichotomy).** If there is no infinite sequence of one-step expansions on $`\mathcal G`$, then any two elements of $`\mathcal G`$ are comparable.

**Proof.** $`A`$ is obtained from $`E_n`$, and $`B`$ from $`E_m`$, by paths of expansions. Let $`h = \max(n, m)`$. Since $`E_{h'+1}[1] = E_{h'}`$, there are paths from $`E_h`$ to $`E_n`$ and to $`E_m`$. Hence $`A`$ and $`B`$ are endpoints of paths from $`E_h`$. Apply Lemma 5. $`\square`$

## 3.4 Label frames and the expansion theorem

**Definition 2 (label frames).** A **label frame** is a tuple of a set $`\Lambda`$, a relation $`\lt`$ and a family of relations $`(\lt_k)_{k \in \mathbb N}`$ that satisfies $`x \lt_k y \Rightarrow x \lt y`$. The elements of $`\Lambda`$ are called **labels**. We do not assume that $`\lt`$ is well-founded.

**Definition 3 (stable representations).** A **stable representation** of an array $`A`$ is a map $`\lambda`$ from column indices to labels that satisfies the following.

- If $`x \lt z`$, then $`\lambda(x) \lt \lambda(z)`$.
- If $`x \prec_k z`$ in $`A`$, then $`\lambda(x) \lt_k \lambda(z)`$.

When $`\lambda(x) \lt \beta`$ for every column, we say that $`\lambda`$ is **bounded by** $`\beta`$.

**Definition 4 (the finite reflection principle).** A label frame satisfies the **finite reflection principle** if every input of the following form has a witness.

- Input: a row $`m`$, labels $`\alpha \lt_m \beta`$, and tuples $`X = (x_0, \ldots, x_{p-1})`$ and $`Y = (y_0, \ldots, y_{q-1})`$ with $`x_i \lt \alpha`$ and $`\alpha \le y_j \lt \beta`$.
- Witness: a tuple $`(g_0, \ldots, g_{q-1})`$ that satisfies the following.
  - $`x_i \lt g_j \lt \alpha`$.
  - $`x_i \lt_s y_j \Rightarrow x_i \lt_s g_j`$ (for all $`s`$).
  - $`y_i \lt y_j \Rightarrow g_i \lt g_j`$ and $`y_i \lt_s y_j \Rightarrow g_i \lt_s g_j`$ (for all $`s`$).
  - For $`s \lt m`$, $`y_j \lt_s \beta \Rightarrow g_j \lt_s \alpha`$.

The witness maps $`Y`$, which lies below $`\beta`$, to a place below $`\alpha`$ and keeps $`X`$ fixed. In this map, the relations of lower rows to $`\beta`$ become relations to $`\alpha`$.

**Definition 5 (finite row support).** A label frame has **finite row support** if for each $`x, y`$ there is a $`K`$ such that $`x \lt_k y \Rightarrow k \lt K`$.

**Theorem 1 (expansion theorem).** Assume that a label frame satisfies the finite reflection principle and has finite row support, and that $`\lt`$ and all $`\lt_k`$ are transitive. Assume that a valid array $`A`$ has a stable representation bounded by $`\beta`$, and that $`A[n] \ne A`$. Then there is a $`\beta' \lt \beta`$ such that $`A[n]`$ has a stable representation bounded by $`\beta'`$.

**Proof sketch.** Let $`\rho`$ be the representation of $`A`$.

- When the last column $`c`$ has no parent: $`A[n]`$ is $`A`$ with column $`c`$ removed. The restriction of $`\rho`$ is bounded by $`\beta' := \rho(c)`$.
- Otherwise: for each stage $`i = 0, 1, \ldots, n+1`$, we construct a representation $`\lambda_i`$ of $`A[i]`$. $`\lambda_i`$ agrees with $`\rho`$ on $`G`$, and on the last copy $`B_i`$ it has the original labels $`\lambda_i(B_i[l]) = \rho(r + l)`$.
  - Stage 0: $`A[0]`$ is $`A`$ with column $`c`$ removed, so we restrict $`\rho`$.
  - From stage $`i`$ to stage $`i+1`$: we apply the finite reflection principle to the row $`m_0`$, $`\alpha := \rho(r)`$, $`\beta_{\mathrm{in}} := \rho(c)`$, $`X :=`$ ($`\lambda_i`$ on the columns to the left of $`B_i`$) and $`Y := (\rho(r), \ldots, \rho(c-1))`$. Since $`r = \mathrm{par}_{m_0}(c)`$, we have $`\alpha \lt_{m_0} \beta_{\mathrm{in}}`$. We attach the witness $`g`$ to $`B_i`$, and we attach $`Y`$ to $`B_{i+1}`$. To check that this is a stable representation of $`A[i+1]`$, we divide the ancestor pairs into "$`G`$ and a copy", "within one copy" and "an earlier copy and a later copy". In every case, we reduce to ancestors in $`A`$ by Lemma 2 and Lemma 3, and we use the properties of $`\rho`$ and of the witness.
  - We restrict the representation of stage $`n+1`$ to the first $`r + (n+1)L`$ columns of $`A[n+1]`$, that is, to $`A[n]`$. Every label is smaller than $`\lambda_{n+1}(B_{n+1}[0]) = \rho(r)`$. Hence it is bounded by $`\beta' := \rho(r) \lt \beta`$. $`\square`$

The last copy $`B_{n+1}`$ is used only to show that every label of $`A[n]`$ is less than $`\rho(r)`$. The columns of $`B_{n+1}`$ are not part of the resulting representation.

**Example 2.** Assume that $`E_2 = (0,0)(1,1)`$ has the labels $`\lambda_0 \lt \lambda_1`$. We have $`\lambda_0 \lt_0 \lambda_1`$ and $`\lambda_0 \lt_1 \lambda_1`$. Here $`m_0 = 1`$, $`r = 0`$ and $`L = 1`$.

- Stage 0: $`E_2[0]`$ has one column, and its label is $`\lambda_0`$.
- Stage 1: the input is $`\alpha = \lambda_0`$, $`\beta_{\mathrm{in}} = \lambda_1`$, $`X = ()`$, $`Y = (\lambda_0)`$. The witness $`\mu_0 \lt \lambda_0`$ satisfies $`\mu_0 \lt_0 \lambda_0`$. The labels of $`E_2[1] = (0)(1)`$ are $`(\mu_0, \lambda_0)`$.
- Stage 2: the input is $`X = (\mu_0)`$, $`Y = (\lambda_0)`$. The witness $`\mu_1`$ satisfies $`\mu_0 \lt \mu_1 \lt \lambda_0`$ and $`\mu_1 \lt_0 \lambda_0`$. Since $`\mu_0 \lt_0 \lambda_0`$, it also satisfies $`\mu_0 \lt_0 \mu_1`$. The labels of $`E_2[2] = (0)(1)(2)`$ are $`(\mu_0, \mu_1, \lambda_0)`$.

The answer for $`E_2[1]`$ is $`(\mu_0, \mu_1)`$, the restriction of the representation of stage 2 to the first 2 columns. The upper bound decreases to $`\lambda_0`$. This example was written by hand from the definitions.

## 3.5 From decreasing bounds to well-foundedness

**Lemma 6 (local descent).** Assume that the $`\lt`$ of a label frame is well-founded and that the conclusion of Theorem 1 holds. If an array $`A`$ has a representation bounded by some $`\beta`$, then no infinite sequence of one-step expansions starts from $`A`$.

**Proof.** We use well-founded induction on $`\beta`$. If $`A[n] \ne A`$, then $`A[n]`$ has a representation bounded by a $`\beta' \lt \beta`$. $`\square`$

**Corollary 2.** Assume that, for every $`h`$, $`E_h`$ satisfies the hypotheses of Lemma 6 in some frame (the frame may differ for each $`h`$). Then $`(\mathcal G, \lt)`$ is a strict well-order.

**Proof.** The elements of $`\mathcal G`$ are obtained from [seeds](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation) by expansions. Either $`A[n] = A`$, or $`A[n]`$ is a one-step expansion of $`A`$. Hence, if no infinite sequence starts from any seed, then no infinite sequence starts from any element of $`\mathcal G`$. The transitive closure $`\lt`$ is also well-founded. Trichotomy is Corollary 1. $`\square`$

## 3.6 Ordinal labels

Finally, for each $`h`$ we construct a frame that satisfies the hypotheses of Lemma 6.

**Definition 6 (row relations).** Fix $`h`$. Let the set of labels be $`\Lambda := \mathrm{Ord} \cup \{\top\}`$. $`\top`$ is larger than every ordinal. For $`k \lt h`$, we define the relation $`R_k(\alpha, \beta)`$ by recursion on the pairs $`(\beta, k)`$ in lexicographic order. $`R_k(\alpha, \beta)`$ means that all of the following hold.

- $`\alpha \lt \beta`$ and $`k \lt h`$.
- For every finite tuple $`\xi = (\xi_0, \ldots, \xi_{n-1})`$ with $`\xi_i \lt \beta`$ and every set $`P`$ of indices with $`i \in P \Rightarrow \xi_i \lt \alpha`$, there is a tuple $`\zeta`$ that satisfies the following.
  - $`\zeta_i \lt \alpha`$. If $`i \in P`$, then $`\zeta_i = \xi_i`$.
  - $`\xi_i \lt \xi_j \Rightarrow \zeta_i \lt \zeta_j`$.
  - For $`l \lt h`$, $`R_l(\xi_i, \xi_j) \Rightarrow R_l(\zeta_i, \zeta_j)`$.
  - For $`l \lt k`$, $`R_l(\xi_i, \beta) \Rightarrow R_l(\zeta_i, \alpha)`$.

The relations $`R_l(\xi_i, \xi_j)`$, $`R_l(\xi_i, \beta)`$ and $`R_l(\zeta_i, \alpha)`$ that appear on the right-hand side are about the pairs $`(\xi_j, l)`$, $`(\beta, l)`$ and $`(\alpha, l)`$, and all of these pairs come before $`(\beta, k)`$. Hence the recursion is well-founded.

$`R_k(\alpha, \beta)`$ is the following condition: every finite configuration below $`\beta`$ that has relations of lower rows to $`\beta`$ also appears below $`\alpha`$, with its points below $`\alpha`$ fixed and with $`\beta`$ replaced by $`\alpha`$. A configuration is described only by the relations that hold (the order, the row relations, and the relations to the endpoint). Relations that do not hold need not be preserved.

**Property 1.** $`(\Lambda, \lt, R)`$ is a label frame, and $`\lt`$ is well-founded and transitive. Each $`R_k`$ is transitive. If $`R_k(\alpha, \beta)`$, then $`k \lt h`$. Therefore the frame has finite row support.

**Proof.** For transitivity, it suffices to compose the two copies. $`\square`$

**Property 2.** This frame satisfies the finite reflection principle.

**Proof.** Take an input $`(m, \alpha, \beta, X, Y)`$ and write $`X = (\gamma_0, \ldots, \gamma_{p-1})`$ and $`Y = (\delta_0, \ldots, \delta_{q-1})`$. The whole tuple $`X Y`$ lies below $`\beta`$, so its entries are ordinals. We apply $`R_m(\alpha, \beta)`$ with the indices of $`X`$ as $`P`$. The $`Y`$ part of the resulting tuple is the witness. The entries of $`X`$ are fixed, so $`\gamma_i \lt \delta_j`$ and the preservation of the order give that $`\gamma_i`$ is smaller than the image of $`\delta_j`$. $`\square`$

**Definition 7 (closed cuts).** $`\alpha \lt \beta`$ is a **closed cut** if for every finite tuple $`\xi`$ below $`\beta`$ and every set $`P`$ of indices of points below $`\alpha`$, there is a tuple $`\zeta`$ that satisfies the following.

- $`\zeta_i \lt \alpha`$. If $`i \in P`$, then $`\zeta_i = \xi_i`$.
- It preserves the order and $`R_l`$ ($`l \lt h`$).
- For $`l \lt h`$, $`R_l(\xi_i, \beta) \Rightarrow R_l(\zeta_i, \beta)`$.

**Lemma 7.** If $`\alpha \lt \beta`$ is a closed cut, then the following hold.

1. For every $`k`$ and every $`\eta \lt \alpha`$, $`R_k(\eta, \alpha) \iff R_k(\eta, \beta)`$.
2. For $`k \lt h`$, $`R_k(\alpha, \beta)`$.
3. There is a $`\theta \lt \alpha`$ such that $`R_k(\theta, \alpha)`$ for every $`k \lt h`$.

**Proof sketch.** We prove item 1 by induction on $`k`$. For "$`\Rightarrow`$", we map a tuple below $`\beta`$ to a place below $`\alpha`$ by the cut, and then to a place below $`\eta`$ by $`R_k(\eta, \alpha)`$. For "$`\Leftarrow`$", we map a tuple below $`\alpha`$ directly by $`R_k(\eta, \beta)`$. In both directions, the relations to the boundary are moved between $`\alpha`$ and $`\beta`$ by the induction hypothesis for lower rows. Item 2 follows because the copy given by the cut preserves $`R_l(\cdot, \beta)`$, and by item 1 this becomes $`R_l(\cdot, \alpha)`$. For item 3, let $`\theta`$ be the image of the one-point tuple $`(\alpha)`$ under the cut. By item 2 we have $`R_k(\alpha, \beta)`$, so $`R_k(\theta, \beta)`$ holds, and by item 1, $`R_k(\theta, \alpha)`$ holds. $`\square`$

**Lemma 8.** For every $`h`$, there is an ordinal $`\alpha`$ such that $`\alpha \lt \top`$ is a closed cut.

**Proof sketch.** For an ordinal $`\alpha`$, there are only set-many finite "shapes" whose parameters are values below $`\alpha`$ (the length, the values of the parameters, and the table of the order and the relations that hold). For each realizable shape, choose one realization, and let $`\mathrm{ceil}(\alpha)`$ be the supremum of their values plus 1. Let $`\tau_0 := 1`$, $`\tau_{m+1} := \max(\tau_m, \mathrm{ceil}(\tau_m)) + 1`$ and $`\alpha := \sup_m \tau_m`$. Finitely many parameters below $`\alpha`$ lie below some $`\tau_N`$. A realization of their shape lies below $`\mathrm{ceil}(\tau_N) \le \tau_{N+1} \lt \alpha`$. $`\square`$

**Theorem 2.** $`(\mathcal G, \lt)`$ is a strict well-order.

**Proof.** Fix $`h`$. By Lemma 8 and item 3 of Lemma 7, there are ordinals $`\theta \lt \alpha \lt \top`$ such that $`R_k(\theta, \alpha)`$ for every $`k \lt h`$. The only ancestor relations of $`E_h`$ are $`0 \prec_k 1`$ for $`k \lt h`$. Hence $`\lambda(0) := \theta`$, $`\lambda(1) := \alpha`$ is a stable representation of $`E_h`$ bounded by $`\top`$. By Property 1, Property 2 and Theorem 1, the hypotheses of Lemma 6 hold in this frame. Apply Corollary 2. $`\square`$

Arrays below $`E_h`$ have [height](01-bm4.md#11-arrays) at most $`h`$. This is because the height does not increase under expansion: the columns of a [copy](01-bm4.md#13-expansion) $`B_q`$ have as many rows as the columns of the original array, and $`\mathrm{trim}`$ only removes rows. Hence their ancestor relations occur only in rows below row $`h`$. Therefore the frame for height $`h`$ needs only the rows $`k \lt h`$.

## 3.7 The BM4 order and the ordinal of BM4

**Definition 8 (the BM4 order and the ordinal of BM4).** By Theorem 2, $`(\mathcal G, \lt)`$ is a strict well-order. From now on, the [BM4 relation](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation) $`\lt`$ is called the **BM4 order**. The order type of $`(\mathcal G, \lt)`$ is written $`\|\mathrm{BM4}\|`$ and is called the **ordinal of BM4**.

## Use in this repository

| Used in | Terms used |
|---|---|
| [4 Main theorem and the shape of the proof](04-main.md) | Theorem 1, Theorem 2, Lemma 3, the BM4 order, the ordinal of BM4 (Definition 8) |
| [6 BM4 lower bound 2](06-bm4-lower-machine.md) | Definition 1, Lemma 2, Lemma 3, Theorem 2, the BM4 order |
| [7 BM4 upper bound 1](07-bm4-upper-order.md) | the BM4 order |
| [8 BM4 upper bound 2](08-bm4-upper-models.md) | Definition 6, Definition 7, Lemma 7 (in the same form inside models) |
| [9 BM4 upper bound 3](09-bm4-upper-certificate.md) | Definitions 2 to 5, Theorem 1 |
| [11 BM4 upper bound 5](11-bm4-upper-assembly.md) | Theorem 2 |
| README "Main theorem", "Shape of the proof" | Theorem 1, Theorem 2, the ordinal of BM4 |
