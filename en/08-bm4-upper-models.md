[←← Root](../README.md) | [← Previous](07-bm4-upper-order.md) | [English](08-bm4-upper-models.md) | [Japanese](../ja/08-bm4-upper-models.md) | [Next →](09-bm4-upper-certificate.md)

# 8. BM4 upper bound 2: reflection inside models of Z₂

Prerequisites

| Chapter | Terms used here |
|---|---|
| [2 Z₂](02-z2.md) | models of Z₂ (Henkin models), the number domain $`\mathrm{Num}_M`$, the set domain $`\mathrm{Set}_M`$, standard numbers, comprehension, induction |
| [3 Well-ordering of BM4](03-bm4-wo.md) | the finite reflection principle (Definition 4), the row relations $`R_k`$ (Definition 6), closed cuts (Definition 7), Lemma 7 |

In this chapter, we fix one arbitrary [model](02-z2.md#24-models) $`M`$ of Z₂. The numbers of $`M`$ need not be standard. The goal of this chapter is Theorem 1 of section 8.8. It states that, for an externally fixed height $`H`$, there is something inside $`M`$ that corresponds to [the label of the seed in chapter 3](03-bm4-wo.md#36-ordinal-labels). [Chapter 3](03-bm4-wo.md#36-ordinal-labels) used ordinals of the metatheory, but here we use well-orders inside $`M`$.

Below, every "set" is an element of $`\mathrm{Set}_M`$, and every "number" is an element of $`\mathrm{Num}_M`$. When we make a set from a formula inside $`M`$, we use [comprehension](02-z2.md#22-axioms).

## 8.1 Coding inside a model

- The order of numbers $`x \lt y`$ is $`\exists d \, (x + S d = y)`$. In $`M`$ it is transitive and irreflexive, and it satisfies trichotomy.
- **Least number principle**: every nonempty set has a least element with respect to $`\lt`$. It follows from the [induction axiom](02-z2.md#22-axioms) and comprehension.
- The pair $`\langle i, x \rangle := (i + x)(i + x) + i`$ is injective in $`M`$.
- **Finite words**: a finite sequence of numbers of $`M`$ is represented by a number. Its length is a number of $`M`$ and need not be standard.
- Gödel's $`\beta`$ function $`\beta(c, i)`$ can also be defined with number quantifiers only.

We call an object whose length is a number of $`M`$ "finite inside $`M`$".

## 8.2 Charts and order types

**Definition 1 (charts).** A **chart** $`W`$ is a pair $`(F_W, O_W)`$ of two sets. We define $`x \lt_W y`$ by $`x, y \in F_W \land \langle x, y \rangle \in O_W`$. $`W`$ is a **well-order of $`M`$** if $`\lt_W`$ is irreflexive, transitive and total on $`F_W`$, and every set that meets $`F_W`$ has a least element with respect to $`\lt_W`$ in $`F_W`$.

The least-element condition is required only for sets that are in $`M`$.

**Definition 2 (order types).** Let $`W`$ be a well-order of $`M`$, and let $`a \in F_W`$. We call the pair $`(W, a)`$ a **pointed well-order**.

- $`(A, a) \cong (B, b)`$ means that there is a set that is an order-preserving bijection between the part of $`A`$ below $`a`$ and the part of $`B`$ below $`b`$.
- $`(A, a)`$ is **below** $`(B, b)`$ if $`(A, a) \cong (B, r)`$ for some $`r \lt_B b`$.
- The **order type** $`\mathrm{otp}(A, a)`$ of $`(A, a)`$ is its equivalence class under $`\cong`$. We define the comparison of order types by "below".

**Property 1.** Pointed well-orders $`(A, a)`$ and $`(B, b)`$ satisfy exactly one of the following: $`\cong`$; $`(A, a)`$ is below; $`(B, b)`$ is below. Within the same well-order, $`x \lt_W y \iff \mathrm{otp}(W, x) \lt \mathrm{otp}(W, y)`$.

**Proof sketch.** We make the correspondence $`\{(x, y) \mid (A, x) \cong (B, y)\}`$ into a set by comprehension. The formula of this comprehension contains set quantifiers. The comparison is decided at the point where the correspondence first breaks off. $`\square`$

Order types are equivalence classes outside $`M`$. However, a comparison of order types always has a witness inside $`M`$. Every "least" in this chapter is obtained from the least-element condition of some chart of $`M`$.

## 8.3 Transfinite recursion inside a model and row relations

**Lemma 1 (transfinite recursion).** Let $`C`$ be a well-order of $`M`$. Let $`\psi(t, U)`$ be a formula with parameters. Assume that the truth value of $`\psi(t, U)`$ is determined only by the part of $`U`$ before $`t`$ with respect to $`C`$. Then there is a set $`U`$ such that $`t \in U \iff \psi(t, U)`$ for all $`t \in F_C`$.

**Proof sketch.** We call "a set that satisfies the rule on an initial part" a partial solution. Two partial solutions agree where both are defined. We form the union of the partial solutions by comprehension. If there is a point without a partial solution, then at the least such point we can join partial solutions and extend them, which is a contradiction. $`\square`$

**Definition 3 (row relations).** Let $`W`$ be a well-order of $`M`$, and let $`h \in \mathrm{Num}_M`$. We define the family of relations $`x \lhd_k b`$ ($`k \in \mathrm{Num}_M`$) in the same form as [Definition 6 of chapter 3](03-bm4-wo.md#36-ordinal-labels). $`x \lhd_k b`$ means that all of the following hold.

- $`x \lt_W b`$ and $`k \lt h`$.
- For each tuple $`f`$ of points below $`b`$ that is finite inside $`M`$, there is a tuple $`g`$ that satisfies the following for all $`i, j`$.
  - $`g_i \lt_W x`$. If $`f_i \lt_W x`$, then $`g_i = f_i`$.
  - For $`l \lt k`$, $`f_i \lhd_l b \Rightarrow g_i \lhd_l x`$.
  - $`f_i \lt_W f_j \Rightarrow g_i \lt_W g_j`$.
  - For $`l \lt h`$, $`f_i \lhd_l f_j \Rightarrow g_i \lhd_l g_j`$.

There are two differences from [chapter 3](03-bm4-wo.md#36-ordinal-labels). The lengths of tuples and the row indices are numbers of $`M`$, and the fixed points are "all points below $`x`$".

**Property 2.** For each well-order $`W`$ of $`M`$ and each $`h`$, there is exactly one set $`E`$ that represents a family of relations satisfying Definition 3.

**Proof.** The right-hand side of Definition 3 uses only the values at the pairs $`(f_j, l)`$, $`(b, l)`$, $`(x, l)`$ that come before $`(b, k)`$. The lexicographic order of the pairs $`(b, k)`$ is a well-order of $`M`$. We use Lemma 1. Uniqueness is also shown by a least counterexample with respect to the same order. $`\square`$

If we take $`E`$ and $`W`$ as parameters, the formula of the right-hand side can be written with number quantifiers only.

**Property 3.**

1. $`\lhd_k`$ is transitive.
2. $`x \lhd_k b`$ and $`l \lt k`$ imply $`x \lhd_l b`$.
3. $`x \lhd_k b`$ is determined only by $`\mathrm{otp}(W, x)`$ and $`\mathrm{otp}(W, b)`$. The same holds between different well-orders.

**Proof sketch.** Item 1 is the composition of copies. For item 3, we transfer a least counterexample by an isomorphism between the well-orders and derive a contradiction. $`\square`$

**Lemma 2 (block reflection).** Assume $`x \lhd_k b`$. Let a tuple $`f`$ below $`x`$ (of length $`w`$) and a tuple $`u`$ at or above $`x`$ and below $`b`$ (of length $`z`$) be given. $`w, z`$ may be numbers of $`M`$. Then there is a tuple $`v`$ (of length $`z`$) that satisfies the following.

- $`v_j \lt_W x`$, $`f_i \lt_W v_j`$.
- For all $`l`$, $`f_i \lhd_l u_j \Rightarrow f_i \lhd_l v_j`$.
- The order and the row relations inside $`u`$ are transferred to $`v`$.
- For $`l \lt k`$, $`u_j \lhd_l b \Rightarrow v_j \lhd_l x`$.

**Proof.** We apply $`x \lhd_k b`$ to the tuple obtained by joining $`f`$ and $`u`$. Since $`f`$ is below $`x`$, it is fixed. Let $`v`$ be the second half of the image. $`\square`$

Lemma 2 is the form inside $`M`$ of [the finite reflection principle of chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem) (Definition 4). It is used in chapter 10.

## 8.4 Closed cuts and the seed

**Definition 4 (closed cuts).** $`a \lt_W b`$ in $`W`$ is a **closed cut** if, for each tuple $`f`$ below $`b`$ that is finite inside $`M`$, there is a tuple $`g`$ that satisfies the following.

- $`g_i \lt_W a`$. If $`f_i \lt_W a`$, then $`g_i = f_i`$.
- It preserves the order and $`\lhd_l`$ ($`l \lt h`$).
- For $`l \lt h`$, $`f_i \lhd_l b \Rightarrow g_i \lhd_l b`$.

**Lemma 3.** If $`a \lt_W b`$ is a closed cut, then there is $`p \lt_W a`$ such that $`p \lhd_k a`$ for all $`k \lt h`$.

**Proof sketch.** It is the same as [Lemma 7 of chapter 3](03-bm4-wo.md#36-ordinal-labels). First we show $`x \lhd_k a \iff x \lhd_k b`$ for all $`k`$ and $`x \lt_W a`$. For this, we form by comprehension the set of $`k`$ for which this equivalence fails, and we take its least element. This works even when $`k`$ is not standard. $`\square`$

**Lemma 4 (cliques).** Assume $`p \lhd_h a`$. For each number $`n`$ of $`M`$, there is a tuple $`f`$ of length $`n`$ that satisfies the following.

- $`f_i \lt_W p`$, and $`f_i \lhd_k p`$ for $`k \lt h`$.
- If $`i \lt j`$, then $`f_i \lt_W f_j`$, and $`f_i \lhd_k f_j`$ for $`k \lt h`$.

**Proof.** We use induction on $`n`$ inside $`M`$. By $`p \lhd_h a`$, we map below $`p`$ the tuple obtained by appending the point $`p`$ to the end of a tuple $`f`$ of length $`n`$. Since $`f`$ is below $`p`$, it is fixed. The new point $`v`$ satisfies $`v \lt_W p`$. Since $`p \lhd_l a`$ for $`l \lt h`$, the boundary condition gives $`v \lhd_l p`$. $`f_i \lhd_l p`$ is transferred to $`f_i \lhd_l v`$. $`\square`$

The relation of row $`h`$ is used only to carry the boundary conditions of the rows $`l \lt h`$. This is the reason why, for representations of height $`H`$, we add one row and take the seed for $`H+1`$ (section 8.8).

## 8.5 Names and the hull

To find a closed cut, we use the collection of "named order types". Below, $`H`$ is a natural number of the metatheory.

**Definition 5 (positive diagrams).** The vocabulary consists of the binary symbols $`\lt`$, $`R_0, \ldots, R_{H-1}`$, equality, and the unary symbols $`T_0, \ldots, T_{H-1}`$. $`R_r(x, y)`$ is read as "$`x \lhd_r y`$ in the chart of $`x`$ and $`y`$". $`T_r(x)`$ is read as "$`x \lhd_r \infty`$" of section 8.6. Both are determined by order types only.

- A **diagram code** $`c`$ is a number that combines a width $`w`$ (a number of $`M`$) and a table of which atomic formulas $`x_i \lt x_j`$, $`R_r(x_i, x_j)`$, $`T_r(x_i)`$ are required.
- A **realization** is a tuple $`(x_0, \ldots, x_{w-1})`$ of points of one well-order that satisfies all atomic formulas of the table.
- A **least realization** is a realization whose sequence of order types is lexicographically least. If there is a realization, then there is also a least realization. Two least realizations have the same order type at each coordinate.
- The number $`\langle c, \langle w, i \rangle \rangle`$ **denotes** the order type of coordinate $`i`$ of the least realization of $`c`$. An order type that is denoted is called **named**. The collection of named order types is called the **hull**.

The existence of a least realization is shown by induction inside $`M`$ on the length of prefixes. Each coordinate is made least by the least-element condition of one chart. No choice function is used.

**Lemma 5 (closure under parameters).** Let $`u`$ be a tuple that is finite inside $`M`$, and let $`I`$ be a set of indices. Assume that the order type of every coordinate $`u_i`$ with $`i \in I`$ is named. Then there is a tuple $`v`$ of the same length that satisfies the following.

- The order type of every coordinate of $`v`$ is named.
- Every positive atomic formula that holds in $`u`$ also holds in $`v`$.
- If $`i \in I`$, then the order types of $`v_i`$ and $`u_i`$ are equal.

**Proof sketch.** We gather one least realization $`t`$ that contains all the names of the coordinates in $`I`$. We take the least realization of the diagram of the tuple obtained by joining $`t`$ and $`u`$, and we let $`v`$ be its second half. By minimality, the types of the first half are the same as those of $`t`$. The fact that the parameter coordinates in $`t`$ and $`u_i`$ have the same type is transferred to the least realization as an equality atomic formula. Hence the types of $`v_i`$ and $`u_i`$ are equal. Since the coordinates of $`v`$ are coordinates of a least realization, they are named. $`\square`$

The hull is closed under positive diagrams with named parameters. This is similar to a Skolem hull. Least realizations are used instead of Skolem functions.

## 8.6 The formal endpoint

$`M`$ need not have a single chart that contains all order types. So we express by formulas a formal endpoint $`\infty`$ that corresponds to "above all order types".

**Definition 6 (formal rows).** For $`k \lt H`$ of the metatheory, we define a property $`(A, a) \models {\lhd_k} \infty`$ of pointed well-orders by external recursion on $`k`$. It is the following condition.

- For every well-order $`W`$ of $`M`$ and every tuple $`f`$ of points of $`W`$ that is finite inside $`M`$, there is a tuple $`g`$ of $`A`$ below $`a`$ that satisfies the following.
  - If $`\mathrm{otp}(W, f_i) \lt \mathrm{otp}(A, a)`$, then the order types of $`g_i`$ and $`f_i`$ are equal.
  - For $`l \lt k`$, $`(W, f_i) \models {\lhd_l} \infty \Rightarrow g_i \lhd_l a`$.
  - It preserves the order and the rows $`\lhd_l`$ ($`l \lt H`$).

There is one formula for each $`k`$, and the formula for $`k`$ contains the formulas for $`l \lt k`$. When $`H`$ changes, the family of formulas also changes. Therefore this construction works only for an externally fixed $`H`$.

**Definition 7 (formal closed cuts).** $`(A, a)`$ is a **formal closed cut** if, for every well-order $`W`$ of $`M`$ and every finite tuple $`f`$ of points of $`W`$, there is a tuple $`g`$ of $`A`$ below $`a`$ that preserves the types of the points whose order types are below $`\mathrm{otp}(A, a)`$, preserves $`{\lhd_r} \infty`$ in both directions for $`r \lt H`$, and preserves the order and the rows.

**Lemma 6.** If $`(A, a)`$ is a formal closed cut, then there is $`p \lt_A a`$ such that $`p \lhd_r a`$ for all $`r \lt H`$.

**Proof sketch.** By external induction on $`r \lt H`$, we show $`(A, x) \models {\lhd_r} \infty \iff x \lhd_r a`$ for $`x \lt_A a`$. Then we use the same argument as in Lemma 3. $`\square`$

## 8.7 The first gap

**Lemma 7 (the first gap).** There is an order type $`\alpha`$ that is not named such that every order type below $`\alpha`$ is named. Moreover, one of the following holds.

1. Every named order type is below $`\alpha`$.
2. There is a named order type $`\beta \gt \alpha`$ such that the named order types below $`\beta`$ are exactly the order types below $`\alpha`$.

**Proof sketch.** We collect the least number that denotes each order type, and we make a well-order of $`M`$ that lists these numbers in the order of their types. The existence of a type that is not named is shown from the fact that there is no bounded embedding of the order of names into itself. The first gap is the least element of the set of positions that are not named. $`\beta`$ is the least element of the set of names that denote types above $`\alpha`$. $`\square`$

**Lemma 8.**

- In case 1 of Lemma 7, a point $`(A, a)`$ of type $`\alpha`$ is a formal closed cut.
- In case 2, for a point $`b`$ of type $`\beta`$ and a point $`a \lt b`$ of type $`\alpha`$ in the same chart, $`a \lt b`$ is a closed cut.

**Proof sketch.** In case 1, let a tuple $`f`$ be given. Let $`I`$ be the set of coordinates whose types are below $`\alpha`$. They are named. By Lemma 5, we obtain a tuple $`v`$ all of whose coordinates are named. Since every named type is below $`\alpha`$, $`v`$ can be realized in $`A`$ below $`a`$. The positive atomic formulas are transferred to $`v`$.

In case 2, we append $`b`$ to the end of a tuple $`f`$ below $`b`$. Let $`I`$ be the set of the coordinates below $`a`$ and the last coordinate. By Lemma 5, we obtain $`v`$. The type of the last coordinate of $`v`$ is $`\beta`$, and the other coordinates are below it and named, so they are below $`\alpha`$. The row relations $`R_l(\cdot, b)`$ to the last coordinate become the boundary conditions $`\lhd_l b`$ of the closed cut. $`\square`$

## 8.8 The seed and initial representations

**Theorem 1 (the seed).** Let $`M`$ be a model of Z₂, and let $`H`$ be a natural number of the metatheory. There are a well-order $`B`$ of $`M`$, its row relations $`E`$ of height $`\bar H`$, and points $`p \lt_B a`$ such that $`p \lhd_k a`$ for all $`k \lt \bar H`$. $`\bar H`$ is the numeral $`S^H(0)`$ of $`H`$.

**Proof.** By Lemma 7 and Lemma 8, there is a closed cut or a formal closed cut. In the former case we use Lemma 3, and in the latter case we use Lemma 6. In the latter case, we move to the chart obtained by adding a greatest point above the point $`a`$, and we recompute the row relations (item 3 of Property 3). $`\square`$

The only numbers of $`M`$ below $`H`$ are the numerals $`\bar 0, \ldots, \overline{H-1}`$. Hence "for all $`k \lt \bar H`$" is the same as the $`H`$ external cases.

**Definition 8 (bounded representations).** Let $`W`$ be a well-order of $`M`$, and let $`E`$ be its row relations. A **diagram** $`(w, e)`$ is a pair of a width $`w`$ and a table $`e`$ of marks. $`\mathrm{Mark}(e, k, i, j)`$ represents the mark "column $`i`$ is a $`k`$-[ancestor](01-bm4.md#12-parents-and-ancestors) of column $`j`$". We define $`\mathrm{Rep}(w, e; f, b)`$ as follows.

- $`b \in F_W`$, $`f`$ is a tuple of length $`w`$, and $`f_i \lt_W b`$.
- If $`i \lt j`$, then $`f_i \lt_W f_j`$.
- If $`k \lt \bar H`$ and $`\mathrm{Mark}(e, k, i, j)`$, then $`f_i \lhd_k f_j`$.

A diagram whose marks are only on pairs with $`i \lt j`$ is called **forward**.

$`\mathrm{Rep}`$ is the form inside $`M`$ of the "stable representation bounded by $`b`$" of [chapter 3](03-bm4-wo.md#34-label-frames-and-the-expansion-theorem). The ancestor table of a BM4 array is forward.

**Theorem 2 (initial representations).** Let $`M`$ be a model of Z₂, and let $`H`$ be a natural number of the metatheory. There are a well-order $`W`$ of $`M`$, its row relations $`E`$ of height $`\overline{H+1}`$, and a point $`p \in F_W`$ such that every forward diagram $`(w, e)`$ of height $`\bar H`$ satisfies $`\mathrm{Rep}(w, e; f, p)`$ for some $`f`$. $`w`$ may be any number of $`M`$.

**Proof.** We apply Theorem 1 to $`H+1`$ and obtain $`p \lhd_k a`$ ($`k \le H`$). In particular, $`p \lhd_H a`$. By Lemma 4, for each $`w`$ we take a clique $`f`$ of length $`w`$ below $`p`$. Since every mark of a forward diagram is on a pair with $`i \lt j`$, the relations $`f_i \lhd_k f_j`$ of the clique satisfy it. $`\square`$

One clique represents all forward diagrams of the same width.

## Use in this repository

| Used in | Terms used |
|---|---|
| [10 BM4 upper bound 4](10-bm4-upper-soundness.md) | least number principle, charts, well-orders of $`M`$, row relations, Lemma 1, Lemma 2, Property 3, Definition 8, Theorem 2 |
| README "Shape of the proof" | Theorem 1, Lemma 7 |
