[←← Root](../README.md) | [← Previous](06-bm4-lower-machine.md) | [English](07-bm4-upper-order.md) | [Japanese](../ja/07-bm4-upper-order.md) | [Next →](08-bm4-upper-models.md)

# 7. BM4 upper bound 1: codes of arrays and the padded order

Prerequisites

| Chapter | Terms used here |
|---|---|
| [1 BM4](01-bm4.md) | expansion, seed, $`\mathcal G`$, $`\lt`$ |
| [2 Z₂](02-z2.md) | arithmetical formula, computable relation, presentation |
| [3 Well-ordering of BM4](03-bm4-wo.md) | the BM4 order |
| [4 Main theorem and the shape of the proof](04-main.md) | Theorem 3, Property 1, Property 2 |

From this chapter through chapter 11, we prove [Theorem 3 of chapter 4](04-main.md#44-shape-of-the-bm4-upper-bound) (the BM4 upper bound). Fix one height $`h`$. This chapter defines an order $`\sqsubset_h`$ on $`\mathbb N`$. $`\sqsubset_h`$ arranges the codes of BM4 arrays in [the BM4 order](03-bm4-wo.md#37-the-bm4-order-and-the-ordinal-of-bm4) and puts the other numbers in front of them as padding. In chapter 10, we construct an [arithmetical formula](02-z2.md#21-language) $`\varphi_h`$ that defines $`\sqsubset_h`$.

## 7.1 Codes of arrays

**Definition 1 (codes).** Fix a computable surjection from $`\mathbb N`$ onto $`\mathbb N \times (\mathbb N \text{-valued finite sequences})`$. When this surjection maps $`n`$ to $`(h', (s_0, \ldots, s_{k-1}))`$, we define the following.

```math
\mathrm{dec}(n) := E_{h'}[s_0][s_1] \cdots [s_{k-1}]
```

- $`\mathrm{dec}`$ is a surjection from $`\mathbb N`$ onto $`\mathcal G`$.
- For $`A \in \mathcal G`$, $`\mathrm{code}(A)`$ is the least $`n`$ with $`\mathrm{dec}(n) = A`$.
- Let $`\mathrm{norm}(n) := \mathrm{code}(\mathrm{dec}(n))`$. We have $`\mathrm{norm}(n) \le n`$, and $`\mathrm{norm}(m) = \mathrm{norm}(n) \iff \mathrm{dec}(m) = \mathrm{dec}(n)`$.

**Property 1.** $`\mathrm{dec}`$, the height of an array, [expansion](01-bm4.md#13-expansion), the [ancestor](01-bm4.md#12-parents-and-ancestors) relation $`x \prec_k t`$ and $`\mathrm{norm}`$ are primitive recursive.

**Proof sketch.** If arrays are represented by numbers, the computation of expansions and parents can be written with bounded search and bounded iteration. $`\mathrm{norm}(n)`$ is found by a bounded search over the numbers at most $`n`$. $`\square`$

**Property 2.** For each primitive recursive function $`F`$, there is an arithmetical formula $`\gamma_F(x, y)`$ with only number quantifiers such that $`\gamma_F(x, y) \iff F(x) = y`$ in $`\mathbb N`$.

**Proof sketch.** We use induction on the schemas of primitive recursion. In the case of the primitive recursion schema, we encode the course of the computation as one number with Gödel's $`\beta`$ function. $`\square`$

Nothing is guaranteed about what $`\gamma_F`$ means in a [model](02-z2.md#24-models) of Z₂ other than $`\mathbb N`$. The construction of chapter 10 is designed so that it does not rely on this meaning.

## 7.2 The padded order

**Definition 2 (active codes).** A number $`n`$ is **active at height $`h`$** if $`\mathrm{norm}(n) = n`$ and $`\mathrm{ht}(\mathrm{dec}(n)) \le h`$. We write this as $`\mathrm{Act}_h(n)`$. The active codes correspond one-to-one to the [generated arrays](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation) of height at most $`h`$.

**Definition 3 (the padded order).** We define $`y \sqsubset_h x`$ to hold if one of the following three conditions holds.

1. $`\lnot \mathrm{Act}_h(y)`$, $`\lnot \mathrm{Act}_h(x)`$, and $`y \lt x`$ (numerical order).
2. $`\lnot \mathrm{Act}_h(y)`$ and $`\mathrm{Act}_h(x)`$.
3. $`\mathrm{Act}_h(y)`$, $`\mathrm{Act}_h(x)`$, and $`\mathrm{dec}(y) \lt \mathrm{dec}(x)`$ (the BM4 order).

The numbers that are not active come first, in numerical order. The active codes come after them, in the BM4 order.

**Example 1.** The generated arrays of height 0 are the arrays $`()^k`$ ($`k \ge 0`$), which consist of $`k`$ columns with 0 rows. If $`k \ge 1`$, then $`()^k = E_1[k-1]`$, and $`()^0 = \varnothing = E_1[0][0]`$. The columns of $`()^k`$ have no parents, so $`()^k[n] = ()^{k-1}`$. Hence, in the BM4 order, $`()^j \lt ()^k \iff j \lt k`$. Hence, when $`h = 0`$, $`\sqsubset_0`$ is the order that lists the numbers that are not active in numerical order, followed by $`\mathrm{code}(()^0), \mathrm{code}(()^1), \ldots`$. This was derived by hand from the definitions.

**Property 3.** $`\sqsubset_h`$ is a strict total order on $`\mathbb N`$.

**Proof.** We split into cases by whether the numbers are active. Between active codes, we use the transitivity and the trichotomy of the BM4 order ([Property 1 of chapter 4](04-main.md#42-preliminaries-on-bm4)). If $`\mathrm{dec}(y) = \mathrm{dec}(x)`$, then $`y = x`$, because both are values of $`\mathrm{norm}`$. $`\square`$

**Property 4.** $`\sqsubset_h`$ is computable.

**Proof.** $`y \sqsubset_h x`$ can be written as an existential quantification of a primitive recursive predicate. In case 3, the witness is the sequence of expansion indices from $`\mathrm{dec}(x)`$ to $`\mathrm{dec}(y)`$. By Property 3, the complement $`\lnot (y \sqsubset_h x)`$ is equivalent to $`y = x \lor x \sqsubset_h y`$, so it can also be written in the same form. Both are recursively enumerable, so the relation is computable by Post's theorem. $`\square`$

The proof that the complement is recursively enumerable uses the trichotomy of the BM4 order.

**Lemma 1 (embedding below the seed).** If $`A, B \lt E_h`$ and $`A \lt B`$, then $`\mathrm{code}(A) \sqsubset_h \mathrm{code}(B)`$.

**Proof.** We have $`\mathrm{ht}(E_h) = h`$, and the height does not increase under expansion ([Property 2 of chapter 4](04-main.md#42-preliminaries-on-bm4)). Hence $`\mathrm{ht}(A), \mathrm{ht}(B) \le h`$, and $`\mathrm{code}(A)`$ and $`\mathrm{code}(B)`$ are active. Case 3 of Definition 3 applies. $`\square`$

The map $`\mathrm{code}`$ of Lemma 1 is the $`g`$ of [Theorem 3 of chapter 4](04-main.md#44-shape-of-the-bm4-upper-bound). What remains is to construct a [presentation](02-z2.md#25-the-minimum-principle-and-presentations) $`\varphi_h`$ that defines $`\sqsubset_h`$. That is, we construct an arithmetical formula $`\varphi_h`$ that satisfies the following two conditions.

- $`\varphi_h(y, x) \iff y \sqsubset_h x`$ in $`\mathbb N`$.
- $`\mathrm{Z}_2 \vdash \mathrm{Min}(\varphi_h)`$.

The first condition alone follows at once from Property 2. The difficult condition is the second. $`\mathrm{Min}(\varphi_h)`$ must be true in every model of Z₂ (we use the completeness theorem of chapter 11). In nonstandard models, the meaning of the formulas of Property 2 is not guaranteed. Therefore, in chapter 9, we introduce "certificates" that are attached to each single step of an expansion.

## Use in this repository

| Used in | Terms used |
|---|---|
| [10 BM4 upper bound 4](10-bm4-upper-soundness.md) | $`\mathrm{dec}`$, $`\mathrm{Act}_h`$, $`\sqsubset_h`$, Property 2 |
| [11 BM4 upper bound 5](11-bm4-upper-assembly.md) | Property 3, Property 4, Lemma 1 |
| README "Shape of the proof" | $`\sqsubset_h`$ |
