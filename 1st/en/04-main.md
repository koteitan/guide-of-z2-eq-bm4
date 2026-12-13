[←← Root](../README.md) | [← Previous](03-bm4-wo.md) | [English](04-main.md) | [Japanese](../ja/04-main.md) | [Next →](05-bm4-lower-calculus.md)

# 4. The main theorem and the shape of the proof

Prerequisites

| Chapter | Terms used here |
|---|---|
| [1 BM4](01-bm4.md) | height, copy, seed $`E_h`$, generated array $`\mathcal G`$, Example 4 |
| [2 Z₂](02-z2.md) | presentation, $`\prec_\varphi`$, $`\Vert \mathrm{Z}_2\Vert`$ |
| [3 Well-ordering of BM4](03-bm4-wo.md) | strict well-order, the BM4 order $`\lt`$, $`\Vert \mathrm{BM4}\Vert`$, Theorem 1, Theorem 2, Lemma 3 |

This chapter states the main theorem and splits it into 2 inequalities. It summarizes in which chapter each inequality is proved.

## 4.1 The main theorem

**Theorem 1 (main theorem).**

```math
\|\mathrm{Z}_2\| = \|\mathrm{BM4}\|
```

The proof consists of the following 2 inequalities.

- **BM4 lower bound** $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$: we build an embedding from proofs in Z₂ into arrays of BM4 (chapters 5 and 6).
- **BM4 upper bound** $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$: for each height $`h`$, we build a [presentation](02-z2.md#25-the-minimum-principle-and-presentations) that contains BM4 below the [seed](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation) $`E_h`$ (chapters 7 to 11).

"BM4 lower bound" means the inequality $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$. This inequality bounds $`\|\mathrm{BM4}\|`$ from below. "BM4 upper bound" means the inequality $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$. This inequality bounds $`\|\mathrm{BM4}\|`$ from above.

The whole proof is carried out in the metatheory (set theory). The well-ordering of BM4 in chapter 3 was also proved with ordinals of the metatheory.

## 4.2 Preliminaries on BM4

The proof of the main theorem uses the following facts about BM4. $`\mathrm{ht}(A)`$ is the [height](01-bm4.md#11-arrays) (the number of rows) of an array $`A`$.

**Property 1 (well-ordering).** $`(\mathcal G, \lt)`$ is a strict well-order. That is, $`\lt`$ is well-founded and transitive, and for $`A, B \in \mathcal G`$ one of $`A = B`$, $`A \lt B`$ and $`B \lt A`$ holds.

**Proof.** This is [Theorem 2 of chapter 3](03-bm4-wo.md#36-ordinal-labels). $`\square`$

**Property 2 (the height does not increase).** $`\mathrm{ht}(A[n]) \le \mathrm{ht}(A)`$. Hence if $`A \lt B`$ then $`\mathrm{ht}(A) \le \mathrm{ht}(B)`$.

**Proof.** The columns of a [copy](01-bm4.md#13-expansion) $`B_q`$ have the same number of rows as the columns of $`A`$. $`\mathrm{trim}`$ only removes rows. $`\square`$

**Property 3.** $`\mathrm{ht}(E_h) = h`$, and if $`h \lt h'`$ then $`E_h \lt E_{h'}`$.

**Proof.** By [Example 4 of chapter 1](01-bm4.md#14-seeds-generated-arrays-and-the-bm4-relation), $`E_{h+1}[1] = E_h`$. $`\square`$

**Lemma 1 (below a taller seed).** If $`A \in \mathcal G`$ and $`\mathrm{ht}(A) \lt h`$, then $`A \lt E_h`$.

**Proof.** By Property 1, one of $`A = E_h`$, $`A \lt E_h`$ and $`E_h \lt A`$ holds. If $`A = E_h`$, then $`\mathrm{ht}(A) = h`$, which contradicts the assumption. If $`E_h \lt A`$, then by Property 2 and Property 3, $`h = \mathrm{ht}(E_h) \le \mathrm{ht}(A) \lt h`$, which is a contradiction. Hence $`A \lt E_h`$. $`\square`$

**Corollary 1.** $`\mathcal G = \bigcup_h \{A \in \mathcal G \mid A \lt E_h\}`$. Hence $`\|\mathrm{BM4}\|`$ is the supremum of the order types of the initial segments below the seeds.

```math
\|\mathrm{BM4}\| = \sup_h \mathrm{otp}\bigl(\{A \in \mathcal G \mid A \lt E_h\}, \lt\bigr)
```

**Proof.** By Lemma 1, every $`A \in \mathcal G`$ satisfies $`A \lt E_{\mathrm{ht}(A)+1}`$. $`\square`$

**Lemma 2 (least element).** Every nonempty subset $`P`$ of $`\mathcal G`$ has a least element. That is, there is an $`A \in P`$ such that $`A = B`$ or $`A \lt B`$ for every $`B \in P`$.

**Proof.** By the well-foundedness in Property 1, $`P`$ has a minimal element $`A`$. By trichotomy, a minimal element is a least element. $`\square`$

## 4.3 Shape of the BM4 lower bound

**Theorem 2 (BM4 lower bound).** Let $`\varphi`$ be a presentation, and let $`D`$ be a [derivation](02-z2.md#23-proof-system) of $`\mathrm{Min}(\varphi)`$ in Z₂. There are a natural number $`V`$ and an injection $`f : \mathbb N \to \{A \in \mathcal G \mid A \lt E_{V+3}\}`$ such that the following holds for all $`x, y`$.

```math
x \prec_\varphi y \iff f(x) \lt f(y)
```

$`V`$ is determined by $`D`$ and $`\varphi`$ alone.

The proof is given in chapters 5 and 6.

**Corollary 2.** $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$.

**Proof.** The $`f`$ of Theorem 2 is an order embedding from $`(\mathbb N, \prec_\varphi)`$ into the initial segment below $`E_{V+3}`$. Hence $`\mathrm{otp}(\mathbb N, \prec_\varphi) \le \|\mathrm{BM4}\|`$. We take the supremum over $`\varphi`$. $`\square`$

## 4.4 Shape of the BM4 upper bound

**Theorem 3 (BM4 upper bound).** For each $`h \in \mathbb N`$, there are a presentation $`\varphi_h`$ and a map $`g : \{A \in \mathcal G \mid A \lt E_h\} \to \mathbb N`$ such that the following holds.

```math
A \lt B \implies g(A) \prec_{\varphi_h} g(B)
```

The proof is given in chapters 7 to 11.

**Corollary 3.** $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$.

**Proof.** The $`g`$ of Theorem 3 is a strictly monotone map from the initial segment below $`E_h`$ into $`(\mathbb N, \prec_{\varphi_h})`$. Since there is a strictly monotone map between these well-orders, the order type of the initial segment is at most $`\mathrm{otp}(\mathbb N, \prec_{\varphi_h}) \le \|\mathrm{Z}_2\|`$. By Corollary 1, taking the supremum over $`h`$ gives $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$. $`\square`$

The main theorem follows from Corollary 2 and Corollary 3.

## 4.5 Overview of the proof

```mermaid
flowchart TB
  WO["3 Well-ordering of BM4"] --> LB["BM4 lower bound"]
  WO --> UB["BM4 upper bound"]
  C5["5 Compiling proofs"] --> C6["6 Machine and ranking"]
  C6 --> LB
  C7["7 Codes and the order"] --> C10["10 Soundness inside models"]
  C8["8 Reflection inside models"] --> C10
  C9["9 Certificates and the checker"] --> C10
  C10 --> C11["11 Completeness and assembly"]
  C11 --> UB
  LB --> MAIN["Main theorem"]
  UB --> MAIN
```

The 2 directions are paired as follows.

| | BM4 lower bound | BM4 upper bound |
|---|---|---|
| Starting point | a presentation $`\varphi`$ and its derivation $`D`$ | a height $`h`$ |
| What is built | an embedding $`\mathbb N \to \{A \lt E_{V+3}\}`$ | a presentation $`\varphi_h`$ and a map $`\{A \lt E_h\} \to \mathbb N`$ |
| Central idea | the derivation is run, and a BM4 array decreases at each stage of the run | inside each model of Z₂, arrays are given ordinal upper bounds, and expansion decreases the upper bound |
| Fact used from BM4 | the ancestor relation between copies (Lemma 3 of chapter 3) | the expansion theorem (Theorem 1 of chapter 3) |

## Use in this repository

| Used in | Terms used |
|---|---|
| [6 BM4 lower bound 2](06-bm4-lower-machine.md) | Theorem 2, Lemma 2 |
| [7 BM4 upper bound 1](07-bm4-upper-order.md) | Theorem 3, Property 2 |
| [11 BM4 upper bound 5](11-bm4-upper-assembly.md) | Theorem 3, Corollary 3 |
| README "Main theorem", "Shape of the proof" | Theorem 1, Theorem 2, Theorem 3 |
