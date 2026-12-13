[←← Root](../README.md) | [← Previous](02-pa.md) | [English](03-main.md) | [Japanese](../ja/03-main.md) | [Next →](04-calculus.md)

# 3. The main theorem and the shape of the proof

Prerequisites

| Chapter | Terms used here |
|---|---|
| [1 PrSS](01-prss.md) | seed $`T_h`$, generated sequence $`\mathcal G`$, the PrSS order $`\lt`$, $`\Vert \mathrm{PrSS}\Vert`$, Theorem 1 |
| [2 PA](02-pa.md) | presentation, $`\prec_\varphi`$, $`\Vert \mathrm{PA}\Vert`$ |
| [Main guide 4 Main theorem and the shape of the proof](../../../1st/en/04-main.md) | BM4 lower bound, Theorem 2, Corollary 2 |

This chapter states the main theorem of this document. It compares the shape of its proof with that of the main guide.

## 3.1 The main theorem

**Theorem 1 (PrSS lower bound).** The following holds.

```math
\|\mathrm{PA}\| \le \|\mathrm{PrSS}\|
```

- Following the "BM4 lower bound" of the main guide, we call this inequality the **PrSS lower bound**. This inequality bounds $`\|\mathrm{PrSS}\|`$ from below.
- We do not treat the converse inequality $`\|\mathrm{PrSS}\| \le \|\mathrm{PA}\|`$ (the PrSS upper bound).
- The proof uses a one-step descent (Proposition 1 of chapter 5). It cannot be shown by the method of the main guide. The reason is given in section 5.4 of chapter 5. This document shows it by another method in chapter 6.
- $`\|\mathrm{PA}\| = \varepsilon_0`$ and $`\|\mathrm{PrSS}\| = \varepsilon_0`$ are known. This document does not use these facts.

The whole proof is carried out in the metatheory (set theory).

## 3.2 Preliminaries on PrSS

**Lemma 1 (least element).** Every nonempty subset $`\mathcal S`$ of $`\mathcal G`$ has a least element. That is, there is an $`A \in \mathcal S`$ such that $`A = A'`$ or $`A \lt A'`$ for every $`A' \in \mathcal S`$.

**Proof.** By the well-foundedness in [Theorem 1 of chapter 1](01-prss.md#13-correspondence-with-one-row-arrays-of-bm4), $`\mathcal S`$ has a minimal element $`A`$. By trichotomy, a minimal element is a least element. $`\square`$

## 3.3 Shape of the PrSS lower bound

**Theorem 2.** Let $`\varphi`$ be a presentation, and let $`D`$ be a derivation of $`\mathrm{Min}(\varphi)`$ from PA. Then there are a natural number $`h`$ and an injection $`f : \mathbb N \to \{A \in \mathcal G \mid A \lt T_h\}`$ such that the following holds for all $`x, y`$.

```math
x \prec_\varphi y \iff f(x) \lt f(y)
```

The proof is given in chapters 4, 5 and 6. With the $`V`$ of Definition 9 of chapter 4, we can take $`h := V + 3`$ ([Corollary 4 of chapter 6](06-descent.md#69-proposition-1)).

**Corollary 1.** $`\|\mathrm{PA}\| \le \|\mathrm{PrSS}\|`$.

**Proof.** Let $`\varphi`$ be a presentation. By condition 4 of a presentation, there is a derivation $`D`$ of $`\mathrm{Min}(\varphi)`$ from PA. The $`f`$ of Theorem 2 is an order embedding from $`(\mathbb N, \prec_\varphi)`$ into the initial segment below $`T_h`$. If there is an order embedding from a well-order into a well-order, then the order type of the first is at most the order type of the second. Hence $`\mathrm{otp}(\mathbb N, \prec_\varphi) \le \|\mathrm{PrSS}\|`$. We take the supremum over $`\varphi`$. $`\square`$

## 3.4 Shape of the proof

The proof of Theorem 2 consists of the same 4 stages as [chapters 5 and 6 of the main guide](../../../1st/en/05-bm4-lower-calculus.md).

1. Turn $`D`$ into a typed program (chapter 4).
2. Connect that program with an opponent that tries to refute $`\mathrm{Min}(\varphi)`$ (the challenger), and combine them into one program $`c_D`$ (chapter 4).
3. Assign a sequence of PrSS to each execution from $`c_D`$, so that at each step the sequence strictly decreases in the PrSS order. This is Proposition 1 (stated in chapter 5 and proved in chapter 6).
4. From the decreasing sequences, build an order embedding $`f`$ of $`(\mathbb N, \prec_\varphi)`$ into PrSS (chapter 5).

```mermaid
flowchart TB
  C1["1 PrSS"] --> C5["5 Executions and embedding"]
  C2["2 PA"] --> C4["4 Compilation and the challenger"]
  C4 --> C5
  C5 --> C6["6 One-step descent"]
  C1 --> C6
  C4 --> C6
  C5 --> MAIN["Main theorem"]
  C6 --> MAIN
```

The differences from the main guide are as follows.

| | Main guide | This document |
|---|---|---|
| Theory | Z₂ | PA |
| Sets | set variables, comprehension, extensionality | only a predicate symbol $`P`$ without axioms |
| Induction | one sentence about sets | a schema with one instance for each formula |
| Commands | call, alloc, allocBatch, fresh, pack, unpack, first, next | call, alloc, allocBatch, first, next |
| What decreases | arrays of BM4 ($`V+2`$ rows) | sequences of PrSS (1 row) |
| One-step descent | proved by arrays of BM4 (Theorem 1 of chapter 6 of the main guide) | proved by ordinal evaluations (Theorem 3 of chapter 6) |
| Embedding | Theorem 2 of chapter 6 of the main guide | Theorem 1 of chapter 5 |

Stages 1, 2 and 4 are the arguments of the main guide with the parts about sets removed. Only stage 3 is shown by a method different from the main guide. Section 5.4 of chapter 5 gives the reason why the method of the main guide cannot show stage 3 for PrSS.

## Use in this repository

| Used in | Terms used |
|---|---|
| [4 Turning derivations into programs](04-calculus.md) | Theorem 2 |
| [5 Executions and embedding](05-machine.md) | Theorem 2, Lemma 1 |
| [6 Proof of the one-step descent](06-descent.md) | Theorem 1, Theorem 2 |
| README "Main theorem", "Shape of the proof" | Theorem 1, Theorem 2 |
