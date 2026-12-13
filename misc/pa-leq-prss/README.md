[English](README.md) | [Japanese](README-ja.md) | [Main guide](../../1st/README.md)

# Proof of ‖PA‖ ≤ ‖PrSS‖

This document describes the method of the proof of the "BM4 lower bound" $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$ of the [main guide](../../1st/README.md) on a smaller pair. It uses Peano arithmetic PA instead of Z₂. It uses the primitive sequence system PrSS instead of BM4. Only the stage that shows the one-step descent uses a method different from the main guide.

Each chapter is available in English ([en/](en/)) and in Japanese ([ja/](ja/)).

## Chapters

| Chapter | Contents |
|---|---|
| [1. The primitive sequence system PrSS](en/01-prss.md) | sequences and expansion, seeds and generated sequences, correspondence with one-row arrays of BM4, the ordinal of PrSS |
| [2. Peano arithmetic PA and its proof-theoretic ordinal](en/02-pa.md) | language, axioms and derivations, standard models, the minimum principle and presentations, $`\Vert \mathrm{PA}\Vert`$ |
| [3. The main theorem and the shape of the proof](en/03-main.md) | main theorem, shape of the PrSS lower bound, differences from the main guide |
| [4. Turning derivations into programs](en/04-calculus.md) | types and ranks, programs and values, compilation, the challenger |
| [5. Executions and embedding](en/05-machine.md) | executions, Proposition 1 and its restatement, ranking and embedding, why Proposition 1 cannot be shown by the method of the main guide |
| [6. Proof of the one-step descent](en/06-descent.md) | ordinal evaluations, the lowering lemma, a lower bound for the seeds of PrSS, the proof of Proposition 1 |

## Main theorem

```math
\|\mathrm{PA}\| \le \|\mathrm{PrSS}\|
```

- The left side is the proof-theoretic ordinal of PA. It is the supremum of the order types of computable linear orders on $`\mathbb N`$ that are given by arithmetical formulas and whose minimum principle PA proves (chapter 2).
- The right side is the order type of the order that expansion defines on the generated sequences of the primitive sequence system (PrSS) (chapter 1).
- Following the names in the main guide, we call this inequality the "PrSS lower bound".

## What this document shows and what it does not show

- What it shows:
  - That the PrSS order is a well-order. We identify PrSS with the one-row arrays of BM4, and we derive this from chapter 3 of the main guide (chapter 1).
  - Turning derivations in PA into programs and connecting them with the challenger. This is chapter 5 of the main guide with the parts about sets removed. Proof sketches are given (chapter 4).
  - That the main theorem follows from Proposition 1. Proposition 1 assigns sequences of PrSS to the executions of the program made from a derivation, so that every step decreases the sequence (chapters 3 and 5).
  - That Proposition 1 is equivalent to "the height of the tree of executions is smaller than the order type below a seed of PrSS" (Property 1 of chapter 5).
  - That Proposition 1 holds for every presentation and every derivation of its minimum-principle sentence. It is shown by assigning ordinal evaluations to configurations and by lowering the level of the evaluation one rank of types at a time (chapter 6).
- What it does not show:
  - The converse inequality $`\|\mathrm{PrSS}\| \le \|\mathrm{PA}\|`$ (the PrSS upper bound).
  - A proof of Proposition 1 by the method of the main guide. Chapter 6 of the main guide shows a claim of the same form with arrays of BM4 that have $`V+2`$ rows. That method uses one row of the array for each rank of types. PrSS has one row, so that method cannot be used (section 5.4 of chapter 5).
- $`\|\mathrm{PA}\| = \varepsilon_0`$ (Gentzen) and $`\|\mathrm{PrSS}\| = \varepsilon_0`$ are known. This document does not use these facts.

## Shape of the proof

The proof consists of the same 4 stages as chapters 5 and 6 of the main guide.

1. A derivation of the minimum principle is compiled into a program in continuation-passing style (chapter 4).
2. The program is linked with a challenger that claims a descending sequence (chapter 4).
3. A sequence of PrSS is assigned to each execution, so that every step strictly decreases the sequence. This is Proposition 1 (stated in chapter 5 and proved in chapter 6).
4. Let $`f(x)`$ be the least sequence among the sequences that can be reached by executions that use only answers from a descending sequence starting at $`x`$. Then $`y \prec_\varphi x`$ implies $`f(y) \lt f(x)`$. This gives an order embedding (chapter 5).

Stages 1, 2 and 4 are the same arguments as in the main guide. Only stage 3 is shown by a method different from the main guide (chapter 6).

## How to read

- The correspondence is easier to follow if chapters 1 to 6 of the main guide are read first. The "Prerequisites" table at the top of each chapter also lists which terms of the main guide the chapter uses.
- The main points of the method of the main guide are in section 5.3 of chapter 5 (the argument that builds an embedding from a descent) and in section 5.4 (the reason for using rows for types).
- Chapter 6 does not use the machine of the main guide. It shows the one-step descent by ordinal evaluations.

The formulas are written in the forms that GitHub renders (`` $`…`$ `` and ```` ```math ````).
