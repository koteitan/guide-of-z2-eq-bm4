[English](README.md) | [Japanese](README-ja.md)

# Lean formalization of ‖PA‖ ≤ ‖PrSS‖

This directory formalizes the proof of the guide in [`..`](..) in Lean 4. It uses the definitions and the compiler of the upstream project [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4) (revision `9bd7bb0`).

## Main theorem

```lean
theorem PaLeqPrss.OneSorted.pa_le_prss_unconditional :
    ordinal ≤ PaLeqPrss.PrSS.ordinal
```

- `ordinal` is $`\|\mathrm{PA}\|`$ (Definition 8 of chapter 2). `PaLeqPrss.PrSS.ordinal` is $`\|\mathrm{PrSS}\|`$ (Definition 8 of chapter 1).
- The theorem has no hypothesis. It is `pa_le_prss` applied to `assumption1`.

```lean
theorem PaLeqPrss.OneSorted.pa_le_prss
    (assumption : ∀ p : Presentation, ∃ h, Machine.Assumption1 (Machine.initial p.program) h) :
    ordinal ≤ PaLeqPrss.PrSS.ordinal

theorem PaLeqPrss.OneSorted.assumption1 (p : Presentation) :
    ∃ h, Machine.Assumption1 (Machine.initial p.program) h
```

- `Presentation` is a presentation $`(\varphi, D)`$ of PA (Definition 7 of chapter 2). $`D`$ is a derivation of $`\mathrm{Min}(\varphi)`$ in PA.
- `p.program` is the program $`c_D`$ (Definition 9 of chapter 4). `Machine.initial p.program` is the initial configuration $`K_0 = \langle c_D, [\,] \rangle`$.
- `Machine.Assumption1 K₀ h` is Proposition 1 of chapter 5 for the number $`h`$. The Lean name keeps the earlier name "Assumption 1".
- `pa_le_prss` is the argument of chapters 3 to 5: Proposition 1 for every presentation gives the main theorem.
- `assumption1` is Theorem 3 of chapter 6. Its proof takes $`h = V + 3`$, where $`V`$ is `p.cap`.

The theorems depend only on the standard axioms.

```
'PaLeqPrss.OneSorted.pa_le_prss_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaLeqPrss.OneSorted.assumption1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Files

| File | Contents | Statements of the guide |
|---|---|---|
| `PaLeqPrss/PrSS.lean` | sequences, expansion, seeds, generated sequences, the PrSS relation, the map ι into BM4 | chapter 1: Definitions 1–7, Properties 1, 2 |
| `PaLeqPrss/PrSSOrdinal.lean` | the well-order of PrSS through BM4, ‖PrSS‖ | chapter 1: Theorem 1, Definition 8 |
| `PaLeqPrss/PA.lean` | PA₂ (PA over the two-sorted language of the upstream project), its soundness, its presentations | used for Property 2 of chapter 2 |
| `PaLeqPrss/OneSorted.lean` | the language of PA, the axioms, the derivations, Min(φ), presentations, ‖PA‖, comp(D), the challenger, $`c_D`$, the main theorem with Proposition 1 as a hypothesis | chapter 2: Definitions 1–3, 6–8, Property 2; chapter 4: Theorem 1, Definitions 8, 9; chapter 3: Theorems 1, 2 |
| `PaLeqPrss/Induction.lean` | the program for an induction axiom | chapter 4: Theorem 1 (induction) |
| `PaLeqPrss/Compile.lean` | the type of an induction instance and its producer; $`c_D`$ for PA₂ | chapter 4: Theorem 1 (induction) |
| `PaLeqPrss/Commands.lean` | `Plain`: the program uses only `call`, `alloc`, `allocBatch`, `first` and `next` | chapter 4: Definition 4 |
| `PaLeqPrss/Machine.lean` | values, configurations, steps, executions, Proposition 1, Lemma 1 | chapter 4: Definitions 5, 6; chapter 5: Definition 1, Lemma 1, Proposition 1 |
| `PaLeqPrss/Embed.lean` | the ranking $`f`$, Lemma 2, the embedding | chapter 5: Definition 2, Lemma 2, Theorem 1; chapter 3: Theorem 2 |
| `PaLeqPrss/Height.lean` | the restatement of Proposition 1 by the height of the tree of executions | chapter 5: Property 1 |
| `PaLeqPrss/Plain.lean` | $`c_D`$ is `Plain`; no execution from $`K_0`$ reaches `fresh`, `pack` or `unpack` | chapter 4: Definitions 4, 6 |
| `PaLeqPrss/Tower.lean` | $`\omega^\alpha`$ and the tower $`\tau`$ | chapter 6: Definition 1, Fact 1 |
| `PaLeqPrss/Cost.lean` | evaluation values, closures, the evaluation at level $`k`$, the descent of level 0 along every step | chapter 6: Definitions 2–4, Lemma 1, Corollary 1 |
| `PaLeqPrss/Levels.lean` | the shift relation, the lowering relation, the fundamental lemma, substitution, the lowering lemma, the bound at level $`V+1`$ | chapter 6: Definitions 5, 6, Lemmas 2–5, Corollary 2, Theorem 1 |
| `PaLeqPrss/PrSSLower.lean` | the shape of expansions, concatenation, the map sh, $`\tau(h) \le \mathrm{ord}(T_h)`$ | chapter 6: Definition 7, Lemmas 6–9, Corollary 3, Theorem 2 |
| `PaLeqPrss/Assumption1.lean` | Proposition 1 for every presentation, and the main theorem without hypothesis | chapter 6: Theorem 3, Corollary 4; chapter 3: Theorem 1 |

The main declarations:

| Declaration | Statement of the guide |
|---|---|
| `PaLeqPrss.PrSS.wellOrdered` | Theorem 1 of chapter 1 |
| `PaLeqPrss.OneSorted.Derivation` | derivations of PA (Section 2.2) |
| `PaLeqPrss.OneSorted.Min` | Definition 6 of chapter 2 |
| `PaLeqPrss.OneSorted.compile` | comp(D) (Theorem 1 of chapter 4) |
| `PaLeqPrss.OneSorted.link` | $`c_D`$ (Definition 9 of chapter 4) |
| `PaLeqPrss.Machine.Step` | Definition 6 of chapter 4 |
| `PaLeqPrss.Machine.Run.good` | Lemma 1 of chapter 5 |
| `PaLeqPrss.Machine.rank_lt` | Lemma 2 of chapter 5 |
| `PaLeqPrss.OneSorted.embed` | Theorem 2 of chapter 3 |
| `PaLeqPrss.Machine.property1` | Property 1 of chapter 5 |
| `PaLeqPrss.OneSorted.supported` | no step of `fresh`, `pack` or `unpack` occurs |
| `PaLeqPrss.Cost.step_lt` | Lemma 1 of chapter 6 |
| `PaLeqPrss.Cost.ext_wf`, `PaLeqPrss.Cost.ht_le` | Corollary 1 of chapter 6 |
| `PaLeqPrss.Cost.fundR` | Lemma 2 of chapter 6 |
| `PaLeqPrss.Cost.fundS` | Lemma 4 of chapter 6 |
| `PaLeqPrss.Cost.top_bound` | Lemma 5 of chapter 6 |
| `PaLeqPrss.Cost.sem_zero_lt_tower` | Theorem 1 of chapter 6 |
| `PaLeqPrss.PrSS.ordP_append` | Lemma 8 of chapter 6 |
| `PaLeqPrss.PrSS.phi_le_ordP_E` | Lemma 9 of chapter 6 |
| `PaLeqPrss.PrSS.tower_le_ordP_seed` | Theorem 2 of chapter 6 |
| `PaLeqPrss.OneSorted.assumption1` | Theorem 3 of chapter 6 |
| `PaLeqPrss.OneSorted.pa_le_prss` | Theorem 1 of chapter 3, with Proposition 1 as a hypothesis |
| `PaLeqPrss.OneSorted.pa_le_prss_unconditional` | Theorem 1 of chapter 3 |

## How the guide is encoded

1. **The language of PA.** A formula of PA with number variables $`\vec n`$ is a formula of the upstream language in the free context $`(\vec n, X)`$. $`X`$ is a set variable. The atomic formula $`t \in P`$ is $`t \in X`$. Every quantifier and every equality is about numbers (`PAFormula`). The upstream language has one relation symbol $`\in`$, and every function symbol has values in the numbers. So these formulas are exactly the formulas of PA.
2. **Derivations.** The rules are the upstream rules: logical axioms, modus ponens, generalization, strengthening and substitution. A logical axiom must be a formula of PA. Generalization and strengthening act on number variables. A substitution keeps $`X`$. So no rule binds or replaces $`P`$.
3. **Property 2 of chapter 2.** A derivation of PA becomes a derivation of PA₂ (`Derivation.toPA2`). The upstream soundness theorem then gives that $`\prec_\varphi`$ is a well-order. Models of PA other than the standard models $`\mathbb N_Y`$ are not defined.
4. **comp(D).** Modus ponens, generalization, substitution, strengthening, the logical axioms and axioms 1 to 7 use the upstream programs. The program for an induction axiom is `Induction.lean`. It passes values of $`[\![\theta(i)]\!]`$ of rank $`\mathrm{rk}(\theta)`$. In strengthening, the upstream program chooses the number with `Classical.choice`.
5. **The challenger.** The challenger is the upstream program for steps 1 to 3 of Definition 8 of chapter 4. There is no stage that specializes $`\mu`$ at $`X = P`$.
6. **Commands.** The upstream type of programs also has the commands `fresh`, `pack` and `unpack`. In `Machine.lean`, a configuration with one of them steps to itself. `Plain.lean` proves that $`c_D`$ has none of them and that no execution from $`K_0`$ reaches one. So the executions from $`K_0`$ are those of Definition 6 of chapter 4.
7. **Proposition 1.** `Machine.Ranking` is the data of Proposition 1 of chapter 5: the map $`\mathrm{arr}`$, the condition $`\mathrm{arr}(\rho_0) \lt T_h`$ and the descent along every step. `Machine.Assumption1` says that such data exist.
8. **Evaluations.** In `Cost.lean`, `Sem t` is the set $`\mathcal S(t)`$ of Definition 2 of chapter 6. `height` is the weight and `apply` is the action. `sem k`, `valSem k` and `semK k` are $`\mathrm{ev}_k`$ of programs, $`\mathrm{val}_k`$ and $`\mathrm{ev}_k`$ of configurations.
9. **Powers of ω.** `Tower.lean` defines $`\omega^\alpha`$ as `phi`, by the formula $`\max(1, \sup_{\beta \lt \alpha} \omega^\beta \cdot \omega)`$ of Fact 1 of chapter 6. It does not use the power of ordinals of Mathlib. `tower h` is $`\tau(h)`$. In `PrSSLower.lean`, the map sh of Definition 7 of chapter 6 is `E`.

## What is not formalized

- Section 5.4 of chapter 5 (why the method of the main guide does not give Proposition 1).
- $`\|\mathrm{PA}\| = \varepsilon_0`$. The guide does not use it either.

## Building

The toolchain is in `lean-toolchain` (Lean `v4.33.0-rc1`). The upstream project is pinned in `lakefile.toml`.

```
lake exe cache get
lake build
```
