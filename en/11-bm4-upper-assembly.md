[←← Root](../README.md) | [← Previous](10-bm4-upper-soundness.md) | [English](11-bm4-upper-assembly.md) | [Japanese](../ja/11-bm4-upper-assembly.md)

# 11. BM4 upper bound 5: completeness and assembly

Prerequisites

| Chapter | Terms used here |
|---|---|
| [2 Z₂](02-z2.md) | logical axioms, derivations, structures, models, soundness (Theorem 1), completeness (Theorem 2), presentations, $`\Vert \mathrm{Z}_2\Vert`$ |
| [3 Well-ordering of BM4](03-bm4-wo.md) | Theorem 2 |
| [4 Main theorem and the shape of the proof](04-main.md) | Theorem 3, Corollary 1, Corollary 3 |
| [7 BM4 upper bound 1](07-bm4-upper-order.md) | $`\sqsubset_h`$, Property 3, Property 4, Lemma 1 |
| [10 BM4 upper bound 4](10-bm4-upper-soundness.md) | $`\varphi_h`$, Property 2, Property 3, Theorem 2 |

This chapter describes the method of proof of [the completeness theorem of chapter 2](02-z2.md#24-models). After that, it assembles the results of [chapter 7](07-bm4-upper-order.md) through [chapter 10](10-bm4-upper-soundness.md) and proves [Theorem 3 of chapter 4](04-main.md#44-shape-of-the-bm4-upper-bound) (the BM4 upper bound).

## 11.1 The completeness theorem

[Theorem 2 of chapter 2](02-z2.md#24-models) is Gödel's completeness theorem for a first-order language with two sorts of variables. The proof uses Henkin's method. Here we state it for a general set $`T`$ of sentences.

**Theorem 1 (completeness).** Let $`T`$ be a set of sentences, and let $`\sigma`$ be a sentence. If $`\sigma`$ is true in every [model](02-z2.md#24-models) of $`T`$, then $`T \vdash \sigma`$.

**Proof sketch.** We assume $`T \nvdash \sigma`$ and construct a model of $`T`$ in which $`\sigma`$ is false.

1. **Add witness constants.** For each sort $`s`$ and each $`i \in \mathbb N`$, we add a new constant $`c_{s,i}`$ to the language. The sentences of $`T`$ do not contain these constants.
2. **Enumerate the sentences.** We list the sentences of the new language so that every sentence appears infinitely often.
3. **Extend in stages.** We start from $`\{\lnot\sigma\}`$. We extend, one sentence at a time as follows, a finite sequence of sentences that is consistent together with $`T`$.
   - If the sequence stays consistent when the next sentence $`\psi`$ of the list is added, we add $`\psi`$. If $`\psi`$ has the form $`\exists x \, \theta`$, we also add $`\theta[c_{s,j}/x]`$ with a constant $`c_{s,j}`$ that has not been used yet.
   - If it becomes inconsistent, we add $`\lnot\psi`$.

   Adding an instance with a new constant keeps the sequence consistent. The reason is that, if it became inconsistent, we could replace that constant by a new free variable and derive a contradiction from $`\exists x \, \theta`$ by [generalization](02-z2.md#23-proof-system) and Q5.
4. **The term model.** The union $`C`$ is consistent, decides the truth of every sentence, and has a witness for each existential sentence. We take as the domain of each sort the quotient of its closed terms by $`t = u \in C`$. Functions and relations are computed on representatives. By induction on the complexity of formulas, we show "a sentence is true in this model $`\iff`$ the sentence is in $`C`$". This is a model of $`T`$ in which $`\lnot\sigma`$ is true.
5. **Eliminate the constants.** What steps 1 to 4 give is a [derivation](02-z2.md#23-proof-system) in the language with the added constants. We replace the finitely many witness constants that occur in the derivation tree, one at a time, by new free variables placed at the end of the context. Since the conclusion sentence does not contain the variable, we remove the variable by the [strengthening](02-z2.md#23-proof-system) rule. In this way we obtain a derivation $`T \vdash \sigma`$ in the original language.

Step 3 uses the fact that each sentence appears infinitely often in the list so that every existential sentence in the union comes up in the list again after it appears and receives a witness. $`\square`$

This proof only shows that a derivation exists, and it does not construct the derivation explicitly.

## 11.2 Assembling the BM4 upper bound

**Theorem 2 (the presentation of height h).** For each $`h \in \mathbb N`$, $`\varphi_h`$ is a presentation, and $`\prec_{\varphi_h} = \sqsubset_h`$.

**Proof.** We check the conditions of [Definition 9 of chapter 2](02-z2.md#25-the-minimum-principle-and-presentations).

- $`\varphi_h`$ is arithmetical ([Property 2 of chapter 10](10-bm4-upper-soundness.md#104-the-presentation-φ_h)).
- In $`\mathbb N_2`$, $`\varphi_h(y, x) \iff y \sqsubset_h x`$ ([Property 3 of chapter 10](10-bm4-upper-soundness.md#104-the-presentation-φ_h)). Hence $`\prec_{\varphi_h} = \sqsubset_h`$.
- Conditions 1 to 3: $`\sqsubset_h`$ is a computable strict total order ([Property 3 of chapter 7](07-bm4-upper-order.md#72-the-padded-order), Property 4).
- Condition 4: $`\mathrm{Min}(\varphi_h)`$ is true in every model of Z₂ ([Theorem 2 of chapter 10](10-bm4-upper-soundness.md#105-the-minimum-principle-in-every-model)). By Theorem 1, $`\mathrm{Z}_2 \vdash \mathrm{Min}(\varphi_h)`$. $`\square`$

**Corollary 1 ([Theorem 3 of chapter 4](04-main.md#44-shape-of-the-bm4-upper-bound)).** For each $`h`$, the map $`\mathrm{code} : \{A \in \mathcal G \mid A \lt E_h\} \to \mathbb N`$ satisfies $`A \lt B \implies \mathrm{code}(A) \prec_{\varphi_h} \mathrm{code}(B)`$.

**Proof.** By [Lemma 1 of chapter 7](07-bm4-upper-order.md#72-the-padded-order) and Theorem 2. $`\square`$

By [Corollary 3 of chapter 4](04-main.md#44-shape-of-the-bm4-upper-bound), $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$.

## 11.3 Remarks

- The derivation $`\mathrm{Z}_2 \vdash \mathrm{Min}(\varphi_h)`$ is obtained separately for each $`h`$ of the metatheory. We do not construct one derivation that is uniform in all $`h`$. [The construction of the seed in chapter 8](08-bm4-upper-models.md#88-the-seed-and-initial-representations) ([the formal endpoint of section 8.6](08-bm4-upper-models.md#86-the-formal-endpoint)) works only for an externally fixed height.
- The proof of the BM4 upper bound uses the well-ordering of BM4 ([Theorem 2 of chapter 3](03-bm4-wo.md#36-ordinal-labels)) in [Property 3 of chapter 7](07-bm4-upper-order.md#72-the-padded-order) and Property 4 (trichotomy and computability).
- [Theorem 2 of chapter 10](10-bm4-upper-soundness.md#105-the-minimum-principle-in-every-model) holds in every model of Z₂. Even if we show that it holds in the [standard model](02-z2.md#24-models) $`\mathbb N_2`$ alone, we do not obtain $`\mathrm{Z}_2 \vdash \mathrm{Min}(\varphi_h)`$. For this reason, the arguments of [chapter 8](08-bm4-upper-models.md) through [chapter 10](10-bm4-upper-soundness.md) were carried out in models with nonstandard numbers and with a set domain that need not contain all subsets.

## 11.4 Summary of the proof of the main theorem

| Step | Content | Chapter |
|---|---|---|
| 1 | $`(\mathcal G, \lt)`$ is a well-order | 4 |
| 2 | Build an embedding from derivations of Z₂ into BM4. $`\Vert \mathrm{Z}_2\Vert  \le \Vert \mathrm{BM4}\Vert`$ | 5, 6, 3 |
| 3 | Codes of arrays and the padded order $`\sqsubset_h`$ | 7 |
| 4 | In each model of Z₂, build the representation of the seed | 8 |
| 5 | Build certificates for one step of expansion, and show their existence in $`\mathbb N`$ | 9 |
| 6 | Certificates are sound inside models, and $`\mathrm{Min}(\varphi_h)`$ is true in each model | 10 |
| 7 | Obtain the derivation by completeness. $`\Vert \mathrm{BM4}\Vert  \le \Vert \mathrm{Z}_2\Vert`$ | 11, 3 |

By steps 2 and 7, $`\|\mathrm{Z}_2\| = \|\mathrm{BM4}\|`$.

## Use in this repository

| Used in | Terms used |
|---|---|
| [2 Z₂](02-z2.md) | Theorem 1 (the proof of [Theorem 2 of chapter 2](02-z2.md#24-models)) |
| [4 Main theorem and the shape of the proof](04-main.md) | Corollary 1 ([Theorem 3 of chapter 4](04-main.md#44-shape-of-the-bm4-upper-bound)) |
| README "Shape of the proof" | Theorem 1, Theorem 2, section 11.4 |
