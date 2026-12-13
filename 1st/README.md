[English](README.md) | [Japanese](README-ja.md)

# A guide to the equality of the proof-theoretic ordinal of Z₂ and the order type of BM4

This repository explains the mathematics of the proof in [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4). The upstream proof is formal. This guide does not discuss the formalization. It states the definitions, theorems and proofs (or proof sketches) in mathematical notation. The guide follows the upstream commit [fd800ec](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0).

Each chapter is available in English ([en/](en/)) and in Japanese ([ja/](ja/)).

## Chapters

| Chapter | Contents |
|---|---|
| [1. BM4](en/01-bm4.md) | arrays, parents and ancestors, expansion, seeds, the BM4 relation |
| [2. Z₂](en/02-z2.md) | language, axioms, derivations, models, the minimum principle, presentations, $`\Vert \mathrm{Z}_2\Vert`$ |
| [3. Well-ordering of BM4](en/03-bm4-wo.md) | ancestry between copies, label frames, the finite reflection principle, the expansion theorem, ordinal labels, the ordinal of BM4 |
| [4. The main theorem and the shape of the proof](en/04-main.md) | main theorem, the two inequalities, every array lies below a taller seed |
| [5. BM4 lower bound 1: turning derivations into programs](en/05-bm4-lower-calculus.md) | types and rows, programs and values, compilation, the challenger |
| [6. BM4 lower bound 2: the machine and BM4 descent](en/06-bm4-lower-machine.md) | worlds and the heap, the geometry of calls, one-step descent, ranking and embedding |
| [7. BM4 upper bound 1: codes of arrays and the padded order](en/07-bm4-upper-order.md) | codes of arrays, active codes, the order $`\sqsubset_h`$ |
| [8. BM4 upper bound 2: reflection inside models of Z₂](en/08-bm4-upper-models.md) | charts, row relations, closed cuts, names and the hull, the first gap, the seed and initial representations |
| [9. BM4 upper bound 3: certificates and the checker](en/09-bm4-upper-certificate.md) | labels, requests, rules, acceptance, existence in ℕ |
| [10. BM4 upper bound 4: soundness inside models and the minimum principle](en/10-bm4-upper-soundness.md) | values of labels, transfer of bounds, the presentation $`\varphi_h`$, the minimum principle |
| [11. BM4 upper bound 5: completeness and assembly](en/11-bm4-upper-assembly.md) | Henkin's completeness theorem, assembly of the BM4 upper bound, summary |

## Related document

- [Proof of ‖PA‖ ≤ ‖PrSS‖](../misc/pa-leq-prss/README.md): the method of the proof of the BM4 lower bound (chapters 5 and 6) on a smaller pair. It uses Peano arithmetic PA instead of Z₂, and the primitive sequence system PrSS instead of BM4. It shows the one-step descent by ordinal evaluations instead of arrays of BM4.

## Main theorem

```math
\|\mathrm{Z}_2\| = \|\mathrm{BM4}\|
```

- The left side is the proof-theoretic ordinal of second-order arithmetic Z₂. It is the supremum of the order types of computable linear orders on $`\mathbb N`$ that are given by arithmetic formulas and whose minimum principle Z₂ proves (chapter 2).
- The right side is the order type of the relation that expansion defines on the generated arrays of the Bashicu matrix system, version 4 (BM4). The arrays and the relation are defined in chapter 1. Chapter 3 shows that the relation is a well-order and defines its order type.

## Shape of the proof

The proof consists of two inequalities (chapter 4). "BM4 lower bound" means the inequality $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$. This inequality bounds $`\|\mathrm{BM4}\|`$ from below. "BM4 upper bound" means the inequality $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$. This inequality bounds $`\|\mathrm{BM4}\|`$ from above.

- **BM4 lower bound** $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$ (chapters 5 and 6). A derivation of the minimum principle is compiled into a program in continuation-passing style. The program is linked with a challenger that claims a descending sequence, and it runs on a machine. A machine state carries a BM4 array, and every step strictly decreases the array. The initial array lies below the seed $`E_{V+3}`$, where $`V`$ depends only on the derivation and the formula.
- **BM4 upper bound** $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$ (chapters 7 to 11). For each externally fixed height $`h`$, a presentation $`\varphi_h`$ is built that contains the part of BM4 below the seed $`E_h`$. The sentence $`\mathrm{Min}(\varphi_h)`$ is shown to be true in every model of Z₂. The completeness theorem then gives a derivation. Three facts are proved for this.
  1. Every model of Z₂ contains a representation of the seed (chapter 8).
  2. Every expansion step has a finite certificate (chapter 9).
  3. The certificate checker is sound inside every model (chapter 10).

Both directions use the well-ordering of BM4 (chapter 3). It is proved by Hunter's method with ordinals of the metatheory.

## How to read

- Chapters 1 to 4 are prerequisites for all other chapters.
- For the BM4 lower bound only, read chapters 1 to 6.
- For the BM4 upper bound only, read chapters 1 to 4 and 7 to 11.
- The table at the top of each chapter lists the words it uses from earlier chapters. The table at the end lists the chapters that use its results.

The formulas are written in the forms that GitHub renders (`` $`…`$ `` and ```` ```math ````).

## References

- apgoucher, *The proof-theoretic ordinal of Z₂ and the Bashicu matrix system*, https://github.com/apgoucher/z2_eq_bm4 (the subject of this guide)
- Rachel Hunter, *Well-Orderedness of the Bashicu Matrix System*, arXiv:2307.04606, https://arxiv.org/abs/2307.04606 (the method of chapter 3)
- EgoFakeFantasy et al., *BMS-Well-Ordering-Lean*, https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean (definitions and expansion combinatorics of BM4; the upstream adapts parts of it)
- Googology Wiki, *Bashicu matrix system*, https://googology.fandom.com/wiki/Bashicu_matrix_system (BMS and its versions; BMS was devised by Bashicu)
- Stephen G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press, 2009 (second-order arithmetic)

## License

[Apache License 2.0](../LICENSE). It is the license that the upstream [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4) contains.
