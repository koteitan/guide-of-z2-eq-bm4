import Z2BM4.Source.IntrinsicSevenChallenger
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Soundness
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Computability.RE

/-! # PA₂: PA over the two-sorted language of the upstream project

PA₂ is stated in the two-sorted language `sig` of the upstream project. The
predicate symbol `P` of the guide is a set variable. PA₂ has the arithmetic
axioms 1–7 of Z₂ and the induction schema for formulas whose quantifiers and
equalities are about numbers. It has no extensionality and no comprehension.
The minimum principle is the upstream sentence `∀X Min_X(φ)`.

PA in its own language (Chapter 2) is in `PaLeqPrss.OneSorted`. A derivation
of PA becomes a derivation of PA₂, and PA₂ is sound for the standard model.
This gives Property 2 of chapter 2 for PA. -/

namespace PaLeqPrss.Peano

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

abbrev N := Item1StructuralExample.SortName.num
abbrev S := Item1StructuralExample.SortName.set

/-- Formulas of PA: every quantifier and every equality is about numbers.
Set variables occur only as the right argument of membership. -/
def PAFormula : {B F : SortContext sig} → Formula sig B F → Prop
  | _, _, .falsum => True
  | _, _, .truth => True
  | _, _, .rel _ _ => True
  | _, _, @Formula.equal _ _ _ s _ _ => s = N
  | _, _, .neg a => PAFormula a
  | _, _, .conj a b => PAFormula a ∧ PAFormula b
  | _, _, .disj a b => PAFormula a ∧ PAFormula b
  | _, _, .imp a b => PAFormula a ∧ PAFormula b
  | _, _, .iff a b => PAFormula a ∧ PAFormula b
  | _, _, .forallE s a => s = N ∧ PAFormula a
  | _, _, .existsE s a => s = N ∧ PAFormula a

/-- The numeral `0`. -/
def zeroT {B F : SortContext sig} : Term sig B F N := Term.app (σ := sig) Func.zero Arguments.nil

/-- The successor `S t`. -/
def succT {B F : SortContext sig} (t : Term sig B F N) : Term sig B F N :=
  Term.app (σ := sig) Func.succ (Arguments.cons t Arguments.nil)

/-- Replace the top free variable `n` by `S n`. -/
def succSub {F : SortContext sig} : VariableSubstitution sig (N :: F) [] (N :: F) :=
  VariableSubstitution.cons (succT (.fvar .here)) (fun v => .fvar (.there v))

/-- The open induction instance
`(θ(0) ∧ ∀n (θ(n) → θ(S n))) → ∀n θ(n)` with the parameters free. -/
def inductionOpen {F : SortContext sig} (θ : OpenFormula sig (N :: F)) : OpenFormula sig F :=
  .imp (.conj (θ.instantiateFreeTop zeroT) ((Formula.imp θ (θ.substituteFree succSub)).forallFreeTop N))
    (θ.forallFreeTop N)

/-- The arithmetic axioms 1–7 among the axioms of Z₂. -/
inductive Arith : {s : Sentence sig} → Z2 s → Prop
  | nonzero : Arith Z2.nonzero
  | injective : Arith Z2.injective
  | predecessor : Arith Z2.predecessor
  | addZero : Arith Z2.addZero
  | addSucc : Arith Z2.addSucc
  | mulZero : Arith Z2.mulZero
  | mulSucc : Arith Z2.mulSucc

/-- The theory PA (Definition 3). -/
inductive PA : Theory sig where
  | arith {s : Sentence sig} (ax : Z2 s) (h : Arith ax) : PA s
  | induction {F : SortContext sig} (θ : OpenFormula sig (N :: F)) (h : PAFormula θ) :
      PA (Metatheory.Formula.forall_close (inductionOpen θ))

/-! ## The standard model satisfies PA (Property 1) -/

theorem trueIn_forall_close {F : SortContext sig} (a : OpenFormula sig F)
    (h : ∀ η : Env fullModel [] F, Formula.satisfies η a) :
    (Metatheory.Formula.forall_close a).TrueIn fullModel := by
  induction F with
  | nil =>
      have := h Env.empty
      exact this
  | cons s F ih =>
      exact ih (a.forallFreeTop s) (fun η => (Formula.satisfies_forallFreeTop η a).mpr (fun v => h _))

theorem pullback_succSub {F : SortContext sig} (η : Env fullModel [] F) (i : Nat) :
    (η.pushFree (sort := N) i).pullback (Substitution.free_map succSub)
      = η.pushFree (sort := N) (i + 1) := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v
    cases v <;> rfl

theorem satisfies_inductionOpen {F : SortContext sig} (θ : OpenFormula sig (N :: F))
    (η : Env fullModel [] F) : Formula.satisfies η (inductionOpen θ) := by
  let P : Nat → Prop := fun n => Formula.satisfies (η.pushFree (sort := N) n) θ
  have h0 : Formula.satisfies η (θ.instantiateFreeTop zeroT) ↔ P 0 := by
    rw [Formula.instantiateFreeTop, Formula.satisfies_substitute, Env.pullback_instantiateFreeTop]
    rfl
  have hs : ∀ i, Formula.satisfies (η.pushFree (sort := N) i) (θ.substituteFree succSub) ↔ P (i + 1) := by
    intro i
    rw [Formula.satisfies_substituteFree, pullback_succSub]
  show Formula.satisfies η (θ.instantiateFreeTop zeroT) ∧
      Formula.satisfies η ((Formula.imp θ (θ.substituteFree succSub)).forallFreeTop N) →
      Formula.satisfies η (θ.forallFreeTop N)
  rw [h0, Formula.satisfies_forallFreeTop, Formula.satisfies_forallFreeTop]
  rintro ⟨base, step⟩ n
  induction n with
  | zero => exact base
  | succ n ih => exact (hs n).mp (step n ih)

/-- Property 1: the standard model with the full set domain satisfies PA. -/
theorem fullModel_models_PA : Theory.Models fullModel PA := by
  intro s h
  cases h with
  | arith ax _ => exact fullModel_models s ax
  | induction θ _ => exact trueIn_forall_close _ (satisfies_inductionOpen θ)

/-! ## Presentations and ‖PA‖ (Definitions 6–8) -/

open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

/-- `y ≺_φ x` in the standard model. -/
def interprets (φ : FormulaR) (y x : Nat) : Prop :=
  Formula.satisfies (Item1ArithmeticRoot.Order.endpoints fullModel y x) φ

/-- A presentation (Definition 7): an arithmetic formula defining a computable
transitive trichotomous relation, with a PA-derivation of its minimum principle. -/
structure Presentation where
  formula : FormulaR
  arithmetic : Arithmetic formula
  recursive : ComputablePred (fun p : Nat × Nat => interprets formula p.1 p.2)
  transitive : ∀ {x y z}, interprets formula x y → interprets formula y z → interprets formula x z
  comparable : ∀ x y, x = y ∨ interprets formula x y ∨ interprets formula y x
  derivation : HilbertDerivation PA [] (sentence formula)

abbrev Presentation.lt (p : Presentation) : Nat → Nat → Prop := interprets p.formula

/-- Property 2: a presented relation is well-founded. -/
theorem Presentation.wellFounded (p : Presentation) : WellFounded p.lt := by
  have valid := p.derivation.sound fullModel_models_PA Env.empty
  have minimal := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership
    p.formula fullModel).mp ((Item1CounterexampleSource.satisfies_iff_minimumSentence
    language.toMembership p.formula fullModel).mpr valid)
  refine ⟨fun n => Classical.byContradiction fun bad => ?_⟩
  obtain ⟨x, hx, least⟩ := minimal (fun i => ¬ Acc p.lt i) ⟨n, bad⟩
  exact hx ⟨x, fun y hy => Classical.byContradiction (least y hy)⟩

instance (p : Presentation) : IsWellOrder Nat p.lt where
  wf := p.wellFounded
  trichotomous x y noXY noYX :=
    (p.comparable x y).resolve_right (fun cases => cases.elim noXY noYX)

/-- Definition 8: `‖PA‖`, the supremum of the order types of presentations. -/
noncomputable def ordinal : Ordinal.{0} := ⨆ p : Presentation, Ordinal.type p.lt

end PaLeqPrss.Peano
