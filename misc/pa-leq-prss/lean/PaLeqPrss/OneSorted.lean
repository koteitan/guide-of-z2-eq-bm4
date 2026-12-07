import PaLeqPrss.Embed

/-! # PA in its own language, and the PrSS lower bound (Chapters 2–4)

The language of PA has number variables and the predicate symbol `P`.
Here a formula of PA with number variables `F` is a formula of the
upstream language `sig` in the free context `ctx F`: the number variables,
and below them one set variable `X`. The atomic formula `t ∈ P` is
`t ∈ X`. Quantifiers and equalities are about numbers (`PAFormula`). The
rules of derivation are the upstream rules. Generalization and
strengthening act on number variables, and a substitution keeps `X`. So
no rule binds or replaces `X`, as no rule of the guide binds or replaces
`P`.

* `compile` is `comp(D)`. It uses the upstream programs for modus ponens,
  generalization, substitution, strengthening, the logical axioms and
  axioms 1–7, and the program of `PaLeqPrss.Induction` for induction.
* `link` is `c_D`. It runs `comp(D)` with `X` assigned `P` and with the
  challenger as the continuation. There is no stage that specializes `∀X`.
* `Derivation.toPA2` sends a derivation of PA to a derivation of PA₂. It is
  used only for soundness: every `≺_φ` of a presentation is a well-order. -/

namespace PaLeqPrss.OneSorted

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open PaLeqPrss.Peano (N S PAFormula PA Arith inductionOpen interprets)

open Item1IntrinsicSevenChallenger (FormulaR)

open Item1IntrinsicArithmeticLeaves (Arithmetic)

/-- The free context of the number variables `F` and the variable `X`. -/
@[reducible] def ctx : List Unit → SortContext sig
  | [] => [S]
  | _ :: F => N :: ctx F

/-- The variable `X`, which stands for `P`. -/
def xvar : (F : List Unit) → Variable (ctx F) S
  | [] => .here
  | _ :: F => .there (xvar F)

/-- Quantify the number variables and keep `X` free. -/
def closeNum : (F : List Unit) → OpenFormula sig (ctx F) → OpenFormula sig (ctx [])
  | [], a => a
  | _ :: F, a => closeNum F (a.forallFreeTop N)

theorem forall_close_ctx : (F : List Unit) → (a : OpenFormula sig (ctx F)) →
    Metatheory.Formula.forall_close a = (closeNum F a).forallFreeTop S
  | [], _ => rfl
  | _ :: F, a => forall_close_ctx F (a.forallFreeTop N)

/-- A sentence of PA used in the context `ctx G`. -/
def liftSub (G : List Unit) : VariableSubstitution sig (ctx []) [] (ctx G) :=
  fun v => match v with
    | .here => .fvar (xvar G)
    | .there v => nomatch v

def liftX (G : List Unit) (a : OpenFormula sig (ctx [])) : OpenFormula sig (ctx G) :=
  a.substituteFree (liftSub G)

/-- A formula used with one more number variable on top. -/
def weaken {F : List Unit} (a : OpenFormula sig (ctx F)) : OpenFormula sig (ctx (() :: F)) :=
  Formula.weakenFree (free := ctx F) N a

/-- The axioms of PA (Definition 3 of chapter 2), in the context `ctx F`. -/
inductive Axiom : (F : List Unit) → OpenFormula sig (ctx F) → Type
  | arith {F : List Unit} {s : Sentence sig} (ax : Z2 s) (h : Arith ax) :
      Axiom F (Formula.fromSentence s)
  | induction {F F₀ : List Unit} (θ : OpenFormula sig (N :: ctx F₀)) (h : PAFormula θ) :
      Axiom F (liftX F (closeNum F₀ (inductionOpen θ)))

/-- Derivations of PA (chapter 2). -/
inductive Derivation : (F : List Unit) → OpenFormula sig (ctx F) → Type
  | logical_axiom {F : List Unit} {a : OpenFormula sig (ctx F)}
      (ax : HilbertBaseAxiom sig a) (h : PAFormula a) : Derivation F a
  | theory_axiom {F : List Unit} {a : OpenFormula sig (ctx F)} (ax : Axiom F a) : Derivation F a
  | modus_ponens {F : List Unit} {a b : OpenFormula sig (ctx F)} :
      Derivation F a → Derivation F (.imp a b) → Derivation F b
  | forall_generalization {F : List Unit} {a : OpenFormula sig (ctx (() :: F))} :
      Derivation (() :: F) a → Derivation F (a.forallFreeTop N)
  | free_strengthening {F : List Unit} {a : OpenFormula sig (ctx F)} :
      Derivation (() :: F) (weaken a) → Derivation F a
  | free_substitution {F G : List Unit} (σ : VariableSubstitution sig (ctx F) [] (ctx G))
      (fixes : σ (xvar F) = .fvar (xvar G)) {a : OpenFormula sig (ctx F)} :
      Derivation F a → Derivation G (a.substituteFree σ)

/-! ## From PA to PA₂ -/

abbrev τ (G : List Unit) : Substitution sig [] [] [] (ctx G) :=
  .map VariableSubstitution.boundId (VariableSubstitution.of_renaming VariableRenaming.empty)

theorem fromSentence_eq (G : List Unit) (a : Sentence sig) :
    Formula.fromSentence (free := ctx G) a = a.substitute (τ G) := by
  cases G <;> exact (Formula.substituteMapped_of_renaming VariableRenaming.empty a).symm

theorem axiom_eq (G : List Unit) (A : OpenFormula sig (ctx [])) :
    Formula.fromSentence (free := ctx G) (A.forallFreeTop S) =
      .forallE S ((A.substitute Substitution.abstractFreeTop).substitute ((τ G).liftBound S)) := by
  rw [fromSentence_eq]
  rfl

theorem specialize_eq (G : List Unit) (A : OpenFormula sig (ctx [])) :
    ((A.substitute Substitution.abstractFreeTop).substitute ((τ G).liftBound S)).instantiateTop
      (.fvar (xvar G)) = liftX G A := by
  simp only [Formula.instantiateTop, liftX, Formula.substituteFree]
  rw [Formula.substitute_comp, Formula.substitute_comp]
  congr 1
  simp only [Substitution.comp, Substitution.liftBound, Substitution.abstractFreeTop,
    Substitution.instantiateTop, Substitution.free_map]
  congr 1
  all_goals (funext s v; rcases v with _ | v <;> first | rfl | cases v)

/-- An axiom of PA as a derivation of PA₂. -/
noncomputable def Axiom.toPA2 : {F : List Unit} → {a : OpenFormula sig (ctx F)} → Axiom F a →
    HilbertDerivation PA (ctx F) a
  | _, _, .arith ax h => .theory_axiom (PA.arith ax h)
  | G, _, .induction (F₀ := F₀) θ h =>
    let A := closeNum F₀ (inductionOpen θ)
    let ax : HilbertDerivation PA (ctx G)
        (.forallE S ((A.substitute Substitution.abstractFreeTop).substitute ((τ G).liftBound S))) :=
      HilbertDerivation.castFormula (by rw [forall_close_ctx, axiom_eq])
        (.theory_axiom (PA.induction θ h))
    let body : Formula sig [S] (ctx G) :=
      (A.substitute Substitution.abstractFreeTop).substitute ((τ G).liftBound S)
    HilbertDerivation.castFormula (specialize_eq G A)
      (.modus_ponens ax (.logical_axiom
        (HilbertBaseAxiom.forall_specialization (σ := sig) (free := ctx G) S body (.fvar (xvar G)))))

/-- A derivation of PA as a derivation of PA₂. -/
noncomputable def Derivation.toPA2 : {F : List Unit} → {a : OpenFormula sig (ctx F)} →
    Derivation F a → HilbertDerivation PA (ctx F) a
  | _, _, .logical_axiom ax _ => .logical_axiom ax
  | _, _, .theory_axiom ax => ax.toPA2
  | _, _, .modus_ponens x f => .modus_ponens x.toPA2 f.toPA2
  | _, _, .forall_generalization p => .forall_generalization p.toPA2
  | _, _, .free_strengthening p => .free_strengthening (sort := N) p.toPA2
  | _, _, .free_substitution σ _ p => .free_substitution σ p.toPA2

/-! ## The minimum principle, presentations and ‖PA‖ -/

abbrev mem := language.toMembership

def under1 : Substitution sig [] [N,N] [N,N] (ctx []) :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => .bvar .here | .there .here => .bvar (.there .here))

/-- `Min(φ)` (Definition 6 of chapter 2), with `P` written as `X`. -/
def Min (φ : FormulaR) : OpenFormula sig (ctx []) :=
  let member : Formula sig [N] (ctx []) := mem.atom (.bvar .here) (.fvar .here)
  let earlier : Formula sig [N,N] (ctx []) := mem.atom (.bvar .here) (.fvar .here)
  .imp (.existsE N member) (.existsE N (.conj member
    (.forallE N (.imp (φ.substitute under1) (.neg earlier)))))

theorem cast_args {B F : SortContext sig} {d e : List sig.SortSymbol} (h : d = e)
    {B' F' : SortContext sig} (b : VariableSubstitution sig B B' F') (f : VariableSubstitution sig F B' F')
    (args : Arguments sig B F d) :
    Arguments.substituteMapped b f (h ▸ args) = h ▸ Arguments.substituteMapped b f args := by
  cases h; rfl

theorem min_eq (φ : FormulaR) :
    (Min φ).forallFreeTop S = Item1IntrinsicSevenChallenger.sentence φ := by
  simp only [Min, Formula.forallFreeTop, Formula.abstractFreeTop, Item1IntrinsicSevenChallenger.sentence,
    Item1CounterexampleSource.minimumSentence, Formula.substitute, Substitution.abstractFreeTop,
    Formula.substituteMapped, Item1Comprehension.Membership.atom, cast_args, under1,
    Item1ArithmeticRoot.Order.underQuantifiers, Arguments.substituteMapped, Term.substituteMapped,
    VariableSubstitution.liftBound, VariableSubstitution.weakenBound, VariableSubstitution.abstractBound,
    VariableSubstitution.abstractFreeTop]
  rw [Formula.substituteMapped_comp]
  congr
  all_goals (funext s v; rcases v with _ | v <;> first | rfl | (rcases v with _ | v <;> first | rfl | cases v))

/-- A presentation (Definition 7 of chapter 2). -/
structure Presentation where
  formula : FormulaR
  arithmetic : Arithmetic formula
  recursive : ComputablePred (fun p : Nat × Nat => interprets formula p.1 p.2)
  transitive : ∀ {x y z}, interprets formula x y → interprets formula y z → interprets formula x z
  comparable : ∀ x y, x = y ∨ interprets formula x y ∨ interprets formula y x
  derivation : Derivation [] (Min formula)

/-- The presentation of PA₂ with the same formula and the derivation `∀X D`. -/
noncomputable def Presentation.toPA2 (p : Presentation) : PaLeqPrss.Peano.Presentation where
  formula := p.formula
  arithmetic := p.arithmetic
  recursive := p.recursive
  transitive := p.transitive
  comparable := p.comparable
  derivation := HilbertDerivation.castFormula (min_eq p.formula)
    (.forall_generalization p.derivation.toPA2)

abbrev Presentation.lt (p : Presentation) : Nat → Nat → Prop := interprets p.formula

instance (p : Presentation) : IsWellOrder Nat p.lt :=
  (inferInstance : IsWellOrder Nat p.toPA2.lt)

/-- `‖PA‖` (Definition 8 of chapter 2). -/
noncomputable def ordinal : Ordinal.{0} := ⨆ p : Presentation, Ordinal.type p.lt

/-- Every presentation of PA gives a presentation of PA₂ with the same order. -/
theorem ordinal_le_pa2 : ordinal ≤ PaLeqPrss.Peano.ordinal :=
  Ordinal.iSup_le fun p => Ordinal.le_iSup (fun q : PaLeqPrss.Peano.Presentation => Ordinal.type q.lt) p.toPA2

/-! ## Compiling derivations of PA (Chapter 4) -/

open Item1IntrinsicSevenCompiler (Producer Open)

open Item1IntrinsicQuantified (univ proc neg pair exist kont rank arrowRow)

open Item1IntrinsicSevenChallenger (P Out B Comparison comparisonOfArithmetic implication inhabited witness
  minimal token edge)

open Item1IntrinsicCode (Var)

theorem arithmetic_of {s : Sentence sig} {ax : Z2 s} (h : Arith ax) : Arithmetic s := by
  cases h
  exacts [Item1IntrinsicArithmeticLeaves.peano.1, Item1IntrinsicArithmeticLeaves.peano.2.1,
    Item1IntrinsicArithmeticLeaves.peano.2.2.1, Item1IntrinsicArithmeticLeaves.peano.2.2.2.1,
    Item1IntrinsicArithmeticLeaves.peano.2.2.2.2.1, Item1IntrinsicArithmeticLeaves.peano.2.2.2.2.2.1,
    Item1IntrinsicArithmeticLeaves.peano.2.2.2.2.2.2]

/-- Generalize the number variables (the universal closure over numbers). -/
def closeLeaf : (F : List Unit) → {a : OpenFormula sig (ctx F)} → Producer fullModel a →
    Producer fullModel (closeNum F a)
  | [], _, p => p
  | _ :: F, _, p =>
    closeLeaf F (Item1IntrinsicSevenCompiler.generalize (H := fun _ => []) (p.openIn (fun _ => []))
      (fun _ _ => rfl)).closed

/-- The producers of the axioms of PA. -/
noncomputable def Axiom.leaf : {F : List Unit} → {a : OpenFormula sig (ctx F)} → Axiom F a →
    Producer fullModel a
  | _, _, .arith ax h => Item1IntrinsicSevenLeaves.arithmetic ax (arithmetic_of h)
  | G, _, .induction (F₀ := F₀) θ _ =>
    (Item1IntrinsicSevenCompiler.substitute (liftSub G)
      ((closeLeaf F₀ (PaLeqPrss.Compile.openLeaf θ)).openIn (fun _ => []))).closed

/-- `comp(D)` (Theorem 1 of chapter 4). -/
noncomputable def compile : {F : List Unit} → {a : OpenFormula sig (ctx F)} → Derivation F a →
    Open fullModel (fun _ => []) a
  | _, _, .logical_axiom ax _ => (Item1IntrinsicSevenLeaves.logical ax).openIn _
  | _, _, .theory_axiom ax => ax.leaf.openIn _
  | _, _, .modus_ponens x f => Item1IntrinsicSevenCompiler.mp (compile x) (compile f)
  | _, _, .forall_generalization p => Item1IntrinsicSevenCompiler.generalize (compile p) (fun _ _ => rfl)
  | _, _, .free_strengthening p =>
    Item1IntrinsicSevenCompiler.strengthen (s := N) (compile p) (fun _ _ => rfl)
  | _, _, .free_substitution σ _ p => Item1IntrinsicSevenCompiler.substitute σ (compile p)

/-! ## The challenger and `c_D` (Definitions 8 and 9 of chapter 4) -/

theorem endpoints_under1 (Y : fullModel.Carrier S) (x y : Nat) :
    ((((Env.empty (M := fullModel)).pushFree (sort := S) Y).pushBound (sort := N) x).pushBound
      (sort := N) y).pullback under1 = Item1ArithmeticRoot.Order.endpoints fullModel y x := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v
    cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v

/-- The type `⟦Min(φ)⟧` when `X` is `P`. -/
theorem minType (φ : FormulaR) :
    Item1IntrinsicQuantified.read (Min φ) ((Env.empty (M := fullModel)).pushFree (sort := S) P) =
      implication φ P := by
  let relationBody := φ.substitute under1
  let scope (x y : Nat) :=
    (((Env.empty (M := fullModel)).pushFree (sort := S) P).pushBound (sort := N) x).pushBound (sort := N) y
  have interpreted (x y : Nat) :
      Item1IntrinsicQuantified.read relationBody (scope x y) = edge φ y x :=
    (Item1IntrinsicQuantified.read_substitute φ _ _).trans (by rw [endpoints_under1])
  let prior (x : Nat) := univ N (arrowRow (rank relationBody) (arrowRow 0 0))
    (fun y => (proc (Item1IntrinsicQuantified.read relationBody (scope x y)) (neg (token P y))).2)
  have atCandidate (x : Nat) : prior x = minimal φ P x :=
    Item1IntrinsicQuantified.univ_congr
      (fun y => congrArg (fun a => proc a (neg (token P y))) (interpreted x y))
  let priorPayload (x : Nat) := pair (token P x) (prior x)
  have atSet : exist N ((priorPayload 0).1) (fun x => (priorPayload x).2) = witness φ P :=
    Item1IntrinsicQuantified.exist_congr (fun x => congrArg (pair (token P x)) (atCandidate x))
  exact congrArg (proc (inhabited P)) atSet

open private save provideWitness from Z2BM4.Source.IntrinsicSevenChallenger

local macro "rows" : tactic =>
  `(tactic| (simp only [Item1IntrinsicSevenChallenger.implication, Item1IntrinsicSevenChallenger.inhabited,
    Item1IntrinsicSevenChallenger.witness, Item1IntrinsicSevenChallenger.payload,
    Item1IntrinsicSevenChallenger.payloadRank, Item1IntrinsicSevenChallenger.minimal,
    Item1IntrinsicSevenChallenger.minRank, Item1IntrinsicSevenChallenger.edgeFn,
    Item1IntrinsicSevenChallenger.edge, Item1IntrinsicSevenChallenger.token, Item1IntrinsicQuantified.exist,
    Item1IntrinsicQuantified.neg, Item1IntrinsicQuantified.pair, Item1IntrinsicQuantified.proc,
    Item1IntrinsicQuantified.univ, Item1IntrinsicQuantified.mem, Item1IntrinsicQuantified.kont,
    Item1IntrinsicQuantified.bot, Item1IntrinsicQuantified.read, Item1IntrinsicQuantified.arrowRow] at * <;>
    omega))

/-- The rank bound `V` (Definition 9 of chapter 4). -/
def cap {R : Nat → Nat → Prop} {φ : FormulaR} (comp : Comparison φ R) (proof : Producer fullModel (Min φ)) :
    Nat :=
  proof.bound + comp.bound + rank φ + 64

/-- `c_D` (Definition 9 of chapter 4): the program of the producer of
`Min(φ)`, with `X` assigned `P`, depth `V`, and the challenger
(Definition 8 of chapter 4) as the continuation. -/
noncomputable def link {R : Nat → Nat → Prop} {φ : FormulaR} (comp : Comparison φ R)
    (proof : Producer fullModel (Min φ)) : Out R (cap comp proof) [] (cap comp proof + 1) := by
  let V := cap comp proof
  have wide : comp.bound + rank φ + 64 ≤ V := by dsimp [V, cap]; omega
  apply save (t := kont (implication φ P)) (e := comp.bound + 12) (by omega) (by rows) trivial .nil
  · intro _; exact provideWitness comp wide
  · let producer := proof.emit ((Env.empty (M := fullModel)).pushFree (sort := S) P) V V
        (by dsimp [V, cap]; omega) (by dsimp [V, cap]; omega)
        (Γ := [B (kont (implication φ P))]) (by rw [minType]; exact Var.newest)
    exact ⟨producer.1, producer.2.inAny _⟩

/-- The comparison of `≺_φ` by the method for axioms 1 to 7. -/
noncomputable def Presentation.comparison (p : Presentation) : Comparison p.formula p.lt :=
  comparisonOfArithmetic p.arithmetic (fun _ _ h => h)

/-- The rank bound `V` of a presentation. -/
noncomputable def Presentation.cap (p : Presentation) : Nat :=
  OneSorted.cap p.comparison (compile p.derivation).closed

/-- The program `c_D` with `[] ⊢_V c_D : V + 1`. Every `first` and `next`
of it asks about `P`, and every `next` uses the relation `≺_φ`. -/
noncomputable def Presentation.program (p : Presentation) : Out p.lt p.cap [] (p.cap + 1) :=
  link p.comparison (compile p.derivation).closed

/-! ## The PrSS lower bound -/

/-- Theorem 2 of chapter 3. -/
theorem embed (p : Presentation) (h : Nat) (A : Machine.Assumption1 (Machine.initial p.program) h) :
    ∃ f : Nat → PaLeqPrss.PrSS.GenSeq, (∀ x, PaLeqPrss.PrSS.Lt (f x) (PaLeqPrss.PrSS.seed h)) ∧
      Function.Injective f ∧ ∀ x y, p.lt x y ↔ PaLeqPrss.PrSS.Lt (f x) (f y) :=
  Machine.embed_of p.program p.comparable h A

/-- Theorem 1 of chapter 3 (the PrSS lower bound), under Proposition 1 of chapter 5 for
the program `c_D` of every presentation `(φ, D)` of PA. -/
theorem pa_le_prss
    (assumption : ∀ p : Presentation, ∃ h, Machine.Assumption1 (Machine.initial p.program) h) :
    ordinal ≤ PaLeqPrss.PrSS.ordinal := by
  apply Ordinal.iSup_le
  intro p
  obtain ⟨h, A⟩ := assumption p
  exact Machine.type_le_of p.program p.comparable h A

end PaLeqPrss.OneSorted
