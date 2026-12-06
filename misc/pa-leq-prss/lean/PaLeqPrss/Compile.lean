import PaLeqPrss.Induction
import Z2BM4.Source.IntrinsicSevenChallenger

/-! # Compiling PA-derivations and the program `c_D` (Chapter 4)

The compiler is the upstream compiler for Hilbert derivations. Its leaves
for the logical axioms and for the arithmetic axioms 1–7 are the upstream
leaves. The leaf for an induction axiom is the program of
`PaLeqPrss.Induction`, closed over the parameters of the instance. -/

namespace PaLeqPrss.Compile

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified (N S Ty kont proc univ read readTy rank read_substitute read_all univ_congr)

open Item1IntrinsicSevenCompiler (Producer Leaves)

open Item1IntrinsicArithmeticLeaves (Arithmetic peano)

open PaLeqPrss.Peano (PA Arith inductionOpen zeroT succSub pullback_succSub Presentation)

open PaLeqPrss.Induction (Token Arrow Steps AllTokens Result schema)

variable {F : SortContext sig}

theorem read_zero (θ : OpenFormula sig (N :: F)) (η : Env fullModel [] F) :
    read (θ.instantiateFreeTop zeroT) η = read θ (η.pushFree (sort := N) 0) := by
  rw [Formula.instantiateFreeTop, read_substitute, Env.pullback_instantiateFreeTop]
  rfl

theorem read_succ (θ : OpenFormula sig (N :: F)) (η : Env fullModel [] F) (i : Nat) :
    read (θ.substituteFree succSub) (η.pushFree (sort := N) i)
      = read θ (η.pushFree (sort := N) (i + 1)) := by
  rw [Formula.substituteFree, read_substitute, pullback_succSub]

/-- The type of an induction instance is `Result D` for `D n = ⟦θ(n)⟧`. -/
theorem sourceType (θ : OpenFormula sig (N :: F)) (η : Env fullModel [] F) :
    read (inductionOpen θ) η = Result (fun n => readTy θ (η.pushFree (sort := N) n)) := by
  have steps : read ((Formula.imp θ (θ.substituteFree succSub)).forallFreeTop N) η
      = Steps (fun n => readTy θ (η.pushFree (sort := N) n)) := by
    rw [read_all]
    apply univ_congr
    intro x
    show proc (read θ (η.pushFree x)) (read (θ.substituteFree succSub) (η.pushFree x)) = _
    rw [read_succ]
  change proc (Item1IntrinsicQuantified.pair (read (θ.instantiateFreeTop zeroT) η)
      (read ((Formula.imp θ (θ.substituteFree succSub)).forallFreeTop N) η))
      (read (θ.forallFreeTop N) η) = _
  rw [read_zero, steps, read_all]

/-- The program of an open induction instance under the assignment `η`. -/
def openCode (θ : OpenFormula sig (N :: F)) (η : Env fullModel [] F) {V d : Nat}
    (cap : rank θ + 20 ≤ V) (fuel : rank θ + 20 ≤ d) {Γ}
    (k : Var Γ (Item1IntrinsicDescriptor.Tag.base (kont (read (inductionOpen θ) η)))) :
    PaLeqPrss.Induction.Out V Γ d :=
  schema (fun n => readTy θ (η.pushFree (sort := N) n)) cap (by omega) ((sourceType θ η) ▸ k)

/-- The program for an open induction instance. -/
def openLeaf (θ : OpenFormula sig (N :: F)) : Producer fullModel (inductionOpen θ) where
  bound := rank θ + 20
  emit η _ _ cap fuel _ k := ⟨(openCode θ η cap fuel k).1, (openCode θ η cap fuel k).2.1⟩

theorem openLeaf_plain (θ : OpenFormula sig (N :: F)) (η : Env fullModel [] F) (V d : Nat)
    (cap : (openLeaf θ).bound ≤ V) (fuel : (openLeaf θ).bound ≤ d) {Γ}
    (k : Var Γ (Item1IntrinsicDescriptor.Tag.base (kont (read (inductionOpen θ) η)))) :
    PaLeqPrss.Plain ((openLeaf θ).emit η V d cap fuel k).1 :=
  (openCode θ η cap fuel k).2.2

/-- Universally close every free variable. -/
def close : {F : SortContext sig} → (a : OpenFormula sig F) → Producer fullModel a →
    Producer fullModel (Metatheory.Formula.forall_close a)
  | [], _, p => p
  | s :: _, a, p =>
    close (a.forallFreeTop s)
      (Item1IntrinsicSevenCompiler.generalize (H := fun _ => []) (p.openIn (fun _ => [])) (fun _ _ => rfl)).closed

theorem readSentence (a : Sentence sig) (η : Env fullModel [] F) :
    read (Formula.fromSentence a) η = read a (Env.empty (M := fullModel)) := by
  cases F with
  | nil => rw [Env.empty_unique η]; rfl
  | cons s F =>
    let τ : Substitution sig [] [] [] (s::F) :=
      .map VariableSubstitution.boundId (VariableSubstitution.of_renaming VariableRenaming.empty)
    have same : Formula.fromSentence (free := s::F) a = a.substitute τ :=
      (Formula.substituteMapped_of_renaming VariableRenaming.empty a).symm
    rw [same, read_substitute, Env.empty_unique (η.pullback τ)]

/-- A sentence used in a free context. -/
def fromSentence {a : Sentence sig} (p : Producer fullModel a) :
    Producer fullModel (Formula.fromSentence (free := F) a) where
  bound := p.bound
  emit η V d cap fuel _ k := p.emit Env.empty V d cap fuel ((readSentence a η) ▸ k)

/-- The leaf of a non-logical axiom of PA. -/
noncomputable def theory {s : Sentence sig} (ax : PA s) :
    Producer fullModel (Formula.fromSentence (free := F) s) := by
  apply Classical.choice
  cases ax with
  | arith ax h =>
    cases h with
    | nonzero => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .nonzero peano.1⟩
    | injective => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .injective peano.2.1⟩
    | predecessor => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .predecessor peano.2.2.1⟩
    | addZero => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .addZero peano.2.2.2.1⟩
    | addSucc => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .addSucc peano.2.2.2.2.1⟩
    | mulZero => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .mulZero peano.2.2.2.2.2.1⟩
    | mulSucc => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .mulSucc peano.2.2.2.2.2.2⟩
  | induction θ _ => exact ⟨fromSentence (close _ (openLeaf θ))⟩

noncomputable def leaves (locals : List (Item1IntrinsicDescriptor.Tag fullModel)) :
    {G : SortContext sig} → {a : OpenFormula sig G} → (D : HilbertDerivation PA G a) →
    Leaves fullModel locals D
  | _,_,.logical_axiom ax => (Item1IntrinsicSevenLeaves.logical ax).openIn _
  | _,_,.theory_axiom ax => (theory ax).openIn _
  | _,_,.modus_ponens x f => ⟨leaves locals x, leaves locals f⟩
  | _,_,.forall_generalization p | _,_,.free_strengthening p | _,_,.free_substitution _ p =>
    leaves locals p

/-- `comp(D)` (Definition 7 of chapter 4). -/
noncomputable def compile {A : OpenFormula sig F} (D : HilbertDerivation PA F A) : Producer fullModel A :=
  (Item1IntrinsicSevenCompiler.compile [] D (leaves [] D)).closed

open Item1IntrinsicSevenChallenger (link comparisonOfArithmetic)

/-- The rank bound `V` of a presentation (Definition 9 of chapter 4). -/
noncomputable def cap (p : Presentation) : Nat :=
  Item1IntrinsicSevenChallenger.cap (comparisonOfArithmetic p.arithmetic (fun _ _ h => h))
    (compile p.derivation)

/-- The program `c_D` with `[] ⊢_V c_D : V + 1` (Definition 9 of chapter 4).
Every `first` and `next` of it asks about `P`, and every `next` uses the
relation `≺_φ`. -/
noncomputable def program (p : Presentation) :
    Item1IntrinsicSevenChallenger.Out p.lt (cap p) [] (cap p + 1) :=
  link (comparisonOfArithmetic p.arithmetic (fun _ _ h => h)) (compile p.derivation)

end PaLeqPrss.Compile
