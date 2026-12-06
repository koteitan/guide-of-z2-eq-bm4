import PaLeqPrss.OneSorted

/-! # `c_D` uses only the commands of the guide

The program `c_D` of a presentation of PA uses only `call`, `alloc`,
`allocBatch`, `first` and `next` (`Plain`). Every configuration of an
execution from `⟨c_D, []⟩` then has one of these commands. So the steps of
the commands `fresh`, `pack` and `unpack`, which the programs of the guide
do not have, never occur, and the executions are those of Definition 6 of
chapter 4. -/

namespace PaLeqPrss.Machine

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Code Tag Param args Init Layout)

variable {V : Nat}

/-! ## The machine keeps `Plain` -/

mutual
/-- Every body of the value, and every value it captures, is `Plain`. -/
def Val.Plain : {t : Tag I} → Val V t → Prop
  | _, .mk _ w _ body => (∀ p, PaLeqPrss.Plain (body p)) ∧ Vals.Plain w

def Vals.Plain : {Δ : List (Tag I)} → Vals V Δ → Prop
  | _, .nil => True
  | _, .cons v vs => Val.Plain v ∧ Vals.Plain vs
end

def Config.Plain (K : Config V) : Prop := PaLeqPrss.Plain K.code ∧ Vals.Plain K.env

theorem Val.plain_iff {t : Tag I} (v : Val V t) :
    Val.Plain v ↔ (∀ p, PaLeqPrss.Plain (v.body p)) ∧ Vals.Plain v.vals := by
  cases v; rfl

theorem Vals.get_plain : {Γ : List (Tag I)} → (env : Vals V Γ) → Vals.Plain env →
    {t : Tag I} → (x : Var Γ t) → Val.Plain (env.get x)
  | _, .cons v _, h, _, ⟨0, e⟩ => by
    cases e; exact h.1
  | _, .cons _ vs, h, _, ⟨i+1, e⟩ => Vals.get_plain vs h.2 ⟨i, e⟩
  | _, .nil, _, _, ⟨_, e⟩ => by simp at e

theorem Vals.pick_plain {Γ : List (Tag I)} (env : Vals V Γ) (h : Vals.Plain env) :
    {Δ : List (Tag I)} → (xs : Vars Γ Δ) → Vals.Plain (env.pick xs)
  | _, .nil => trivial
  | _, .cons x xs => ⟨Vals.get_plain env h x, Vals.pick_plain env h xs⟩

theorem Vals.append_plain : {Δ Θ : List (Tag I)} → (vs : Vals V Δ) → (ws : Vals V Θ) →
    Vals.Plain vs → Vals.Plain ws → Vals.Plain (vs.append ws)
  | _, _, .nil, _, _, h => h
  | _, _, .cons _ vs, ws, h, h' => ⟨h.1, Vals.append_plain vs ws h.2 h'⟩

theorem batch_plain {g : Nat} : {n : Nat} → {spec : Fin n → Init I} → {Γ Δ : List (Tag I)} →
    (layout : Layout I V g n spec Γ Δ) →
    (body : (i : Fin n) → (p : Param (spec i).target) →
      Code I V (args (spec i).target p ++ (spec i).caps) (spec i).grade) →
    (∀ i p, PaLeqPrss.Plain (body i p)) →
    (env : Vals V Γ) → Vals.Plain env → Vals.Plain (batch layout body env)
  | _, _, _, _, .nil, _, _, _, henv => henv
  | _, _, _, _, .cons _ _ _ refs tail, body, hbody, env, henv =>
    batch_plain tail (fun i p => body i.succ p) (fun i p => hbody i.succ p) _
      ⟨⟨hbody 0, Vals.pick_plain env henv refs⟩, henv⟩

theorem Val.token_plain (n : Nat) (Y) : Val.Plain (Val.token (V := V) n Y) :=
  ⟨fun p => (nomatch p), trivial⟩

theorem Step.plain {K K' : Config V} {a : Option Nat} (s : Step K a K') (hK : K.Plain) : K'.Plain := by
  obtain ⟨hcode, henv⟩ := hK
  cases s with
  | @call Γ d t fits f p xs env =>
    have hv := (Val.plain_iff (env.get f)).mp (Vals.get_plain env henv f)
    exact ⟨hv.1 p, Vals.append_plain _ _ (Vals.pick_plain env henv xs) hv.2⟩
  | alloc =>
    rename_i Γ Δ t d e grade fits ordinary refs body next env
    exact ⟨hcode.2, ⟨hcode.1, Vals.pick_plain env henv refs⟩, henv⟩
  | allocBatch =>
    rename_i Γ Δ d g n grade spec layout body after env
    exact ⟨hcode.2, batch_plain layout body hcode.1 env henv⟩
  | first y => exact ⟨hcode y, Val.token_plain y _, henv⟩
  | next y legal => exact ⟨hcode y legal, Val.token_plain y _, henv⟩
  | stay _ => exact ⟨hcode, henv⟩

theorem Run.plain {start : Config V} (h0 : start.Plain) :
    {K : Config V} → Run start K → K.Plain
  | _, .init => h0
  | _, .step ρ _ s => s.plain (Run.plain h0 ρ)

theorem not_unsupported {Γ : List (Tag I)} {d : Nat} {c : Code I V Γ d} (h : PaLeqPrss.Plain c) :
    ¬ Unsupported c := by
  cases c <;> simp_all [Unsupported, PaLeqPrss.Plain]

/-- From a `Plain` start, no configuration of an execution has the
command `fresh`, `pack` or `unpack`. -/
theorem Run.supported {start : Config V} (h0 : start.Plain) {K : Config V} (ρ : Run start K) :
    ¬ Unsupported K.code :=
  not_unsupported (Run.plain h0 ρ).1

end PaLeqPrss.Machine

/-! ## The programs of the compiler are `Plain` -/

namespace PaLeqPrss.PlainCode

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicSevenCompiler (Producer Open)

abbrev I := fullModel

/-- Every program of the producer is `Plain`. -/
def ProducerPlain {F : SortContext sig} {A : OpenFormula sig F} (p : Producer I A) : Prop :=
  ∀ η V d cap fuel Γ k, PaLeqPrss.Plain (p.emit η V d cap fuel (Γ := Γ) k).1

def OpenPlain {F : SortContext sig} {H} {A : OpenFormula sig F} (p : Open I H A) : Prop :=
  ∀ η V d cap fuel Γ refs k, PaLeqPrss.Plain (p.emit η V d cap fuel (Γ := Γ) refs k).1

open private atBase mapRefs extend one fromProducer from Z2BM4.Source.IntrinsicSevenLeaves

theorem lower_plain {V d : Nat} {Γ : List (Item1IntrinsicQuantified.Tag I)}
    (code : Item1IntrinsicQuantified.Code I V Γ d) (ok : Item1IntrinsicRegular.Regular code)
    {Θ : List (Item1IntrinsicDescriptor.Tag I)}
    (bind : ∀ {a}, Var Γ a → Var Θ (Item1IntrinsicDescriptor.Tag.base a)) :
    PaLeqPrss.Plain (Item1IntrinsicSevenLeaves.lower code ok bind).1 := by
  induction code generalizing Θ with
  | call => trivial
  | alloc grade fits refs body next ih ih' =>
    exact And.intro (fun p => ih p _ _) (ih' _ _)

theorem fromProducer_plain {F : SortContext sig} {A : OpenFormula sig F} (p) (safe) :
    ProducerPlain (fromProducer (I := I) (A := A) p safe) :=
  fun _ _ _ _ _ _ _ => lower_plain _ _ _

theorem ndrec_plain {α : Type _} {T a b : α} {F : SortContext sig} {A : OpenFormula sig F}
    (m : T = a → Producer I A) (e : a = b) (h : T = b) (hm : ∀ f, ProducerPlain (m f)) :
    ProducerPlain (Eq.ndrec (motive := fun x => T = x → Producer I A) m e h) := by
  subst e; exact hm h

theorem casesOn_plain {α : Type _} {T : Option α} {F : SortContext sig} {A : OpenFormula sig F}
    (f : T = none → Producer I A) (g : (q : α) → T = some q → Producer I A)
    (hf : ∀ h, ProducerPlain (f h)) (hg : ∀ q h, ProducerPlain (g q h)) (t : Option α) (e : T = t) :
    ProducerPlain (Option.casesOn (motive := fun t => T = t → Producer I A) t f g e) := by
  cases t
  · exact hf e
  · exact hg _ e

/-- The programs of the logical axioms. -/
theorem logical_plain {F : SortContext sig} {A : OpenFormula sig F} (ax : HilbertBaseAxiom sig A) :
    ProducerPlain (Item1IntrinsicSevenLeaves.logical (I := I) ax) := by
  unfold Item1IntrinsicSevenLeaves.logical
  exact casesOn_plain _ _ (fun _ => ndrec_plain _ _ _ (fun _ => fromProducer_plain _ _))
    (fun _ _ => ndrec_plain _ _ _ (fun _ => fromProducer_plain _ _)) _ _

/-- The programs of axioms 1 to 7. -/
theorem arithmetic_plain {F : SortContext sig} {a : Sentence sig} (ax : Z2 a)
    (ok : Item1IntrinsicArithmeticLeaves.Arithmetic a) :
    ProducerPlain (Item1IntrinsicSevenLeaves.arithmetic (F := F) ax ok) :=
  fun _ _ _ _ _ _ _ => lower_plain _ _ _

theorem openIn_plain {F : SortContext sig} {A : OpenFormula sig F} {p : Producer I A} (h : ProducerPlain p)
    (H) : OpenPlain (p.openIn H) :=
  fun η V d cap fuel _ _ k => h η V d cap fuel _ k

theorem closed_plain {F : SortContext sig} {A : OpenFormula sig F} {p : Open I (fun _ => []) A}
    (h : OpenPlain p) : ProducerPlain p.closed :=
  fun η V d cap fuel _ k => h η V d cap fuel _ .nil k

variable {F G : SortContext sig} {H : Item1IntrinsicSevenCompiler.Hypotheses I F} {A B : OpenFormula sig F}

theorem substitute_plain (σ : VariableSubstitution sig F [] G) {p : Open I H A} (h : OpenPlain p) :
    OpenPlain (Item1IntrinsicSevenCompiler.substitute σ p) :=
  fun _ _ _ _ _ _ _ _ => h _ _ _ _ _ _ _ _

theorem strengthen_plain {s} {H' : Item1IntrinsicSevenCompiler.Hypotheses I (s::F)}
    {p : Open I H' (A.weakenFree s)} (same : ∀ η x, H' (η.pushFree x) = H η) (h : OpenPlain p) :
    OpenPlain (Item1IntrinsicSevenCompiler.strengthen p same) :=
  fun _ _ _ _ _ _ _ _ => h _ _ _ _ _ _ _ _

theorem generalize_plain {s} {a : OpenFormula sig (s::F)} {H' : Item1IntrinsicSevenCompiler.Hypotheses I (s::F)}
    {p : Open I H' a} (same : ∀ η x, H' (η.pushFree x) = H η) (h : OpenPlain p) :
    OpenPlain (Item1IntrinsicSevenCompiler.generalize p same) := by
  intro η V d cap fuel Γ refs k
  cases d with
  | zero => exact absurd fuel (by show ¬ (p.bound + Item1IntrinsicQuantified.rank a + 5 ≤ 0); omega)
  | succ d => exact And.intro (fun _ => h _ _ _ _ _ _ _ _) trivial

theorem mp_plain {x : Open I H A} {f : Open I H (A.imp B)} (hx : OpenPlain x) (hf : OpenPlain f) :
    OpenPlain (Item1IntrinsicSevenCompiler.mp x f) := by
  intro η V d cap fuel Γ refs k
  cases d with
  | zero => exact absurd fuel (by
      show ¬ (x.bound + f.bound + Item1IntrinsicQuantified.rank A +
        Item1IntrinsicQuantified.rank (A.imp B) + 4 ≤ 0); omega)
  | succ d =>
    exact And.intro (fun _ => And.intro (fun _ => trivial) (hx _ _ _ _ _ _ _ _)) (hf _ _ _ _ _ _ _ _)

/-! ## `comp(D)` for a derivation of PA -/

open PaLeqPrss.OneSorted (ctx)

theorem closeLeaf_plain : (F : List Unit) → {a : OpenFormula sig (ctx F)} → {p : Producer I a} →
    ProducerPlain p → ProducerPlain (OneSorted.closeLeaf F p)
  | [], _, _, h => h
  | _ :: F, _, _, h => closeLeaf_plain F (closed_plain (generalize_plain _ (openIn_plain h _)))

theorem leaf_plain : {F : List Unit} → {a : OpenFormula sig (ctx F)} → (ax : OneSorted.Axiom F a) →
    ProducerPlain ax.leaf
  | _, _, .arith ax _ => arithmetic_plain ax _
  | _, _, .induction θ _ =>
    closed_plain (substitute_plain _ (openIn_plain (closeLeaf_plain _
      (fun η V d cap fuel _ k => PaLeqPrss.Compile.openLeaf_plain θ η V d cap fuel k)) _))

theorem compile_plain : {F : List Unit} → {a : OpenFormula sig (ctx F)} →
    (D : OneSorted.Derivation F a) → OpenPlain (OneSorted.compile D)
  | _, _, .logical_axiom ax _ => openIn_plain (logical_plain ax) _
  | _, _, .theory_axiom ax => openIn_plain (leaf_plain ax) _
  | _, _, .modus_ponens x f => mp_plain (compile_plain x) (compile_plain f)
  | _, _, .forall_generalization p => generalize_plain _ (compile_plain p)
  | _, _, .free_strengthening p => strengthen_plain _ (compile_plain p)
  | _, _, .free_substitution σ _ p => substitute_plain σ (compile_plain p)

/-! ## The challenger and `c_D` -/

section Challenger

open Item1IntrinsicSevenChallenger (Comparison FormulaR comparisonOfArithmetic)

open private comparisonBranch caseBody pairBody witnessBody openMinimum inhabitedBody provideWitness
  from Z2BM4.Source.IntrinsicSevenChallenger

variable {R : Nat → Nat → Prop} {φ : FormulaR}

/-- Every program of the comparison is `Plain`. -/
def ComparisonPlain (comp : Comparison φ R) : Prop :=
  ∀ y x legal Γ V d cap enough k,
    PaLeqPrss.Plain (comp.emit y x legal (Γ := Γ) (V := V) (d := d) cap enough k).1

theorem comparisonOfArithmetic_plain (arith : Item1IntrinsicArithmeticLeaves.Arithmetic φ)
    (represents : ∀ y x, R y x → φ.satisfies (Item1ArithmeticRoot.Order.endpoints fullModel y x)) :
    ComparisonPlain (comparisonOfArithmetic arith represents) :=
  fun _ _ _ _ _ _ _ _ _ => lower_plain _ _ _

variable {comp : Comparison φ R} (hc : ComparisonPlain comp) {V : Nat}
  (wide : comp.bound + Item1IntrinsicQuantified.rank φ + 64 ≤ V)
include hc

theorem comparisonBranch_plain (x y : Nat) (legal : R y x) {Γ} (py m k0) :
    PaLeqPrss.Plain (comparisonBranch comp wide x y legal (Γ := Γ) py m k0).1 :=
  And.intro (fun _ => And.intro (fun _ => And.intro (fun _ => trivial) trivial) trivial)
    (hc _ _ _ _ _ _ _ _ _)

theorem caseBody_plain (x : Nat) : PaLeqPrss.Plain (caseBody comp wide x).1 :=
  And.intro (fun _ y legal => comparisonBranch_plain hc wide x y legal _ _ _) trivial

theorem pairBody_plain (x : Nat) : PaLeqPrss.Plain (pairBody comp wide x).1 :=
  And.intro (fun _ => caseBody_plain hc wide x) trivial

theorem witnessBody_plain (x : Nat) : PaLeqPrss.Plain (witnessBody comp wide x).1 :=
  And.intro (fun _ => pairBody_plain hc wide x) trivial

theorem openMinimum_plain : PaLeqPrss.Plain (openMinimum comp wide).1 :=
  And.intro (fun _ => trivial) (And.intro (fun x => witnessBody_plain hc wide x) trivial)

theorem provideWitness_plain : PaLeqPrss.Plain (provideWitness comp wide).1 :=
  fun _ => And.intro (fun _ => And.intro (fun _ => trivial) trivial)
    (And.intro (fun _ => openMinimum_plain hc wide) trivial)

omit hc in
theorem link_plain (hc : ComparisonPlain comp) {proof : Producer I (OneSorted.Min φ)}
    (hp : ProducerPlain proof) : PaLeqPrss.Plain (OneSorted.link comp proof).1 :=
  And.intro (fun _ => provideWitness_plain hc _) (hp _ _ _ _ _ _ _)

end Challenger

/-- `c_D` uses only the commands of the guide. -/
theorem program_plain (p : OneSorted.Presentation) : PaLeqPrss.Plain p.program.1 :=
  link_plain (comparisonOfArithmetic_plain _ _) (closed_plain (compile_plain p.derivation))

end PaLeqPrss.PlainCode

namespace PaLeqPrss.OneSorted

/-- No configuration of an execution from `⟨c_D, []⟩` has the command
`fresh`, `pack` or `unpack`. -/
theorem supported (p : Presentation) {K : Machine.Config p.cap}
    (ρ : Machine.Run (Machine.initial p.program) K) : ¬ Machine.Unsupported K.code :=
  Machine.Run.supported
    (show (Machine.initial p.program).Plain from ⟨PlainCode.program_plain p, trivial⟩) ρ

end PaLeqPrss.OneSorted
