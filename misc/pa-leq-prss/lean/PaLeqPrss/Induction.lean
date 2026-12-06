import PaLeqPrss.PA
import PaLeqPrss.Commands
import Z2BM4.Source.IntrinsicSevenCompiler

/-! # The program for an induction axiom of PA (Chapter 4)

The upstream program for the induction axiom of Z₂ passes tokens of the
rank-0 types `n ∈ X`. Here the tokens are values of an arbitrary family
`D n` of types of one rank `r`. For an instance with formula `θ`, the
family is `D n = ⟦θ(n)⟧`. Every rank bound of the upstream program is
shifted by `r`. -/

namespace PaLeqPrss.Induction

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified (N S Ty kont proc univ neg pair bot read readTy rank arrowRow)

open Item1IntrinsicDescriptor (Code row Param args Ordinary)

open Item1IntrinsicSourceTree (Sourced)

abbrev I := fullModel

abbrev T := Item1IntrinsicQuantified.Tag I

abbrev Tag := Item1IntrinsicDescriptor.Tag I

abbrev B (t : T) : Tag := .base t

/-- Programs with the upstream condition `Sourced` and with only the
commands of the guide. -/
abbrev Out (V : Nat) (Γ : List Tag) (d : Nat) :=
  {c : Code I V Γ d // Sourced c ∧ PaLeqPrss.Plain c}

section Family

variable {r : Nat} (D : Nat → Ty I r)

abbrev Token (i : Nat) : T := ⟨r, D i⟩

abbrev Arrow (i : Nat) := proc (Token D i) (Token D (i+1))

abbrev Steps : T := univ N (arrowRow r r) (fun i => (Arrow D i).2)

abbrev AllTokens : T := univ N r (fun n => D n)

abbrev Premise := pair (Token D 0) (Steps D)

abbrev Result := proc (Premise D) (AllTokens D)

end Family

local macro "rk" : tactic =>
  `(tactic| (simp only [Item1IntrinsicDescriptor.row, B, Token, Arrow, Steps, AllTokens, Premise, Result,
      pair, univ, kont, proc, neg, bot, arrowRow] at * <;> omega))

private def save {Γ Δ : List Tag} {V d e : Nat} {t : Tag} (grade : e ≤ d)
    (cap : row t ≤ V) (kind : Ordinary t) (refs : Vars Γ Δ)
    (body : ∀ p : Param t, Out V (args t p ++ Δ) e) (next : Out V (t::Γ) d) : Out V Γ (d+1) :=
  ⟨.alloc grade cap kind refs (fun p => (body p).1) next.1,
    ⟨fun p => (body p).2.1,next.2.1⟩,⟨fun p => (body p).2.2,next.2.2⟩⟩

private def call {Γ V d} {t : Tag} (cap : row t ≤ V) (f : Var Γ t) (p : Param t)
    (xs : Vars Γ (args t p)) : Out V Γ d := ⟨.call cap f p xs,trivial,trivial⟩

private def returnAt {Γ V d} {a : T} (cap : (kont a).1 ≤ V)
    (k : Var Γ (B (kont a))) (x : Var Γ (B a)) : Out V Γ d :=
  call (t := B (kont a)) cap k () (.cons x .nil)

private def applyAt {Γ V d} {a b : T} (cap : (proc a b).1 ≤ V)
    (f : Var Γ (B (proc a b))) (x : Var Γ (B a)) (k : Var Γ (B (kont b))) : Out V Γ d :=
  call (t := B (proc a b)) cap f () (.cons x (.cons k .nil))

variable {r : Nat} (D : Nat → Ty I r)

/-- The token for `i` is the first formal argument. The handler calls the
step at `i` and supplies the saved continuation for the token for `i+1`. -/
def forward {V} (wide : r + 4 ≤ V) (i : Nat) :
    Out V [B (Token D i), B (Steps D), B (kont (Token D (i+1)))] 1 := by
  apply save (t := B (kont (Arrow D i))) (e := 0) (by decide) (by rk) trivial
    (.cons .newest (.cons (⟨2,rfl⟩ : Var _ (B (kont (Token D (i+1))))) .nil))
  · intro _
    exact applyAt (a := Token D i) (b := Token D (i+1)) (by rk) .newest ⟨1,rfl⟩ ⟨2,rfl⟩
  · exact call (t := B (Steps D)) (by rk) ⟨2,rfl⟩ i (.cons .newest .nil)

/-- The continuations `κ_{n-1}, …, κ_0` in allocation order, with the
program that runs after them. -/
structure Block (V : Nat) (Γ : List Tag) (n : Nat) where
  target : List Tag
  spec : Fin n → Item1IntrinsicDescriptor.Init I
  layout : Item1IntrinsicDescriptor.Layout I V 1 n spec Γ target
  body : (j : Fin n) → (p : Param (spec j).target) → Out V (args (spec j).target p ++ (spec j).caps) (spec j).grade
  deliver : Out V target 1

/-- The last continuation is supplied by the caller. Each earlier one
captures the step and the continuation at the next index. -/
def plan {V} (wide : r + 4 ≤ V) (n : Nat) {Γ : List Tag}
    (base : Var Γ (B (Token D 0))) (step : Var Γ (B (Steps D)))
    (k : Var Γ (B (kont (Token D n)))) : Block V Γ n :=
  match n with
  | 0 => ⟨Γ,Fin.elim0,.nil,(fun j => Fin.elim0 j),returnAt (by rk) k base⟩
  | i+1 =>
    let t := B (kont (Token D i))
    let tail := plan wide i base.weaken step.weaken (Var.newest (A := t))
    let spec : Fin (i+1) → Item1IntrinsicDescriptor.Init I :=
      Fin.cases ⟨t, B (Steps D) :: B (kont (Token D (i+1))) :: List.nil, 1⟩ tail.spec
    let refs := Vars.cons step (.cons k .nil)
    ⟨tail.target,spec,.cons (by change r + 1 ≤ V; omega) (by change True; trivial) (by change 1 ≤ 1; decide)
        (by simpa [spec] using refs) (by simpa [spec] using tail.layout),by
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · intro p; exact forward D wide i
      · simpa [spec] using tail.body l,tail.deliver⟩

/-- One `allocBatch` command at depth two, for every number of continuations. -/
def emit {V Γ n} (block : Block V Γ n) : Out V Γ 2 :=
  ⟨.allocBatch (Nat.le_refl 1) block.spec block.layout (fun i p => (block.body i p).1) block.deliver.1,
    ⟨fun i p => (block.body i p).2.1,block.deliver.2.1⟩,⟨fun i p => (block.body i p).2.2,block.deliver.2.2⟩⟩

/-- The body of the value of `Result D`: it receives the premise and a
continuation for `∀n D n`. -/
def build {V} (wide : r + 20 ≤ V) :
    Out V [B (Premise D),B (kont (AllTokens D))] 7 := by
  apply save (t := B (proc (Token D 0) (neg (Steps D)))) (e := 4) (by decide) (by rk) trivial
    (.cons (⟨1,rfl⟩ : Var _ (B (kont (AllTokens D)))) .nil)
  · intro _
    change Out V [B (Token D 0),B (kont (neg (Steps D))), B (kont (AllTokens D))] 4
    apply save (t := B (neg (Steps D))) (e := 3) (by decide) (by rk) trivial
      (.cons (⟨0,rfl⟩ : Var _ (B (Token D 0))) (.cons (⟨2,rfl⟩ : Var _ (B (kont (AllTokens D)))) .nil))
    · intro _
      change Out V [B (Steps D),B (kont bot),B (Token D 0),B (kont (AllTokens D))] 3
      apply save (t := B (AllTokens D)) (e := 2) (by decide) (by rk) trivial
        (.cons (⟨2,rfl⟩ : Var _ (B (Token D 0))) (.cons (⟨0,rfl⟩ : Var _ (B (Steps D))) .nil))
      · intro n
        change Out V [B (kont (Token D n)),B (Token D 0),B (Steps D)] 2
        exact emit (plan D (by omega) n ⟨1,rfl⟩ ⟨2,rfl⟩ .newest)
      · exact returnAt (a := (AllTokens D)) (by rk) ⟨4,rfl⟩ .newest
    · exact returnAt (a := neg (Steps D)) (by rk) ⟨2,rfl⟩ .newest
  · apply save (t := B (kont bot)) (e := 0) (by decide) (by rk) trivial .nil
    · intro _; exact call (t := B bot) (Nat.zero_le _) .newest () .nil
    · exact applyAt (a := (proc (Token D 0) (neg (Steps D)))) (b := bot) (by rk) ⟨2,rfl⟩ ⟨1,rfl⟩ .newest

/-- Allocate the value of `Result D` and return it. -/
def schema {V d Γ} (wide : r + 20 ≤ V) (room : 20 ≤ d)
    (k : Var Γ (B (kont (Result D)))) : Out V Γ d := by
  cases d with
  | zero => omega
  | succ d =>
    apply save (t := B (Result D)) (e := 7) (by omega) (by rk) trivial .nil
    · intro _; exact build D wide
    · exact returnAt (a := Result D) (by rk) k.weaken .newest

end PaLeqPrss.Induction
