import PaLeqPrss.Machine

/-! # Ranking and embedding (Chapters 3 and 5)

`embed_of` is Theorem 2 of chapter 3 (Theorem 1 of chapter 5) for any
program `c` with `[] ⊢_V c : V + 1` whose `next` uses the relation `R`.
Proposition 1 of chapter 5 (`Assumption1`) is a hypothesis here. This file does not assume it
as an axiom. `Assumption1.lean` proves it for the single-sorted `c_D`.

Theorem 1 of chapter 3 for PA is `PaLeqPrss.OneSorted.pa_le_prss_unconditional`,
obtained from `PaLeqPrss.OneSorted.pa_le_prss` and
`PaLeqPrss.OneSorted.assumption1`. This file
also has the same theorem for PA₂ (`pa_le_prss`). -/

namespace PaLeqPrss.Machine

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Code Tag)

open Item1IntrinsicSourceTree (SourcedWith Permits)

open PaLeqPrss.PrSS (GenSeq Lt)

variable {V : Nat}

/-- A descending sequence `(x_0, …, x_m)`: `R(x_i, x_{i+1})` for `i < m`. -/
def Desc (R : Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => R a b ∧ Desc R (b :: l)

/-- Every element after the first has a predecessor in the sequence. -/
theorem Desc.prev {R : Nat → Nat → Prop} :
    ∀ (y : Nat) (L : List Nat), Desc R (y :: L) → ∀ x ∈ L, ∃ z ∈ y :: L, R z x
  | _, [], _, _, hx => by simp at hx
  | y, a :: L, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨y, by simp, h.1⟩
    · obtain ⟨z, hz, hR⟩ := Desc.prev a L h.2 x hx
      exact ⟨z, List.mem_cons_of_mem _ hz, hR⟩

abbrev P := Item1IntrinsicSevenChallenger.P

/-- A step that is allowed in the proof of Lemma 2: for `first`, the
answer `y`; for `next R x tok`, the element before `x` in `(y, L)`. -/
theorem progress {R : Nat → Nat → Prop} (K : Config V) (L : List Nat) (y : Nat) (hdesc : Desc R (y :: L))
    (hK : K.Good (· ∈ L) (Permits P R)) :
    ∃ a K', Step K a K' ∧ ∀ n, a = some n → n ∈ y :: L := by
  obtain ⟨Γ, d, code, env⟩ := K
  obtain ⟨hΓ, hcode, _⟩ := hK
  cases code with
  | call => exact ⟨none, _, Step.call, by simp⟩
  | alloc => exact ⟨none, _, Step.alloc, by simp⟩
  | allocBatch => exact ⟨none, _, Step.allocBatch, by simp⟩
  | fresh => exact ⟨none, _, Step.stay trivial, by simp⟩
  | pack => exact ⟨none, _, Step.stay trivial, by simp⟩
  | unpack => exact ⟨none, _, Step.stay trivial, by simp⟩
  | first => exact ⟨some y, _, Step.first y, by simp⟩
  | next R' x tok branch =>
    obtain ⟨_, hR⟩ := hcode.1
    have e : R' = R := hR R' rfl
    subst e
    have hx : x ∈ L := hΓ x _ (Var.mem tok)
    obtain ⟨z, hz, hzx⟩ := Desc.prev y L hdesc x hx
    exact ⟨some z, _, Step.next z hzx, by simpa using hz⟩

section Ranking

variable {start : Config V} {h : Nat} (rk : Ranking start h) (R : Nat → Nat → Prop)

/-- `reach(x, A)` (Definition 2 of chapter 5). -/
def Reach (x : Nat) (A : GenSeq) : Prop :=
  ∃ (L : List Nat) (K : Config V) (ρ : Run start K),
    Desc R (x :: L) ∧ (∀ n ∈ ρ.rep, n ∈ x :: L) ∧ rk.arr ρ = A

theorem reach_init (x : Nat) : Reach rk R x (rk.arr Run.init) :=
  ⟨[], start, .init, trivial, by simp [Run.rep], rfl⟩

/-- `f(x)`, the least `A` with `reach(x, A)`. -/
noncomputable def rank (x : Nat) : GenSeq :=
  PaLeqPrss.PrSS.wellOrdered.wellFounded.min {A | Reach rk R x A} ⟨_, reach_init rk R x⟩

theorem reach_rank (x : Nat) : Reach rk R x (rank rk R x) :=
  WellFounded.min_mem PaLeqPrss.PrSS.wellOrdered.wellFounded {A | Reach rk R x A} ⟨_, reach_init rk R x⟩

theorem rank_le {x : Nat} {A : GenSeq} (hA : Reach rk R x A) : ¬ Lt A (rank rk R x) :=
  WellFounded.not_lt_min PaLeqPrss.PrSS.wellOrdered.wellFounded {A | Reach rk R x A} (x := A) hA

theorem lt_of_not_lt_of_lt {A B C : GenSeq} (h1 : ¬ Lt B A) (h2 : Lt B C) : Lt A C := by
  rcases PaLeqPrss.PrSS.wellOrdered.trichotomy A B with e | lt | gt
  · subst e; exact h2
  · exact PaLeqPrss.PrSS.wellOrdered.transitive lt h2
  · exact absurd gt h1

/-- Every `f(x)` is below `T_h`. -/
theorem rank_lt_seed (x : Nat) : Lt (rank rk R x) (PaLeqPrss.PrSS.seed h) :=
  lt_of_not_lt_of_lt (rank_le rk R (reach_init rk R x)) rk.initial

variable {rk R}

/-- Lemma 2 of chapter 5. -/
theorem rank_lt (hstart : ∀ S, start.Good S (Permits P R)) {x y : Nat} (hyx : R y x) :
    Lt (rank rk R y) (rank rk R x) := by
  obtain ⟨L, K, ρ, hdesc, hrep, harr⟩ := reach_rank rk R x
  have hgood : K.Good (· ∈ x :: L) (Permits P R) := Run.good (hstart _) ρ hrep
  obtain ⟨a, K', s, ha⟩ := progress K (x :: L) y ⟨hyx, hdesc⟩ hgood
  have hreach : Reach rk R y (rk.arr (ρ.step a s)) := by
    refine ⟨x :: L, K', ρ.step a s, ⟨hyx, hdesc⟩, ?_, rfl⟩
    intro n hn
    simp only [Run.rep, List.mem_append] at hn
    rcases hn with hn | hn
    · exact ha n (Option.mem_toList.mp hn)
    · exact List.mem_cons_of_mem _ (hrep n hn)
  have hdown := rk.descent ρ a s
  rw [harr] at hdown
  exact lt_of_not_lt_of_lt (rank_le rk R hreach) hdown

/-- Theorem 1 of chapter 5 (Theorem 2 of chapter 3). -/
theorem embedding (hstart : ∀ S, start.Good S (Permits P R))
    (total : ∀ x y, x = y ∨ R x y ∨ R y x) :
    Function.Injective (rank rk R) ∧ ∀ x y, R x y ↔ Lt (rank rk R x) (rank rk R y) := by
  have irrefl : ∀ A : GenSeq, ¬ Lt A A := fun A => PaLeqPrss.PrSS.wellOrdered.wellFounded.irrefl.irrefl A
  refine ⟨fun x y e => ?_, fun x y => ⟨rank_lt hstart, fun hlt => ?_⟩⟩
  · rcases total x y with e' | hxy | hyx
    · exact e'
    · exact absurd (e ▸ rank_lt hstart hxy) (irrefl _)
    · exact absurd (e ▸ rank_lt hstart hyx) (irrefl _)
  · rcases total x y with e' | hxy | hyx
    · subst e'; exact absurd hlt (irrefl _)
    · exact hxy
    · exact absurd (PaLeqPrss.PrSS.wellOrdered.transitive hlt (rank_lt hstart hyx)) (irrefl _)

end Ranking

/-! ## Embedding for a program `c` with `[] ⊢_V c : V + 1` -/

open Item1IntrinsicSevenChallenger (Out)

/-- The initial configuration `K_0 = ⟨c, []⟩` of a program `c`. -/
def initial {R : Nat → Nat → Prop} {V : Nat} (c : Out R V [] (V + 1)) : Config V :=
  ⟨[], V + 1, c.1, .nil⟩

theorem initial_good {R : Nat → Nat → Prop} (c : Out R V [] (V + 1)) (S : Nat → Prop) :
    (initial c).Good S (Permits P R) :=
  ⟨fun _ _ hm => by simp [initial] at hm, c.2, trivial⟩

/-- Theorem 2 of chapter 3, for a program `c` whose `next` uses `R`. -/
theorem embed_of {R : Nat → Nat → Prop} (c : Out R V [] (V + 1))
    (total : ∀ x y, x = y ∨ R x y ∨ R y x) (h : Nat) (A : Assumption1 (initial c) h) :
    ∃ f : Nat → GenSeq, (∀ x, Lt (f x) (PaLeqPrss.PrSS.seed h)) ∧ Function.Injective f ∧
      ∀ x y, R x y ↔ Lt (f x) (f y) := by
  obtain ⟨rk⟩ := A
  obtain ⟨inj, iff⟩ := embedding (rk := rk) (initial_good c) total
  exact ⟨rank rk R, rank_lt_seed rk R, inj, iff⟩

theorem type_le_of {R : Nat → Nat → Prop} [IsWellOrder Nat R] (c : Out R V [] (V + 1))
    (total : ∀ x y, x = y ∨ R x y ∨ R y x) (h : Nat) (A : Assumption1 (initial c) h) :
    Ordinal.type R ≤ PaLeqPrss.PrSS.ordinal := by
  obtain ⟨f, _, _, iff⟩ := embed_of c total h A
  exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone f (fun x y hxy => (iff x y).mp hxy)⟩

/-! ## The PrSS lower bound for PA₂ -/

open PaLeqPrss.Peano (Presentation)

/-- The initial configuration `K_0 = ⟨c_D, []⟩` of a presentation. -/
noncomputable def start (p : Presentation) : Config (PaLeqPrss.Compile.cap p) :=
  initial (PaLeqPrss.Compile.program p)

/-- Theorem 2 of chapter 3. -/
theorem embed (p : Presentation) (h : Nat) (A : Assumption1 (start p) h) :
    ∃ f : Nat → GenSeq, (∀ x, Lt (f x) (PaLeqPrss.PrSS.seed h)) ∧ Function.Injective f ∧
      ∀ x y, p.lt x y ↔ Lt (f x) (f y) :=
  embed_of _ p.comparable h A

theorem type_le (p : Presentation) (h : Nat) (A : Assumption1 (start p) h) :
    Ordinal.type p.lt ≤ PaLeqPrss.PrSS.ordinal :=
  type_le_of _ p.comparable h A

/-- The PrSS lower bound for PA₂, under Proposition 1 for the program `c_D`
of every presentation of PA₂. -/
theorem pa_le_prss (assumption : ∀ p : Presentation, ∃ h, Assumption1 (start p) h) :
    PaLeqPrss.Peano.ordinal ≤ PaLeqPrss.PrSS.ordinal := by
  apply Ordinal.iSup_le
  intro p
  obtain ⟨h, A⟩ := assumption p
  exact type_le p h A

end PaLeqPrss.Machine
