import PaLeqPrss.Embed

/-! # A restatement of Proposition 1 (Property 1 of chapter 5)

Proposition 1 (`Assumption1`) with a number `h` holds exactly when the tree of executions
has no infinite branch and its height `ht(ρ₀)` is below `ord(T_h)`. -/

namespace PaLeqPrss.Machine

open PaLeqPrss.PrSS (GenSeq Lt)

variable {V : Nat} (start : Config V)

/-- The executions from `start`, with their last configurations. -/
abbrev Exec := Σ K : Config V, Run start K

/-- The execution `ρ₀` of length 0. -/
def Exec.init : Exec start := ⟨start, .init⟩

/-- `Ext ρ' ρ`: the execution `ρ'` extends `ρ` by one step. -/
def Ext (ρ' ρ : Exec start) : Prop := ∃ a, ∃ s : Step ρ.1 a ρ'.1, ρ'.2 = ρ.2.step a s

variable {start}

/-- `ht(ρ) = sup {ht(ρ') + 1 | ρ' extends ρ by one step}`. -/
noncomputable def ht (hwf : WellFounded (Ext start)) : Exec start → Ordinal.{0} :=
  hwf.fix (fun ρ ih => ⨆ ρ' : {ρ' // Ext start ρ' ρ}, ih ρ'.1 ρ'.2 + 1)

theorem ht_eq (hwf : WellFounded (Ext start)) (ρ : Exec start) :
    ht hwf ρ = ⨆ ρ' : {ρ' // Ext start ρ' ρ}, ht hwf ρ'.1 + 1 :=
  hwf.fix_eq _ ρ

theorem ht_lt (hwf : WellFounded (Ext start)) {ρ' ρ : Exec start} (h : Ext start ρ' ρ) :
    ht hwf ρ' < ht hwf ρ := by
  rw [ht_eq hwf ρ]
  exact (Order.lt_add_one_iff.mpr le_rfl).trans_le
    (Ordinal.le_iSup (fun ρ' : {ρ' // Ext start ρ' ρ} => ht hwf ρ'.1 + 1) ⟨ρ', h⟩)

theorem ht_le_init (hwf : WellFounded (Ext start)) :
    {K : Config V} → (ρ : Run start K) → ht hwf ⟨K, ρ⟩ ≤ ht hwf (Exec.init start)
  | _, .init => le_rfl
  | _, .step ρ a s => (ht_lt hwf ⟨a, s, rfl⟩).le.trans (ht_le_init hwf ρ)

/-- `ord(A)`, the order type of the sequences below `A`. -/
noncomputable def ord (A : GenSeq) : Ordinal.{0} := Ordinal.typein Lt A

/-- Property 1 of chapter 5. -/
theorem property1 (h : Nat) :
    Assumption1 start h ↔
      ∃ hwf : WellFounded (Ext start), ht hwf (Exec.init start) < ord (PaLeqPrss.PrSS.seed h) := by
  constructor
  · rintro ⟨rk⟩
    let arrE : Exec start → GenSeq := fun ρ => rk.arr ρ.2
    have sub : ∀ {ρ' ρ : Exec start}, Ext start ρ' ρ → Lt (arrE ρ') (arrE ρ) := by
      rintro ρ' ρ ⟨a, s, e⟩
      show Lt (rk.arr ρ'.2) (rk.arr ρ.2)
      rw [e]
      exact rk.descent ρ.2 a s
    have hwf : WellFounded (Ext start) :=
      Subrelation.wf (fun h => sub h) (InvImage.wf arrE PaLeqPrss.PrSS.wellOrdered.wellFounded)
    have bound : ∀ ρ, ht hwf ρ ≤ ord (arrE ρ) := by
      intro ρ
      refine hwf.induction (C := fun ρ => ht hwf ρ ≤ ord (arrE ρ)) ρ (fun ρ ih => ?_)
      rw [ht_eq hwf ρ]
      apply Ordinal.iSup_le
      rintro ⟨ρ', hext⟩
      exact Order.add_one_le_of_lt ((ih ρ' hext).trans_lt ((Ordinal.typein_lt_typein Lt).mpr (sub hext)))
    exact ⟨hwf, (bound _).trans_lt ((Ordinal.typein_lt_typein Lt).mpr rk.initial)⟩
  · rintro ⟨hwf, hlt⟩
    have below : ∀ {K : Config V} (ρ : Run start K), ht hwf ⟨K, ρ⟩ < Ordinal.type Lt :=
      fun ρ => (ht_le_init hwf ρ).trans_lt (hlt.trans (Ordinal.typein_lt_type Lt _))
    refine ⟨{
      arr := fun {K} ρ => Ordinal.enum Lt ⟨ht hwf ⟨K, ρ⟩, below ρ⟩
      initial := ?_
      descent := ?_ }⟩
    · apply (Ordinal.typein_lt_typein Lt).mp
      rw [Ordinal.typein_enum]
      exact hlt
    · intro K K' ρ a s
      exact Ordinal.enum_lt_enum.mpr (ht_lt hwf ⟨a, s, rfl⟩)

end PaLeqPrss.Machine
