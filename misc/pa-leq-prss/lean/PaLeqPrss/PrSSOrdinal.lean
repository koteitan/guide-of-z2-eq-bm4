import PaLeqPrss.PrSS
import Z2BM4.Converse.MatrixWellOrder
import Mathlib.SetTheory.Ordinal.Basic

/-! # The ordinal of PrSS (Section 1.4)

Theorem 1 of Chapter 1 with the BM4 well-order of the upstream project, and
the order type `‖PrSS‖`. -/

namespace PaLeqPrss.PrSS

open YesMetaZFC.BMS StabilityFrame

/-- Theorem 1: `(𝒢, <)` is a strict well-order. -/
theorem wellOrdered : StrictWellOrder GenSeq Lt :=
  strictWellOrder Z2BM4.RowReflection.matrixWellOrder

instance isWellOrder : IsWellOrder GenSeq Lt where
  wf := wellOrdered.wellFounded
  trichotomous x y noXY noYX :=
    (wellOrdered.trichotomy x y).resolve_right (fun cases => cases.elim noXY noYX)

/-- Definition 8: `‖PrSS‖`, the order type of `(𝒢, <)`. -/
noncomputable def ordinal : Ordinal.{0} := Ordinal.type Lt

/-- The seed `T_m` as a generated sequence. -/
def seed (m : Nat) : GenSeq := ⟨T m, .seed m⟩

/-- The strict initial segment below `T_h`. -/
abbrev Below (h : Nat) := {a : GenSeq // Lt a (seed h)}

end PaLeqPrss.PrSS
