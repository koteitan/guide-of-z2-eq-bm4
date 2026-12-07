import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! # The function `φ(α) = ω^α` and the tower `τ(n)` (Definition 1 and Fact 1 of chapter 6)

`φ(α) = max(1, sup_{β<α} φ(β)·ω)`. This is `ω^α`; only the properties below
are used. `τ(0) = 1` and `τ(n+1) = φ(τ(n))`. -/

namespace PaLeqPrss.Tower

open Ordinal Set

/-- `φ(α) = max(1, sup_{β<α} φ(β)·ω)`. -/
noncomputable def phi : Ordinal.{0} → Ordinal.{0} :=
  Ordinal.lt_wf.fix (fun α ih => max 1 (⨆ β : Iio α, ih β.1 β.2 * ω))

theorem phi_eq (α : Ordinal.{0}) : phi α = max 1 (⨆ β : Iio α, phi β.1 * ω) :=
  Ordinal.lt_wf.fix_eq _ α

theorem one_le_phi (α : Ordinal.{0}) : 1 ≤ phi α := by
  rw [phi_eq]
  exact le_max_left _ _

theorem phi_pos (α : Ordinal.{0}) : 0 < phi α :=
  zero_lt_one.trans_le (one_le_phi α)

theorem mul_omega_le_phi {β α : Ordinal.{0}} (h : β < α) : phi β * ω ≤ phi α := by
  rw [phi_eq α]
  exact (Ordinal.le_iSup (fun b : Iio α => phi b.1 * ω) ⟨β, h⟩).trans (le_max_right _ _)

theorem self_lt_mul_omega {a : Ordinal.{0}} (ha : 0 < a) : a < a * ω := by
  simpa using mul_lt_mul_of_pos_left one_lt_omega0 ha

theorem phi_lt_phi {β α : Ordinal.{0}} (h : β < α) : phi β < phi α :=
  (self_lt_mul_omega (phi_pos β)).trans_le (mul_omega_le_phi h)

theorem phi_strictMono : StrictMono phi := fun _ _ h => phi_lt_phi h

theorem phi_mono : Monotone phi := phi_strictMono.monotone

/-- `a·ω` is closed under addition. -/
theorem add_lt_mul_omega {a u v : Ordinal.{0}} (hu : u < a * ω) (hv : v < a * ω) :
    u + v < a * ω := by
  have ha : 0 < a := by
    rcases eq_or_ne a 0 with h | h
    · rw [h, zero_mul] at hu
      exact absurd hu (not_lt.mpr (zero_le ..))
    · exact pos_iff_ne_zero.mpr h
  obtain ⟨c, hc, hu'⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hu
  obtain ⟨c', hc', hv'⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hv
  obtain ⟨n, rfl⟩ := lt_omega0.mp hc
  obtain ⟨m, rfl⟩ := lt_omega0.mp hc'
  calc u + v ≤ a * n + a * m := add_le_add hu'.le hv'.le
    _ = a * ((n + m : ℕ) : Ordinal) := by rw [Nat.cast_add, mul_add]
    _ < a * ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 _) ha

theorem mul_nat_lt_mul_omega {a u : Ordinal.{0}} (hu : u < a * ω) : ∀ n : ℕ, u * n < a * ω
  | 0 => by
    rw [Nat.cast_zero, mul_zero]
    exact (zero_le ..).trans_lt hu
  | n + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact add_lt_mul_omega (mul_nat_lt_mul_omega hu n) hu

theorem lt_phi_succ_of {M x : Ordinal.{0}} (h : x < phi M * ω) : x ≤ phi (M + 1) :=
  h.le.trans (mul_omega_le_phi (Order.lt_add_one_iff.mpr le_rfl))

theorem lt_mul_omega_of_le {M x : Ordinal.{0}} (h : x ≤ phi M) : x < phi M * ω :=
  h.trans_lt (self_lt_mul_omega (phi_pos M))

/-- `x, y ≤ φ(M)` implies `x + y + 1 ≤ φ(M+1)`. -/
theorem add_add_one_le_phi {M x y : Ordinal.{0}} (hx : x ≤ phi M) (hy : y ≤ phi M) :
    x + y + 1 ≤ phi (M + 1) :=
  lt_phi_succ_of (add_lt_mul_omega (add_lt_mul_omega (lt_mul_omega_of_le hx)
    (lt_mul_omega_of_le hy)) (lt_mul_omega_of_le (one_le_phi M)))

theorem add_one_le_phi {a b : Ordinal.{0}} (h : a ≤ phi b) : a + 1 ≤ phi (b + 1) := by
  simpa using add_add_one_le_phi h (zero_le .. : (0 : Ordinal.{0}) ≤ phi b)

/-- A lower bound criterion: `φ(α) ≤ c` when `1 ≤ c` and `φ(β)·n ≤ c` for
all `β < α` and all `n`. -/
theorem phi_le_of {α c : Ordinal.{0}} (h1 : 1 ≤ c) (h : ∀ β < α, ∀ n : ℕ, phi β * n ≤ c) :
    phi α ≤ c := by
  rw [phi_eq]
  refine max_le h1 (Ordinal.iSup_le fun b => ?_)
  refine (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr fun b' hb' => ?_
  obtain ⟨n, rfl⟩ := lt_omega0.mp hb'
  exact h b.1 b.2 n

theorem omega_le_phi_one : ω ≤ phi 1 := by
  have := mul_omega_le_phi (zero_lt_one (α := Ordinal.{0}))
  exact (one_mul ω ▸ mul_le_mul' (one_le_phi 0) le_rfl).trans this

/-- `τ(0) = 1`, `τ(n+1) = φ(τ(n))`. -/
noncomputable def tower : ℕ → Ordinal.{0}
  | 0 => 1
  | n + 1 => phi (tower n)

theorem iterate_phi_lt_tower {x : Ordinal.{0}} (hx : x < ω) :
    ∀ n : ℕ, phi^[n] (phi x) < tower (n + 2)
  | 0 => phi_lt_phi (hx.trans_le omega_le_phi_one)
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact phi_lt_phi (iterate_phi_lt_tower hx n)

end PaLeqPrss.Tower
