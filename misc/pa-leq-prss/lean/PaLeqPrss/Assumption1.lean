import PaLeqPrss.Levels
import PaLeqPrss.PrSSLower

/-! # Proposition 1 holds for every presentation (section 6.9 of chapter 6)

For a presentation with cap `V`, Proposition 1 of chapter 5 holds for `c_D` with `h = V + 3`:
the tree of executions has no infinite branch (`ext_wf`), its height is at
most the reading at level 0 (`ht_le`), this reading is below `τ(V+3)`
(`sem_zero_lt_tower`), and `τ(V+3) ≤ ord(T_{V+3})` (`tower_le_ordP_seed`).
Property 1 of chapter 5 turns this into Proposition 1 (Theorem 3 of chapter 6).
The Lean name `Machine.Assumption1` is Proposition 1. -/

namespace PaLeqPrss.OneSorted

open PaLeqPrss.Machine PaLeqPrss.Cost PaLeqPrss.Tower

/-- Proposition 1 for `c_D`, with `h = V + 3` where `V` is the cap
(Theorem 3 of chapter 6). -/
theorem assumption1 (p : Presentation) :
    ∃ h, Machine.Assumption1 (Machine.initial p.program) h := by
  refine ⟨p.cap + 3, (property1 (p.cap + 3)).mpr ⟨ext_wf p, ?_⟩⟩
  calc ht (ext_wf p) (Exec.init _) ≤ semK 0 (initial p.program) := ht_le p (ext_wf p) _
    _ = sem 0 p.program.1 ⟨⟩ := rfl
    _ < tower (p.cap + 3) := sem_zero_lt_tower _
    _ ≤ ord (PaLeqPrss.PrSS.seed (p.cap + 3)) := PaLeqPrss.PrSS.tower_le_ordP_seed _

/-- Theorem 1 of chapter 3: `‖PA‖ ≤ ‖PrSS‖`, with no hypothesis. -/
theorem pa_le_prss_unconditional : ordinal ≤ PaLeqPrss.PrSS.ordinal :=
  pa_le_prss assumption1

end PaLeqPrss.OneSorted
