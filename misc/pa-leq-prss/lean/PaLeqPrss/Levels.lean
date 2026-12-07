import PaLeqPrss.Cost
import PaLeqPrss.Tower

/-! # Lowering the level (sections 6.4 to 6.7 of chapter 6)

* `fundR`: at a fixed level `k`, raising the heights of the arguments of
  rank `< k` by at most `δ` raises the reading by at most `δ` on the left.
* `fundS`: the reading at level `k` is at most `φ(reading at level k+1)`, where
  `φ(α) = ω^α`.
* `top_bound`: at level `V+1` every call reads heights, and the reading of a
  program of depth `d` is at most `maxH e + φ(d+1)`. -/

namespace PaLeqPrss.Cost

open Ordinal

open PaLeqPrss.Tower

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Code Tag row Param args Ordinary Layout Init)

open PaLeqPrss.Machine (I Val Vals Config Step batch Unsupported)

/-! ## Ranks of arguments -/

theorem row_args_lt : ∀ (t : Tag I) (p : Param t) (u : Tag I), u ∈ args t p → row u < row t
  | .base ⟨_, .bot⟩, _, u, h => by simp [args, Item1IntrinsicQuantified.args] at h
  | .base ⟨_, .mem _ _⟩, p, _, _ => nomatch p
  | .base ⟨_, .eqv _ _⟩, _, u, h => by simp [args, Item1IntrinsicQuantified.args] at h
  | .base ⟨_, .kont _⟩, _, u, h => by
    simp only [args, Item1IntrinsicQuantified.args, List.map_cons, List.map_nil,
      List.mem_singleton] at h
    subst h
    simp [row]
  | .base ⟨_, .proc _ _⟩, _, u, h => by
    simp only [args, Item1IntrinsicQuantified.args, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [row]
  | .base ⟨_, .all _ _⟩, _, u, h => by
    simp only [args, Item1IntrinsicQuantified.args, List.map_cons, List.map_nil,
      List.mem_singleton] at h
    subst h
    simp [row]
  | .marker .., p, _, _ => nomatch p

/-! ## Ordinal facts -/

theorem iSup_add_le {ι : Type} (δ : Ordinal.{0}) {A B : ι → Ordinal.{0}} (h : ∀ y, A y ≤ δ + B y) :
    ⨆ y, (A y + 1) ≤ δ + ⨆ y, (B y + 1) :=
  Ordinal.iSup_le fun y => (add_le_add (h y) le_rfl).trans (by
    rw [add_assoc]
    exact add_le_add le_rfl (Ordinal.le_iSup (fun y => B y + 1) y))

theorem iSup_le_phi {ι : Type} {A B : ι → Ordinal.{0}} (h : ∀ y, A y ≤ phi (B y)) :
    ⨆ y, (A y + 1) ≤ phi (⨆ y, (B y + 1)) :=
  Ordinal.iSup_le fun y => (add_one_le_phi (h y)).trans
    (phi_mono (Ordinal.le_iSup (fun y => B y + 1) y))

/-! ## Heights of environments -/

namespace SemL

theorem height_get_le : ∀ {Γ : List (Tag I)} (e : SemL Γ) {t : Tag I} (x : Var Γ t),
    height t (e.get x) ≤ e.maxH
  | _ :: _, _, _, ⟨0, h⟩ => by cases h; exact le_max_left _ _
  | _ :: _, e, _, ⟨i+1, h⟩ => (height_get_le e.2 ⟨i, h⟩).trans (le_max_right _ _)
  | [], _, _, ⟨_, h⟩ => by simp at h

theorem maxH_pick_le {Γ : List (Tag I)} (e : SemL Γ) :
    ∀ {Δ : List (Tag I)} (xs : Vars Γ Δ), (e.pick xs).maxH ≤ e.maxH
  | _, .nil => zero_le ..
  | _, .cons x xs => max_le (height_get_le e x) (maxH_pick_le e xs)

theorem maxH_append : ∀ {Δ Θ : List (Tag I)} (a : SemL Δ) (b : SemL Θ),
    (a.append b).maxH = max a.maxH b.maxH
  | [], _, _, b => by simp [append, maxH]
  | t :: _, _, a, b => by
    change max (height t a.1) (SemL.maxH (a.2.append b)) = max (max (height t a.1) a.2.maxH) b.maxH
    rw [maxH_append a.2 b, max_assoc]

end SemL

@[simp] theorem height_zero (t : Tag I) : height t (zero t) = 0 := height_mk ..

@[simp] theorem apply_zero (t : Tag I) (p : Param t) (a : SemL (args t p)) :
    apply t (zero t) p a = 0 := apply_mk ..

theorem maxH_zeros : ∀ Γ : List (Tag I), (zeros Γ).maxH = 0
  | [] => rfl
  | t :: Γ => by simp only [zeros, SemL.maxH, height_zero, maxH_zeros Γ, max_self]

/-! ## Relations on environments -/

/-- A relation on semantic values, lifted pointwise to environments. -/
def LiftL (P : (t : Tag I) → Sem t → Sem t → Prop) : (Γ : List (Tag I)) → SemL Γ → SemL Γ → Prop
  | [], _, _ => True
  | t :: Γ, a, a' => P t a.1 a'.1 ∧ LiftL P Γ a.2 a'.2

namespace LiftL

variable {P : (t : Tag I) → Sem t → Sem t → Prop}

theorem get : ∀ {Γ : List (Tag I)} {e e' : SemL Γ} {t : Tag I} (x : Var Γ t),
    LiftL P Γ e e' → P t (e.get x) (e'.get x)
  | _ :: _, _, _, _, ⟨0, h⟩, H => by cases h; exact H.1
  | _ :: _, _, _, _, ⟨i+1, h⟩, H => get ⟨i, h⟩ H.2
  | [], _, _, _, ⟨_, h⟩, _ => by simp at h

theorem pick {Γ : List (Tag I)} {e e' : SemL Γ} (H : LiftL P Γ e e') :
    ∀ {Δ : List (Tag I)} (xs : Vars Γ Δ), LiftL P Δ (e.pick xs) (e'.pick xs)
  | _, .nil => trivial
  | _, .cons x xs => ⟨get x H, pick H xs⟩

theorem append : ∀ {Δ Θ : List (Tag I)} {a a' : SemL Δ} {b b' : SemL Θ},
    LiftL P Δ a a' → LiftL P Θ b b' → LiftL P (Δ ++ Θ) (a.append b) (a'.append b')
  | [], _, _, _, _, _, _, hb => hb
  | _ :: _, _, _, _, _, _, ha, hb => ⟨ha.1, append ha.2 hb⟩

theorem mono {Q : (t : Tag I) → Sem t → Sem t → Prop} (hPQ : ∀ t x x', P t x x' → Q t x x') :
    ∀ {Γ : List (Tag I)} {a a' : SemL Γ}, LiftL P Γ a a' → LiftL Q Γ a a'
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨hPQ _ _ _ h.1, mono hPQ h.2⟩

theorem maxH_le {g : Ordinal.{0} → Ordinal.{0}} (hg : Monotone g) :
    ∀ {Γ : List (Tag I)} {a a' : SemL Γ}, LiftL P Γ a a' →
      (∀ u ∈ Γ, ∀ x x', P u x x' → height u x ≤ g (height u x')) → a.maxH ≤ g a'.maxH
  | [], _, _, _, _ => zero_le ..
  | t :: _, _, _, h, hP =>
    max_le ((hP t List.mem_cons_self _ _ h.1).trans (hg (le_max_left _ _)))
      ((maxH_le hg h.2 (fun u hu => hP u (List.mem_cons_of_mem _ hu))).trans
        (hg (le_max_right _ _)))

theorem congr_rel {Q : (t : Tag I) → Sem t → Sem t → Prop} :
    ∀ (Γ : List (Tag I)), (∀ u ∈ Γ, P u = Q u) → LiftL P Γ = LiftL Q Γ
  | [], _ => rfl
  | t :: Γ, h => by
    funext a a'
    simp only [LiftL, h t List.mem_cons_self,
      congr_rel Γ (fun u hu => h u (List.mem_cons_of_mem _ hu))]

end LiftL

/-! ## Relations defined by the rank of the type -/

/-- One clause of a relation: it may use the relation on the arguments. -/
abbrev Clause := (t : Tag I) → Sem t → Sem t →
  ((p : Param t) → SemL (args t p) → SemL (args t p) → Prop) → Prop

def Fuel (C : Clause) : Nat → (t : Tag I) → Sem t → Sem t → Prop
  | 0, _, _, _ => True
  | n+1, t, x, x' => C t x x' (fun p => LiftL (Fuel C n) (args t p))

/-- The relation with clause `C`, defined by recursion on the rank. -/
def Rel (C : Clause) (t : Tag I) : Sem t → Sem t → Prop := Fuel C (row t + 1) t

theorem fuel_eq (C : Clause) : ∀ n (u : Tag I), row u < n → Fuel C n u = Fuel C (row u + 1) u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu
    cases n with
    | zero => omega
    | succ m =>
      funext x x'
      simp only [Fuel]
      congr 1
      funext p
      apply LiftL.congr_rel
      intro v hv
      have hv' := row_args_lt u p v hv
      rw [ih m (by omega) v (by omega), ih (row u) (by omega) v hv']

theorem rel_iff (C : Clause) (t : Tag I) (x x' : Sem t) :
    Rel C t x x' ↔ C t x x' (fun p => LiftL (Rel C) (args t p)) := by
  have : (fun p => LiftL (Fuel C (row t)) (args t p)) = (fun p => LiftL (Rel C) (args t p)) := by
    funext p
    apply LiftL.congr_rel
    intro v hv
    exact fuel_eq C (row t) v (row_args_lt t p v hv)
  show Fuel C (row t + 1) t x x' ↔ _
  rw [Fuel, this]

/-! ## Shifting the heights at one level -/

def CR (k : Nat) (δ : Ordinal.{0}) : Clause := fun t x x' A =>
  (row t < k → height t x ≤ δ + height t x') ∧
  (k ≤ row t → ∀ p a a', A p a a' → apply t x p a ≤ δ + apply t x' p a')

/-- `R k δ t x x'`: `x` exceeds `x'` by at most `δ` at level `k`. -/
abbrev R (k : Nat) (δ : Ordinal.{0}) := Rel (CR k δ)

theorem R_iff {k : Nat} {δ : Ordinal.{0}} {t : Tag I} {x x' : Sem t} :
    R k δ t x x' ↔ (row t < k → height t x ≤ δ + height t x') ∧
      (k ≤ row t → ∀ p a a', LiftL (R k δ) (args t p) a a' → apply t x p a ≤ δ + apply t x' p a') :=
  rel_iff _ _ _ _

/-- A value is good at level `k` when it is related to itself for every `δ`. -/
def Good (k : Nat) (t : Tag I) (x : Sem t) : Prop := ∀ δ, R k δ t x x

def GoodL (k : Nat) (Γ : List (Tag I)) (e : SemL Γ) : Prop := LiftL (fun t x _ => Good k t x) Γ e e

theorem GoodL.lift {k : Nat} : ∀ {Γ : List (Tag I)} {e : SemL Γ}, GoodL k Γ e →
    ∀ δ : Ordinal.{0}, LiftL (R k δ) Γ e e
  | [], _, _, _ => trivial
  | _ :: _, _, h, δ => ⟨h.1 δ, GoodL.lift h.2 δ⟩

theorem R_zero (k : Nat) (δ : Ordinal.{0}) (t : Tag I) : R k δ t (zero t) (zero t) := by
  rw [R_iff]
  exact ⟨fun _ => by simp, fun _ _ _ _ _ => by simp⟩

theorem zeros_R (k : Nat) (δ : Ordinal.{0}) : ∀ Γ : List (Tag I), LiftL (R k δ) Γ (zeros Γ) (zeros Γ)
  | [] => trivial
  | t :: Γ => ⟨R_zero k δ t, zeros_R k δ Γ⟩

theorem R_clo (k : Nat) (δ : Ordinal.{0}) (t : Tag I) {Δ : List (Tag I)}
    (F F' : (p : Param t) → SemL (args t p ++ Δ) → Ordinal.{0}) (c c' : SemL Δ)
    (hF : ∀ p a a', LiftL (R k δ) (args t p) a a' → F p (a.append c) ≤ δ + F' p (a'.append c')) :
    R k δ t (clo t F c) (clo t F' c') := by
  have hz := zeros_R k δ
  rw [R_iff]
  refine ⟨fun _ => ?_, fun _ p a a' h => ?_⟩
  · simp only [clo, height_mk]
    exact iSup_add_le δ (fun p => hF p _ _ (hz _))
  · simp only [clo, apply_mk]
    exact hF p a a' h

theorem R_zeros_of (k : Nat) : ∀ (Γ : List (Tag I)) (a : SemL Γ), (∀ u ∈ Γ, row u < k) →
    ∀ δ, a.maxH ≤ δ → LiftL (R k δ) Γ a (zeros Γ)
  | [], _, _, _, _ => trivial
  | t :: Γ, a, hrow, δ, hδ => by
    refine ⟨?_, R_zeros_of k Γ a.2 (fun u hu => hrow u (List.mem_cons_of_mem _ hu)) δ
      ((le_max_right _ _).trans hδ)⟩
    change R k δ t a.1 (zero t)
    rw [R_iff]
    refine ⟨fun _ => ?_, fun h => absurd (hrow t List.mem_cons_self) (Nat.not_lt.mpr h)⟩
    rw [height_zero, add_zero]
    exact (le_max_left _ _).trans hδ

variable {V : Nat}

theorem batch_lift (T : (t : Tag I) → Sem t → Sem t → Prop) {g : Nat} :
    ∀ {n : Nat} {spec : Fin n → Init I} {Γ Δ : List (Tag I)} (layout : Layout I V g n spec Γ Δ)
      (F F' : (i : Fin n) → (p : Param (spec i).target) →
        SemL (args (spec i).target p ++ (spec i).caps) → Ordinal.{0}),
      (∀ i c c', LiftL T (spec i).caps c c' →
        T (spec i).target (clo _ (F i) c) (clo _ (F' i) c')) →
      ∀ e e', LiftL T Γ e e' → LiftL T Δ (batchSem layout F e) (batchSem layout F' e')
  | _, _, _, _, .nil, _, _, _, _, _, h => h
  | _, _, _, _, .cons _ _ _ refs tail, F, F', hF, e, e', h => by
    rw [batchSem, batchSem]
    exact batch_lift T tail _ _ (fun i => hF i.succ) _ _ ⟨hF 0 _ _ (h.pick refs), h⟩

/-- The fundamental property of `R` (Lemma 2 of chapter 6). -/
theorem fundR (k : Nat) (δ : Ordinal.{0}) {Γ : List (Tag I)} {d : Nat} (Q : Code I V Γ d) :
    ∀ e e' : SemL Γ, LiftL (R k δ) Γ e e' → sem k Q e ≤ δ + sem k Q e' := by
  induction Q with
  | call fits f p xs =>
    intro e e' h
    have hf := R_iff.mp (h.get f)
    simp only [sem]
    split
    · next hlt =>
      rw [← add_assoc]
      refine add_le_add ?_ le_rfl
      refine max_le ((hf.1 hlt).trans (add_le_add le_rfl (le_max_left _ _)))
        (((h.pick xs).maxH_le (fun _ _ hab => add_le_add le_rfl hab) ?_).trans
          (add_le_add le_rfl (le_max_right _ _)))
      intro u hu x x' hx
      exact (R_iff.mp hx).1 ((row_args_lt _ p u hu).trans hlt)
    · next hlt =>
      rw [← add_assoc]
      exact add_le_add (hf.2 (Nat.not_lt.mp hlt) p _ _ (h.pick xs)) le_rfl
  | alloc grade fits ordinary refs body next ihb ihn =>
    intro e e' h
    simp only [sem]
    rw [← add_assoc]
    refine add_le_add (ihn _ _ ⟨?_, h⟩) le_rfl
    exact R_clo k δ _ _ _ _ _ (fun p a a' ha => ihb p _ _ (ha.append (h.pick refs)))
  | allocBatch grade spec layout body after ihb iha =>
    intro e e' h
    simp only [sem]
    rw [← add_assoc]
    refine add_le_add (iha _ _ ?_) le_rfl
    exact batch_lift (R k δ) layout _ _
      (fun i c c' hc => R_clo k δ _ _ _ _ _ (fun p a a' ha => ihb i p _ _ (ha.append hc))) e e' h
  | fresh => intro _ _ _; exact zero_le ..
  | pack => intro _ _ _; exact zero_le ..
  | unpack => intro _ _ _; exact zero_le ..
  | first Y branch ih =>
    intro e e' h
    simp only [sem]
    refine iSup_add_le δ (fun y => ih y _ _ ⟨?_, h⟩)
    exact R_clo k δ _ _ _ _ _ (fun p => nomatch p)
  | next R x tok branch ih =>
    intro e e' h
    simp only [sem]
    refine iSup_add_le δ (fun y => ih y.1 y.2 _ _ ⟨?_, h⟩)
    exact R_clo k δ _ _ _ _ _ (fun p => nomatch p)

theorem good_clo (k : Nat) (t : Tag I) {Δ : List (Tag I)}
    (F : (p : Param t) → SemL (args t p ++ Δ) → Ordinal.{0}) (c : SemL Δ)
    (hF : ∀ δ p a a', LiftL (R k δ) (args t p) a a' → F p (a.append c) ≤ δ + F p (a'.append c)) :
    Good k t (clo t F c) :=
  fun δ => R_clo k δ t F F c c (hF δ)

theorem good_sem_clo (k : Nat) (t : Tag I) {Δ : List (Tag I)} {g : Nat}
    (body : (p : Param t) → Code I V (args t p ++ Δ) g) (c : SemL Δ) (hc : GoodL k Δ c) :
    Good k t (clo t (fun p => sem k (body p)) c) :=
  good_clo k t _ c (fun δ p _ _ ha => fundR k δ (body p) _ _ (ha.append (hc.lift δ)))

/-- Substitution (Lemma 3 of chapter 6): arguments of rank `< k` add at most
their largest height on the left. -/
theorem subst_le (k : Nat) {Θ Δ : List (Tag I)} {g : Nat} (Q : Code I V (Θ ++ Δ) g)
    (a : SemL Θ) (hrow : ∀ u ∈ Θ, row u < k) (c : SemL Δ) (hc : GoodL k Δ c) :
    sem k Q (a.append c) ≤ a.maxH + sem k Q ((zeros Θ).append c) :=
  fundR k a.maxH Q _ _ ((R_zeros_of k Θ a hrow _ le_rfl).append (hc.lift _))

/-! ## Lowering the level by one -/

def CS (k : Nat) : Clause := fun t x x' A =>
  (row t < k → height t x ≤ phi (height t x')) ∧
  (row t = k → ∀ p a a', A p a a' → GoodL k (args t p) a →
    apply t x p a + 1 ≤ phi (max (height t x') (SemL.maxH a') + 1)) ∧
  (k < row t → ∀ p a a', A p a a' → GoodL k (args t p) a → apply t x p a ≤ phi (apply t x' p a'))

/-- `S k t x x'`: the reading `x` at level `k` is bounded by the reading `x'`
at level `k+1`. -/
abbrev S (k : Nat) := Rel (CS k)

theorem S_iff {k : Nat} {t : Tag I} {x x' : Sem t} :
    S k t x x' ↔ (row t < k → height t x ≤ phi (height t x')) ∧
      (row t = k → ∀ p a a', LiftL (S k) (args t p) a a' → GoodL k (args t p) a →
        apply t x p a + 1 ≤ phi (max (height t x') (SemL.maxH a') + 1)) ∧
      (k < row t → ∀ p a a', LiftL (S k) (args t p) a a' → GoodL k (args t p) a →
        apply t x p a ≤ phi (apply t x' p a')) :=
  rel_iff _ _ _ _

/-- The invariant of environments in the lowering lemma. -/
def ST (k : Nat) (t : Tag I) (x x' : Sem t) : Prop := S k t x x' ∧ Good k t x

theorem LiftL.S_of_ST {k : Nat} {Γ : List (Tag I)} {e e' : SemL Γ} (h : LiftL (ST k) Γ e e') :
    LiftL (S k) Γ e e' :=
  LiftL.mono (fun _ _ _ hx => hx.1) h

theorem LiftL.good_of_ST {k : Nat} : ∀ {Γ : List (Tag I)} {e e' : SemL Γ},
    LiftL (ST k) Γ e e' → GoodL k Γ e
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1.2, LiftL.good_of_ST h.2⟩

theorem LiftL.ST_of {k : Nat} : ∀ {Γ : List (Tag I)} {e e' : SemL Γ},
    LiftL (S k) Γ e e' → GoodL k Γ e → LiftL (ST k) Γ e e'
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, hg => ⟨⟨h.1, hg.1⟩, LiftL.ST_of h.2 hg.2⟩

theorem S_zero (k : Nat) (t : Tag I) : S k t (zero t) (zero t) := by
  rw [S_iff]
  refine ⟨fun _ => ?_, fun _ p _ _ _ _ => ?_, fun _ p _ _ _ _ => ?_⟩
  · simp
  · rw [apply_zero, zero_add]
    exact one_le_phi _
  · simp

theorem zeros_S (k : Nat) : ∀ Γ : List (Tag I), LiftL (S k) Γ (zeros Γ) (zeros Γ)
  | [] => trivial
  | t :: Γ => ⟨S_zero k t, zeros_S k Γ⟩

theorem zeros_good (k : Nat) : ∀ Γ : List (Tag I), GoodL k Γ (zeros Γ)
  | [] => trivial
  | t :: Γ => ⟨fun δ => R_zero k δ t, zeros_good k Γ⟩

theorem S_clo (k : Nat) (t : Tag I) {Δ : List (Tag I)}
    (F F' : (p : Param t) → SemL (args t p ++ Δ) → Ordinal.{0}) (c c' : SemL Δ)
    (hF : ∀ p a a', LiftL (S k) (args t p) a a' → GoodL k (args t p) a →
      F p (a.append c) ≤ phi (F' p (a'.append c')))
    (hsub : row t = k → ∀ p (a : SemL (args t p)),
      F p (a.append c) ≤ a.maxH + F p ((zeros _).append c)) :
    S k t (clo t F c) (clo t F' c') := by
  rw [S_iff]
  refine ⟨fun _ => ?_, fun hk p a a' ha hg => ?_, fun _ p a a' ha hg => ?_⟩
  · simp only [clo, height_mk]
    exact iSup_le_phi (fun p => hF p _ _ (zeros_S k _) (zeros_good k _))
  · simp only [clo, height_mk, apply_mk]
    set M := max (⨆ p, (F' p ((zeros _).append c') + 1)) a'.maxH
    have hm : F' p ((zeros _).append c') ≤ M := by
      exact (Order.lt_add_one_iff.mpr le_rfl).le.trans
        ((Ordinal.le_iSup (fun p => F' p ((zeros _).append c') + 1) p).trans (le_max_left _ _))
    have h1 : a.maxH ≤ phi M := by
      refine (ha.maxH_le (fun _ _ h => phi_mono h) ?_).trans (phi_mono (le_max_right _ _))
      intro u hu x x' hx
      exact (S_iff.mp hx).1 (hk ▸ row_args_lt t p u hu)
    have h2 : F p ((zeros _).append c) ≤ phi M :=
      (hF p _ _ (zeros_S k _) (zeros_good k _)).trans (phi_mono hm)
    exact (add_le_add (hsub hk p a) le_rfl).trans (add_add_one_le_phi h1 h2)
  · simp only [clo, apply_mk]
    exact hF p a a' ha hg

/-- The lowering lemma (Lemma 4 of chapter 6). -/
theorem fundS (k : Nat) {Γ : List (Tag I)} {d : Nat} (Q : Code I V Γ d) :
    ∀ e e' : SemL Γ, LiftL (ST k) Γ e e' → sem k Q e ≤ phi (sem (k + 1) Q e') := by
  induction Q with
  | call fits f p xs =>
    intro e e' h
    have hf := S_iff.mp (h.get f).1
    have hS := (h.pick xs).S_of_ST
    have hG := (h.pick xs).good_of_ST
    simp only [sem]
    rcases lt_trichotomy (row _) k with hlt | heq | hgt
    · rw [if_pos hlt, if_pos (hlt.trans (Nat.lt_succ_self k))]
      refine add_one_le_phi (max_le ((hf.1 hlt).trans ?_) ?_)
      · exact phi_mono (le_max_left _ _)
      · refine (hS.maxH_le (fun _ _ h => phi_mono h) ?_).trans (phi_mono (le_max_right _ _))
        intro u hu x x' hx
        exact (S_iff.mp hx).1 ((row_args_lt _ p u hu).trans hlt)
    · rw [if_neg (by omega), if_pos (by omega)]
      exact hf.2.1 heq p _ _ hS hG
    · rw [if_neg (by omega), if_neg (by omega)]
      exact add_one_le_phi (hf.2.2 hgt p _ _ hS hG)
  | alloc grade fits ordinary refs body next ihb ihn =>
    intro e e' h
    simp only [sem]
    refine add_one_le_phi (ihn _ _ ⟨⟨?_, ?_⟩, h⟩)
    · refine S_clo k _ _ _ _ _ (fun p a a' ha hg => ihb p _ _ ?_) (fun hk p a => ?_)
      · exact (LiftL.ST_of ha hg).append (h.pick refs)
      · exact subst_le k (body p) a (fun u hu => hk ▸ row_args_lt _ p u hu) _
          (h.pick refs).good_of_ST
    · exact good_sem_clo k _ body _ (h.pick refs).good_of_ST
  | allocBatch grade spec layout body after ihb iha =>
    intro e e' h
    simp only [sem]
    refine add_one_le_phi (iha _ _ ?_)
    refine batch_lift (ST k) layout _ _ (fun i c c' hc => ⟨?_, ?_⟩) e e' h
    · refine S_clo k _ _ _ _ _ (fun p a a' ha hg => ihb i p _ _ ?_) (fun hk p a => ?_)
      · exact (LiftL.ST_of ha hg).append hc
      · exact subst_le k (body i p) a (fun u hu => hk ▸ row_args_lt _ p u hu) _ hc.good_of_ST
    · exact good_sem_clo k _ (body i) _ hc.good_of_ST
  | fresh => intro _ _ _; exact zero_le ..
  | pack => intro _ _ _; exact zero_le ..
  | unpack => intro _ _ _; exact zero_le ..
  | first Y branch ih =>
    intro e e' h
    simp only [sem]
    refine iSup_le_phi (fun y => ih y _ _ ⟨⟨?_, ?_⟩, h⟩)
    · exact S_clo k _ _ _ _ _ (fun p => nomatch p) (fun _ p => nomatch p)
    · exact good_clo k _ _ _ (fun _ p => nomatch p)
  | next R x tok branch ih =>
    intro e e' h
    simp only [sem]
    refine iSup_le_phi (fun y => ih y.1 y.2 _ _ ⟨⟨?_, ?_⟩, h⟩)
    · exact S_clo k _ _ _ _ _ (fun p => nomatch p) (fun _ p => nomatch p)
    · exact good_clo k _ _ _ (fun _ p => nomatch p)

/-! ## The top level `V+1` -/

/-- `B(d) = φ(d+1)`. -/
noncomputable def B (d : Nat) : Ordinal.{0} := phi ((d : Ordinal.{0}) + 1)

theorem one_le_B (d : Nat) : 1 ≤ B d := one_le_phi _

theorem B_mono {d d' : Nat} (h : d ≤ d') : B d ≤ B d' :=
  phi_mono (add_le_add (Nat.cast_le.mpr h) le_rfl)

theorem le_B_succ {d : Nat} {x : Ordinal.{0}} (h : x < B d * ω) : x ≤ B (d + 1) := by
  rw [B, Nat.cast_succ]
  exact lt_phi_succ_of h

theorem B_lt (d : Nat) : B d < B d * ω := self_lt_mul_omega (phi_pos _)

theorem one_lt_B (d : Nat) : (1 : Ordinal.{0}) < B d * ω := (one_le_B d).trans_lt (B_lt d)

theorem height_clo_le (t : Tag I) {Δ : List (Tag I)}
    (F : (p : Param t) → SemL (args t p ++ Δ) → Ordinal.{0}) (c : SemL Δ) (β : Ordinal.{0})
    (hF : ∀ p, F p ((zeros _).append c) ≤ c.maxH + β) :
    height t (clo t F c) ≤ c.maxH + (β + 1) := by
  simp only [clo, height_mk]
  refine Ordinal.iSup_le fun p => ?_
  rw [← add_assoc]
  exact add_le_add (hF p) le_rfl

theorem height_tokenSem (y : Nat) (Y : I.Carrier Item1IntrinsicQuantified.S) :
    height _ (tokenSem y Y) = 0 := by
  refine le_antisymm ?_ (zero_le ..)
  simp only [tokenSem, clo, height_mk]
  exact Ordinal.iSup_le fun p => nomatch p

theorem maxH_batch_le {g : Nat} :
    ∀ {n : Nat} {spec : Fin n → Init I} {Γ Δ : List (Tag I)} (layout : Layout I V g n spec Γ Δ)
      (F : (i : Fin n) → (p : Param (spec i).target) →
        SemL (args (spec i).target p ++ (spec i).caps) → Ordinal.{0}),
      (∀ i p c, F i p ((zeros _).append c) ≤ c.maxH + B (spec i).grade) →
      ∀ e, (batchSem layout F e).maxH ≤ e.maxH + (B g + 1) * (n : Ordinal.{0})
  | _, _, _, _, .nil, _, _, e => by simp [batchSem]
  | n + 1, spec, _, _, .cons _ _ paid refs tail, F, hF, e => by
    rw [batchSem]
    refine (maxH_batch_le tail _ (fun i => hF i.succ) _).trans ?_
    have hx : height _ (clo (spec 0).target (F 0) (e.pick refs)) ≤ e.maxH + (B g + 1) := by
      refine (height_clo_le _ _ _ (B g) (fun p => (hF 0 p _).trans
        (add_le_add le_rfl (B_mono paid)))).trans ?_
      exact add_le_add (SemL.maxH_pick_le e refs) le_rfl
    have hm : SemL.maxH (Γ := (spec 0).target :: _) (clo (spec 0).target (F 0) (e.pick refs), e)
        ≤ e.maxH + (B g + 1) :=
      max_le hx le_self_add
    refine (add_le_add hm le_rfl).trans (le_of_eq ?_)
    rw [add_assoc, ← mul_one_add (B g + 1)]
    congr 2
    exact_mod_cast Nat.add_comm 1 n

/-- The bound at the top level (Lemma 5 of chapter 6). -/
theorem top_bound {Γ : List (Tag I)} {d : Nat} (Q : Code I V Γ d) :
    ∀ e : SemL Γ, sem (V + 1) Q e ≤ e.maxH + B d := by
  induction Q with
  | call fits f p xs =>
    intro e
    simp only [sem]
    rw [if_pos (Nat.lt_succ_of_le fits)]
    exact add_le_add (max_le (SemL.height_get_le e f) (SemL.maxH_pick_le e xs)) (one_le_B _)
  | @alloc Γ Δ t d e' grade fits ordinary refs body next ihb ihn =>
    intro e
    simp only [sem]
    have hx : height t (clo t (fun p => sem (V + 1) (body p)) (e.pick refs)) ≤ e.maxH + (B d + 1) := by
      refine (height_clo_le _ _ _ (B d) (fun p => ?_)).trans
        (add_le_add (SemL.maxH_pick_le e refs) le_rfl)
      refine (ihb p _).trans (add_le_add (le_of_eq ?_) (B_mono grade))
      rw [SemL.maxH_append, maxH_zeros, max_eq_right (zero_le ..)]
    have hm : SemL.maxH (Γ := t :: Γ) (clo t (fun p => sem (V + 1) (body p)) (e.pick refs), e)
        ≤ e.maxH + (B d + 1) :=
      max_le hx le_self_add
    refine (add_le_add ((ihn _).trans (add_le_add hm le_rfl)) le_rfl).trans ?_
    rw [add_assoc, add_assoc]
    refine add_le_add le_rfl (le_B_succ ?_)
    rw [← add_assoc]
    exact add_lt_mul_omega (add_lt_mul_omega (add_lt_mul_omega (B_lt d) (one_lt_B d)) (B_lt d))
      (one_lt_B d)
  | @allocBatch Γ Δ d g n grade spec layout body after ihb iha =>
    intro e
    simp only [sem]
    have hb := maxH_batch_le layout (fun i p => sem (V + 1) (body i p)) (fun i p c => by
      refine (ihb i p _).trans (le_of_eq ?_)
      rw [SemL.maxH_append, maxH_zeros, max_eq_right (zero_le ..)]) e
    refine (add_le_add ((iha _).trans (add_le_add hb (B_mono grade))) le_rfl).trans ?_
    rw [add_assoc, add_assoc]
    refine add_le_add le_rfl (le_B_succ ?_)
    rw [← add_assoc]
    refine add_lt_mul_omega (add_lt_mul_omega ?_ (B_lt d)) (one_lt_B d)
    exact mul_nat_lt_mul_omega (add_lt_mul_omega ((B_mono grade).trans_lt (B_lt d))
      (one_lt_B d)) n
  | fresh => intro _; exact zero_le ..
  | pack => intro _; exact zero_le ..
  | unpack => intro _; exact zero_le ..
  | @first Γ d Y branch ih =>
    intro e
    simp only [sem]
    refine Ordinal.iSup_le fun y => ?_
    have h1 : sem (V + 1) (branch y) (tokenSem y Y, e) ≤ e.maxH + B d := by
      refine (ih y _).trans (le_of_eq ?_)
      show max (height _ (tokenSem y Y)) e.maxH + B d = e.maxH + B d
      rw [height_tokenSem, max_eq_right (zero_le ..)]
    refine (add_le_add h1 le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (le_B_succ (add_lt_mul_omega (B_lt d) (one_lt_B d)))
  | @next Γ d Y R x tok branch ih =>
    intro e
    simp only [sem]
    refine Ordinal.iSup_le fun y => ?_
    have h1 : sem (V + 1) (branch y.1 y.2) (tokenSem y.1 Y, e) ≤ e.maxH + B d := by
      refine (ih y.1 y.2 _).trans (le_of_eq ?_)
      show max (height _ (tokenSem y.1 Y)) e.maxH + B d = e.maxH + B d
      rw [height_tokenSem, max_eq_right (zero_le ..)]
    refine (add_le_add h1 le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (le_B_succ (add_lt_mul_omega (B_lt d) (one_lt_B d)))

/-! ## From the top level down to level 0 -/

theorem chain {d : Nat} (Q : Code I V [] d) :
    ∀ n, n ≤ V + 1 → sem (V + 1 - n) Q ⟨⟩ ≤ phi^[n] (sem (V + 1) Q ⟨⟩)
  | 0, _ => le_rfl
  | n + 1, h => by
    have hk : V + 1 - (n + 1) + 1 = V + 1 - n := by omega
    have hS := fundS (V + 1 - (n + 1)) Q ⟨⟩ ⟨⟩ trivial
    rw [hk] at hS
    rw [Function.iterate_succ_apply']
    exact hS.trans (phi_mono (chain Q n (by omega)))

/-- The reading of a program of depth `V+1` at level 0 is below `τ(V+3)`. -/
theorem sem_zero_lt_tower (Q : Code I V [] (V + 1)) : sem 0 Q ⟨⟩ < tower (V + 3) := by
  have h1 : sem 0 Q ⟨⟩ ≤ phi^[V + 1] (sem (V + 1) Q ⟨⟩) := by
    simpa using chain Q (V + 1) le_rfl
  have h2 : sem (V + 1) Q ⟨⟩ ≤ phi (((V + 1 : Nat) : Ordinal.{0}) + 1) := by
    simpa [SemL.maxH, B] using top_bound Q ⟨⟩
  have hx : ((V + 1 : Nat) : Ordinal.{0}) + 1 < ω := by
    rw [← Nat.cast_succ]
    exact natCast_lt_omega0 _
  exact (h1.trans (phi_mono.iterate (V + 1) h2)).trans_lt (iterate_phi_lt_tower hx (V + 1))

end PaLeqPrss.Cost
