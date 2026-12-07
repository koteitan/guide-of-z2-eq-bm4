import PaLeqPrss.Plain
import PaLeqPrss.Height

/-! # Level semantics of programs (sections 6.2 and 6.3 of chapter 6)

For a level `k`, a value of a type of rank `< k` is read as an ordinal (a
"height"), and a value of a type of rank `≥ k` is read as a function from the
readings of its arguments to ordinals. Every semantic value carries both a
height and a function; the level decides which one a call reads.

* `sem k Q e` is the reading of the program `Q` in the semantic environment `e`.
* `valSem k v` is the reading of a value, `semK k K` the reading of a
  configuration.
* At level `0` every type is read as a function, and `semK 0` strictly
  decreases along every step of the guide (`step_lt`). -/

namespace PaLeqPrss.Cost

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Code Tag row Param args Ordinary Layout Init)

open PaLeqPrss.Machine (I Val Vals Config Step batch Unsupported)

/-! ## Semantic domains -/

/-- The semantic domain of a type of the upstream language. The first
component is the height, the second the function. -/
def SemTy : {r : Nat} → Item1IntrinsicQuantified.Ty I r → Type 1
  | _, .bot => Ordinal.{0} × Ordinal.{0}
  | _, .mem _ _ => Ordinal.{0} × PUnit.{2}
  | _, .eqv a b => Ordinal.{0} × (PLift (a ≠ b) → Ordinal.{0})
  | _, .kont a => Ordinal.{0} × (SemTy a → Ordinal.{0})
  | _, .proc a b => Ordinal.{0} × (SemTy a → Ordinal.{0} × (SemTy b → Ordinal.{0}) → Ordinal.{0})
  | _, .all s a => Ordinal.{0} × ((x : I.Carrier s) → Ordinal.{0} × (SemTy (a x) → Ordinal.{0}) → Ordinal.{0})

/-- The semantic domain of a type. -/
def Sem : Tag I → Type 1
  | .base t => SemTy t.2
  | .marker .. => Ordinal.{0} × PUnit.{2}

/-- Semantic environments. -/
def SemL : List (Tag I) → Type 1
  | [] => PUnit.{2}
  | t :: Γ => Sem t × SemL Γ

/-- The height of a semantic value. -/
def height : (t : Tag I) → Sem t → Ordinal.{0}
  | .base ⟨_, .bot⟩, x => x.1
  | .base ⟨_, .mem _ _⟩, x => x.1
  | .base ⟨_, .eqv _ _⟩, x => x.1
  | .base ⟨_, .kont _⟩, x => x.1
  | .base ⟨_, .proc _ _⟩, x => x.1
  | .base ⟨_, .all _ _⟩, x => x.1
  | .marker .., x => x.1

/-- The function of a semantic value, applied to a parameter and arguments. -/
def apply : (t : Tag I) → Sem t → (p : Param t) → SemL (args t p) → Ordinal.{0}
  | .base ⟨_, .bot⟩, x, _, _ => x.2
  | .base ⟨_, .mem _ _⟩, _, p, _ => nomatch p
  | .base ⟨_, .eqv _ _⟩, x, p, _ => x.2 p
  | .base ⟨_, .kont _⟩, x, _, e => x.2 e.1
  | .base ⟨_, .proc _ _⟩, x, _, e => x.2 e.1 e.2.1
  | .base ⟨_, .all _ _⟩, x, p, e => x.2 p e.1
  | .marker .., _, p, _ => nomatch p

/-- A semantic value from a height and a function. -/
def mk : (t : Tag I) → Ordinal.{0} → ((p : Param t) → SemL (args t p) → Ordinal.{0}) → Sem t
  | .base ⟨_, .bot⟩, h, F => (h, F () ⟨⟩)
  | .base ⟨_, .mem _ _⟩, h, _ => (h, ⟨⟩)
  | .base ⟨_, .eqv _ _⟩, h, F => (h, fun p => F p ⟨⟩)
  | .base ⟨_, .kont _⟩, h, F => (h, fun x => F () (x, ⟨⟩))
  | .base ⟨_, .proc _ _⟩, h, F => (h, fun x k => F () (x, k, ⟨⟩))
  | .base ⟨_, .all _ _⟩, h, F => (h, fun p k => F p (k, ⟨⟩))
  | .marker .., h, _ => (h, ⟨⟩)

@[simp] theorem height_mk (t : Tag I) (h : Ordinal.{0}) (F) : height t (mk t h F) = h := by
  rcases t with ⟨_, t⟩ | _ <;> [cases t; skip] <;> rfl

@[simp] theorem apply_mk (t : Tag I) (h : Ordinal.{0}) (F) (p : Param t) (e : SemL (args t p)) :
    apply t (mk t h F) p e = F p e := by
  rcases t with ⟨_, t⟩ | _
  · cases t <;> first | rfl | exact nomatch p
  · exact nomatch p

/-! ## Environments -/

namespace SemL

def get : {Γ : List (Tag I)} → SemL Γ → {t : Tag I} → Var Γ t → Sem t
  | _ :: _, e, _, ⟨0, h⟩ => by cases h; exact e.1
  | _ :: _, e, _, ⟨i+1, h⟩ => get e.2 ⟨i, h⟩
  | [], _, _, ⟨_, h⟩ => by simp at h

def pick {Γ : List (Tag I)} (e : SemL Γ) : {Δ : List (Tag I)} → Vars Γ Δ → SemL Δ
  | _, .nil => ⟨⟩
  | _, .cons x xs => (e.get x, pick e xs)

def append : {Δ Θ : List (Tag I)} → SemL Δ → SemL Θ → SemL (Δ ++ Θ)
  | [], _, _, e' => e'
  | _ :: _, _, e, e' => (e.1, append e.2 e')

/-- The largest height in an environment. -/
noncomputable def maxH : {Γ : List (Tag I)} → SemL Γ → Ordinal.{0}
  | [], _ => 0
  | t :: _, e => max (height t e.1) (maxH e.2)

end SemL

/-- The semantic value with height `0` and the constant function `0`. -/
def zero (t : Tag I) : Sem t := mk t 0 (fun _ _ => 0)

def zeros : (Γ : List (Tag I)) → SemL Γ
  | [] => ⟨⟩
  | t :: Γ => (zero t, zeros Γ)

/-- The reading of a closure whose bodies read as `F`, with captured
readings `c`. -/
noncomputable def clo (t : Tag I) {Δ : List (Tag I)}
    (F : (p : Param t) → SemL (args t p ++ Δ) → Ordinal.{0}) (c : SemL Δ) : Sem t :=
  mk t (⨆ p, F p ((zeros _).append c) + 1) (fun p a => F p (a.append c))

/-- The readings installed by an `allocBatch` command. -/
noncomputable def batchSem {V g : Nat} : {n : Nat} → {spec : Fin n → Init I} → {Γ Δ : List (Tag I)} →
    Layout I V g n spec Γ Δ →
    ((i : Fin n) → (p : Param (spec i).target) →
      SemL (args (spec i).target p ++ (spec i).caps) → Ordinal.{0}) →
    SemL Γ → SemL Δ
  | _, _, _, _, .nil, _, e => e
  | _, spec, _, _, .cons _ _ _ refs tail, F, e =>
    batchSem tail (fun i p => F i.succ p) (clo (spec 0).target (F 0) (e.pick refs), e)

/-- The reading of a token. -/
noncomputable def tokenSem (n : Nat) (Y : I.Carrier Item1IntrinsicQuantified.S) :
    Sem (PaLeqPrss.Machine.mem n Y) :=
  clo (Δ := []) (PaLeqPrss.Machine.mem n Y) (fun p => nomatch p) ⟨⟩

variable {V : Nat}

/-- The reading of a program at level `k`. -/
noncomputable def sem (k : Nat) : {Γ : List (Tag I)} → {d : Nat} → Code I V Γ d → SemL Γ → Ordinal.{0}
  | _, _, .call (t := t) _ f p xs, e =>
    (if row t < k then max (height t (e.get f)) (e.pick xs).maxH else apply t (e.get f) p (e.pick xs)) + 1
  | _, _, .alloc (t := t) _ _ _ refs body next, e =>
    sem k next (clo t (fun p => sem k (body p)) (e.pick refs), e) + 1
  | _, _, .allocBatch _ _ layout body after, e =>
    sem k after (batchSem layout (fun i p => sem k (body i p)) e) + 1
  | _, _, .fresh .., _ => 0
  | _, _, .pack .., _ => 0
  | _, _, .unpack .., _ => 0
  | _, _, .first Y branch, e => ⨆ y, sem k (branch y) (tokenSem y Y, e) + 1
  | _, _, .next (Y := Y) R x _ branch, e =>
    ⨆ y : {y // R y x}, sem k (branch y.1 y.2) (tokenSem y.1 Y, e) + 1

mutual
/-- The reading of a value at level `k`. -/
noncomputable def valSem (k : Nat) : {t : Tag I} → Val V t → Sem t
  | t, .mk _ w _ body => clo t (fun p => sem k (body p)) (valsSem k w)

noncomputable def valsSem (k : Nat) : {Δ : List (Tag I)} → Vals V Δ → SemL Δ
  | _, .nil => ⟨⟩
  | _, .cons v vs => (valSem k v, valsSem k vs)
end

/-- The reading of a configuration at level `k`. -/
noncomputable def semK (k : Nat) (K : Config V) : Ordinal.{0} := sem k K.code (valsSem k K.env)

/-! ## Readings of environments -/

theorem valsSem_get (k : Nat) : ∀ {Γ : List (Tag I)} (env : Vals V Γ) {t : Tag I} (x : Var Γ t),
    (valsSem k env).get x = valSem k (env.get x)
  | _ :: _, .cons _ _, _, ⟨0, h⟩ => by cases h; rfl
  | _ :: _, .cons _ vs, _, ⟨i+1, h⟩ => valsSem_get k vs ⟨i, h⟩
  | [], .nil, _, ⟨_, h⟩ => by simp at h

theorem valsSem_pick (k : Nat) {Γ : List (Tag I)} (env : Vals V Γ) :
    ∀ {Δ : List (Tag I)} (xs : Vars Γ Δ), valsSem k (env.pick xs) = (valsSem k env).pick xs
  | _, .nil => rfl
  | _, .cons x xs => by
    rw [Vals.pick, valsSem, SemL.pick, valsSem_get, valsSem_pick k env xs]

theorem valsSem_append (k : Nat) : ∀ {Δ Θ : List (Tag I)} (a : Vals V Δ) (b : Vals V Θ),
    valsSem k (a.append b) = (valsSem k a).append (valsSem k b)
  | _, _, .nil, _ => rfl
  | _, _, .cons v vs, b => by
    rw [Vals.append, valsSem, valsSem_append k vs b, valsSem]
    rfl

theorem valSem_apply (k : Nat) {t : Tag I} (v : Val V t) (p : Param t) (a : SemL (args t p)) :
    apply t (valSem k v) p a = sem k (v.body p) (a.append (valsSem k v.vals)) := by
  cases v with
  | mk Δ w g body =>
    simp only [valSem, clo, apply_mk]
    rfl

theorem valsSem_batch (k : Nat) {g : Nat} : ∀ {n : Nat} {spec : Fin n → Init I} {Γ Δ : List (Tag I)}
    (layout : Layout I V g n spec Γ Δ)
    (body : (i : Fin n) → (p : Param (spec i).target) →
      Code I V (args (spec i).target p ++ (spec i).caps) (spec i).grade) (env : Vals V Γ),
    valsSem k (batch layout body env) = batchSem layout (fun i p => sem k (body i p)) (valsSem k env)
  | _, _, _, _, .nil, _, _ => rfl
  | _, spec, _, _, .cons _ _ _ refs tail, body, env => by
    rw [batch, batchSem, valsSem_batch k tail]
    congr 1
    rw [valsSem, valSem, valsSem_pick]

theorem valSem_token (k : Nat) (y : Nat) (Y : I.Carrier Item1IntrinsicQuantified.S) :
    valSem k (Val.token (V := V) y Y) = tokenSem y Y := by
  simp only [Val.token, valSem, tokenSem]
  congr 1
  funext p
  exact nomatch p

/-! ## Level 0 decreases along every step -/

theorem step_lt {K K' : Config V} {a : Option Nat} (s : Step K a K') (h : ¬ Unsupported K.code) :
    semK 0 K' < semK 0 K := by
  cases s with
  | call =>
    simp only [semK, sem, Nat.not_lt_zero, if_false, valsSem_get, valSem_apply, valsSem_append,
      valsSem_pick]
    exact Order.lt_add_one_iff.mpr le_rfl
  | alloc =>
    simp only [semK, sem, valsSem, valSem, valsSem_pick]
    exact Order.lt_add_one_iff.mpr le_rfl
  | allocBatch =>
    simp only [semK, sem, valsSem_batch]
    exact Order.lt_add_one_iff.mpr le_rfl
  | first y =>
    simp only [semK, sem, valsSem, valSem_token]
    refine lt_of_lt_of_le ?_ (Ordinal.le_iSup _ y)
    exact Order.lt_add_one_iff.mpr le_rfl
  | next y legal =>
    simp only [semK, sem, valsSem, valSem_token]
    refine lt_of_lt_of_le ?_ (Ordinal.le_iSup _ ⟨y, legal⟩)
    exact Order.lt_add_one_iff.mpr le_rfl
  | stay hu => exact absurd hu h

end PaLeqPrss.Cost

namespace PaLeqPrss.Cost

open PaLeqPrss.Machine

/-- The tree of executions of `c_D` has no infinite branch. -/
theorem ext_wf (p : PaLeqPrss.OneSorted.Presentation) :
    WellFounded (Ext (initial p.program)) :=
  Subrelation.wf
    (fun {ρ' ρ} (hext : Ext _ ρ' ρ) => by
      obtain ⟨a, s, -⟩ := hext
      exact step_lt s (PaLeqPrss.OneSorted.supported p ρ.2))
    (InvImage.wf (fun ρ : Exec (initial p.program) => semK 0 ρ.1) Ordinal.lt_wf)

/-- `ht(ρ)` is at most the reading of the last configuration at level 0. -/
theorem ht_le (p : PaLeqPrss.OneSorted.Presentation) (hwf : WellFounded (Ext (initial p.program)))
    (ρ : Exec (initial p.program)) : ht hwf ρ ≤ semK 0 ρ.1 := by
  refine hwf.induction (C := fun ρ => ht hwf ρ ≤ semK 0 ρ.1) ρ (fun ρ ih => ?_)
  rw [ht_eq hwf ρ]
  apply Ordinal.iSup_le
  rintro ⟨ρ', hext⟩
  obtain ⟨a, s, -⟩ := hext
  exact Order.add_one_le_of_lt ((ih ρ' ⟨a, s, by assumption⟩).trans_lt
    (step_lt s (PaLeqPrss.OneSorted.supported p ρ.2)))

end PaLeqPrss.Cost
