import PaLeqPrss.Compile
import PaLeqPrss.PrSSOrdinal

/-! # Executions and embedding (Chapter 5)

Values, configurations and steps follow Definitions 5 and 6 of chapter 4.
The upstream type of programs also has the commands `fresh`, `pack` and
`unpack`, which the programs of the guide do not have. A configuration
whose command is one of them steps to itself. `PaLeqPrss.OneSorted.supported`
shows that no execution from `⟨c_D, []⟩` reaches such a configuration, so
these steps never occur. -/

namespace PaLeqPrss.Machine

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Code Tag row Param args Ordinary Layout Init)

open Item1IntrinsicSourceTree (SourcedWith Permits Permission)

abbrev I := fullModel

abbrev mem (n : Nat) (Y : I.Carrier Item1IntrinsicQuantified.S) : Tag I :=
  .base (Item1IntrinsicQuantified.mem n Y)

variable {V : Nat}

mutual
/-- A value `(Δ, w, g, C)` of a type (Definition 5 of chapter 4). -/
inductive Val (V : Nat) : Tag I → Type
  | mk {t : Tag I} (Δ : List (Tag I)) (w : Vals V Δ) (g : Nat)
      (body : (p : Param t) → Code I V (args t p ++ Δ) g) : Val V t

/-- A sequence of values, one for each entry of a context. -/
inductive Vals (V : Nat) : List (Tag I) → Type
  | nil : Vals V []
  | cons {t : Tag I} {Δ : List (Tag I)} (v : Val V t) (vs : Vals V Δ) : Vals V (t :: Δ)
end

namespace Val

variable {t : Tag I}

def ctx : Val V t → List (Tag I)
  | .mk Δ _ _ _ => Δ

def vals : (v : Val V t) → Vals V v.ctx
  | .mk _ w _ _ => w

def grade : Val V t → Nat
  | .mk _ _ g _ => g

def body : (v : Val V t) → (p : Param t) → Code I V (args t p ++ v.ctx) v.grade
  | .mk _ _ _ C => C

/-- The value `𝟎 = ([], [], 0, ∅)` of a type `n ∈ Y`. -/
def token (n : Nat) (Y : I.Carrier Item1IntrinsicQuantified.S) : Val V (mem n Y) :=
  .mk [] .nil 0 (fun p => nomatch p)

end Val

namespace Vals

variable {Γ : List (Tag I)}

def get : {Γ : List (Tag I)} → Vals V Γ → {t : Tag I} → Var Γ t → Val V t
  | _, .cons v _, _, ⟨0, h⟩ => by cases h; exact v
  | _, .cons _ vs, _, ⟨i+1, h⟩ => get vs ⟨i, h⟩
  | _, .nil, _, ⟨_, h⟩ => by simp at h

def pick (env : Vals V Γ) : {Δ : List (Tag I)} → Vars Γ Δ → Vals V Δ
  | _, .nil => .nil
  | _, .cons x xs => .cons (env.get x) (pick env xs)

def append : {Δ Θ : List (Tag I)} → Vals V Δ → Vals V Θ → Vals V (Δ ++ Θ)
  | _, _, .nil, ws => ws
  | _, _, .cons v vs, ws => .cons v (append vs ws)

end Vals

/-- The values that an `allocBatch` command installs, in order. -/
def batch {g : Nat} : {n : Nat} → {spec : Fin n → Init I} → {Γ Δ : List (Tag I)} →
    Layout I V g n spec Γ Δ →
    ((i : Fin n) → (p : Param (spec i).target) →
      Code I V (args (spec i).target p ++ (spec i).caps) (spec i).grade) →
    Vals V Γ → Vals V Δ
  | _, _, _, _, .nil, _, env => env
  | _, spec, _, _, .cons _ _ _ refs tail, body, env =>
    batch tail (fun i p => body i.succ p)
      (.cons (Val.mk (spec 0).caps (env.pick refs) (spec 0).grade (body 0)) env)

/-- A configuration `⟨Q, ε⟩` with its context and depth. -/
structure Config (V : Nat) where
  ctx : List (Tag I)
  depth : Nat
  code : Code I V ctx depth
  env : Vals V ctx

/-- The commands that the programs of the guide do not have. -/
def Unsupported {Γ : List (Tag I)} {d : Nat} : Code I V Γ d → Prop
  | .fresh .. | .pack .. | .unpack .. => True
  | _ => False

/-- One step (Definition 6 of chapter 4). The label is the answer of the
oracle for `first` and `next`, and `none` for the other commands. -/
inductive Step : Config V → Option Nat → Config V → Prop
  | call {Γ : List (Tag I)} {d : Nat} {t : Tag I} {fits : row t ≤ V} {f : Var Γ t} {p : Param t}
      {xs : Vars Γ (args t p)} {env : Vals V Γ} :
      Step ⟨Γ, d, .call fits f p xs, env⟩ none
        ⟨args t p ++ (env.get f).ctx, (env.get f).grade, (env.get f).body p,
          (env.pick xs).append (env.get f).vals⟩
  | alloc {Γ Δ : List (Tag I)} {t : Tag I} {d e : Nat} {grade : e ≤ d} {fits : row t ≤ V}
      {ordinary : Ordinary t} {refs : Vars Γ Δ} {body : (p : Param t) → Code I V (args t p ++ Δ) e}
      {next : Code I V (t :: Γ) d} {env : Vals V Γ} :
      Step ⟨Γ, d + 1, .alloc grade fits ordinary refs body next, env⟩ none
        ⟨t :: Γ, d, next, .cons (.mk Δ (env.pick refs) e body) env⟩
  | allocBatch {Γ Δ : List (Tag I)} {d g n : Nat} {grade : g ≤ d} {spec : Fin n → Init I}
      {layout : Layout I V g n spec Γ Δ}
      {body : (i : Fin n) → (p : Param (spec i).target) →
        Code I V (args (spec i).target p ++ (spec i).caps) (spec i).grade}
      {after : Code I V Δ g} {env : Vals V Γ} :
      Step ⟨Γ, d + 1, .allocBatch grade spec layout body after, env⟩ none
        ⟨Δ, g, after, batch layout body env⟩
  | first {Γ : List (Tag I)} {d : Nat} {Y : I.Carrier Item1IntrinsicQuantified.S}
      {branch : (y : Nat) → Code I V (mem y Y :: Γ) d} {env : Vals V Γ} (y : Nat) :
      Step ⟨Γ, d + 1, .first Y branch, env⟩ (some y) ⟨mem y Y :: Γ, d, branch y, .cons (Val.token y Y) env⟩
  | next {Γ : List (Tag I)} {d : Nat} {Y : I.Carrier Item1IntrinsicQuantified.S}
      {R : Nat → Nat → Prop} {x : Nat} {tok : Var Γ (mem x Y)}
      {branch : (y : Nat) → R y x → Code I V (mem y Y :: Γ) d} {env : Vals V Γ}
      (y : Nat) (legal : R y x) :
      Step ⟨Γ, d + 1, .next R x tok branch, env⟩ (some y)
        ⟨mem y Y :: Γ, d, branch y legal, .cons (Val.token y Y) env⟩
  | stay {K : Config V} (h : Unsupported K.code) : Step K none K

/-- Executions from a configuration (Definition 1), indexed by their last
configuration. -/
inductive Run (start : Config V) : Config V → Type
  | init : Run start start
  | step {K K' : Config V} (ρ : Run start K) (a : Option Nat) (s : Step K a K') : Run start K'

/-- `rep(ρ)`, the answers of the oracle in `ρ`. -/
def Run.rep {start : Config V} : {K : Config V} → Run start K → List Nat
  | _, .init => []
  | _, .step ρ a _ => a.toList ++ ρ.rep

open PaLeqPrss.PrSS (GenSeq Lt)

/-- The data of Proposition 1 of chapter 5: a generated sequence for each execution, below
`T_h` at the start and strictly descending along every step. -/
structure Ranking (start : Config V) (h : Nat) where
  arr : {K : Config V} → Run start K → GenSeq
  initial : Lt (arr (Run.init (start := start))) (PaLeqPrss.PrSS.seed h)
  descent : ∀ {K K' : Config V} (ρ : Run start K) (a : Option Nat) (s : Step K a K'),
    Lt (arr (ρ.step a s)) (arr ρ)

/-- Proposition 1 of chapter 5 for the executions from `start`, with the number `h`.
The Lean name keeps the earlier name "Assumption 1". -/
def Assumption1 (start : Config V) (h : Nat) : Prop := Nonempty (Ranking start h)

/-! ## Lemma 1: the numbers of tokens are past answers -/

/-- Every type `n ∈ Y` in the context has `S n`. -/
def TokensIn (S : Nat → Prop) (Γ : List (Tag I)) : Prop :=
  ∀ n Y, mem n Y ∈ Γ → S n

mutual
/-- The condition of Lemma 1 for a value and the values it captures, and
the condition that every body is a program with permission `ok`. -/
def Val.Good (S : Nat → Prop) (ok : Permission I) : {t : Tag I} → Val V t → Prop
  | _, .mk Δ w _ body => TokensIn S Δ ∧ (∀ p, SourcedWith ok (body p)) ∧ Vals.Good S ok w

def Vals.Good (S : Nat → Prop) (ok : Permission I) : {Δ : List (Tag I)} → Vals V Δ → Prop
  | _, .nil => True
  | _, .cons v vs => Val.Good S ok v ∧ Vals.Good S ok vs
end

def Config.Good (S : Nat → Prop) (ok : Permission I) (K : Config V) : Prop :=
  TokensIn S K.ctx ∧ SourcedWith ok K.code ∧ Vals.Good S ok K.env

variable {S : Nat → Prop} {ok : Permission I}

theorem Val.good_iff {t : Tag I} (v : Val V t) :
    Val.Good S ok v ↔ TokensIn S v.ctx ∧ (∀ p, SourcedWith ok (v.body p)) ∧ Vals.Good S ok v.vals := by
  cases v; rfl

theorem Var.mem {Γ : List (Tag I)} {t : Tag I} (x : Var Γ t) : t ∈ Γ :=
  List.mem_iff_getElem?.mpr ⟨x.index, x.slot⟩

theorem Vars.subset {Γ : List (Tag I)} : {Δ : List (Tag I)} → Vars Γ Δ → ∀ t ∈ Δ, t ∈ Γ
  | _, .nil, _, h => by simp at h
  | _, .cons x xs, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Var.mem x
    · exact Vars.subset xs t h

theorem TokensIn.of_vars {Γ Δ : List (Tag I)} (h : TokensIn S Γ) (xs : Vars Γ Δ) : TokensIn S Δ :=
  fun n Y hm => h n Y (Vars.subset xs _ hm)

theorem TokensIn.append {Γ Δ : List (Tag I)} (h : TokensIn S Γ) (h' : TokensIn S Δ) :
    TokensIn S (Γ ++ Δ) := by
  intro n Y hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h n Y hm
  · exact h' n Y hm

theorem not_ordinary_mem {n : Nat} {Y} : ¬ Ordinary (mem n Y) := fun h => h

theorem TokensIn.cons_ordinary {Γ : List (Tag I)} {t : Tag I} (h : TokensIn S Γ) (o : Ordinary t) :
    TokensIn S (t :: Γ) := by
  intro n Y hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact absurd o not_ordinary_mem
  · exact h n Y hm

theorem Vals.get_good : {Γ : List (Tag I)} → (env : Vals V Γ) → Vals.Good S ok env →
    {t : Tag I} → (x : Var Γ t) → Val.Good S ok (env.get x)
  | _, .cons v _, h, _, ⟨0, e⟩ => by
    cases e; exact h.1
  | _, .cons _ vs, h, _, ⟨i+1, e⟩ => Vals.get_good vs h.2 ⟨i, e⟩
  | _, .nil, _, _, ⟨_, e⟩ => by simp at e

theorem Vals.pick_good {Γ : List (Tag I)} (env : Vals V Γ) (h : Vals.Good S ok env) :
    {Δ : List (Tag I)} → (xs : Vars Γ Δ) → Vals.Good S ok (env.pick xs)
  | _, .nil => trivial
  | _, .cons x xs => ⟨Vals.get_good env h x, Vals.pick_good env h xs⟩

theorem Vals.append_good : {Δ Θ : List (Tag I)} → (vs : Vals V Δ) → (ws : Vals V Θ) →
    Vals.Good S ok vs → Vals.Good S ok ws → Vals.Good S ok (vs.append ws)
  | _, _, .nil, _, _, h => h
  | _, _, .cons _ vs, ws, h, h' => ⟨h.1, Vals.append_good vs ws h.2 h'⟩

theorem batch_good {g : Nat} : {n : Nat} → {spec : Fin n → Init I} → {Γ Δ : List (Tag I)} →
    (layout : Layout I V g n spec Γ Δ) →
    (body : (i : Fin n) → (p : Param (spec i).target) →
      Code I V (args (spec i).target p ++ (spec i).caps) (spec i).grade) →
    (∀ i p, SourcedWith ok (body i p)) →
    (env : Vals V Γ) → TokensIn S Γ → Vals.Good S ok env →
    TokensIn S Δ ∧ Vals.Good S ok (batch layout body env)
  | _, _, _, _, .nil, _, _, _, hΓ, henv => ⟨hΓ, henv⟩
  | _, _, _, _, .cons _ kind _ refs tail, body, hbody, env, hΓ, henv =>
    batch_good tail (fun i p => body i.succ p) (fun i p => hbody i.succ p) _
      (hΓ.cons_ordinary kind)
      ⟨⟨hΓ.of_vars refs, hbody 0, Vals.pick_good env henv refs⟩, henv⟩

theorem Val.token_good (n : Nat) (Y) : Val.Good S ok (Val.token (V := V) n Y) :=
  (Val.good_iff _).mpr ⟨fun _ _ h => by simp [Val.token, Val.ctx] at h, (fun p => nomatch p), trivial⟩

/-- One step keeps the condition when the answer satisfies `S`. -/
theorem Step.good {K K' : Config V} {a : Option Nat} (s : Step K a K') (hK : K.Good S ok)
    (ha : ∀ y, a = some y → S y) : K'.Good S ok := by
  obtain ⟨hΓ, hcode, henv⟩ := hK
  cases s with
  | @call Γ d t fits f p xs env =>
    have hv := (Val.good_iff (env.get f)).mp (Vals.get_good env henv f)
    exact ⟨(hΓ.of_vars xs).append hv.1, hv.2.1 p,
      Vals.append_good _ _ (Vals.pick_good env henv xs) hv.2.2⟩
  | alloc =>
    rename_i Γ Δ t d e grade fits ordinary refs body next env
    exact ⟨hΓ.cons_ordinary ordinary, hcode.2, ⟨⟨hΓ.of_vars refs, hcode.1, Vals.pick_good env henv refs⟩, henv⟩⟩
  | allocBatch =>
    rename_i Γ Δ d g n grade spec layout body after env
    have hb := batch_good layout body hcode.1 env hΓ henv
    exact ⟨hb.1, hcode.2, hb.2⟩
  | first y =>
    refine ⟨?_, hcode.2 y, Val.token_good y _, henv⟩
    intro n Y hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ha y rfl
    · exact hΓ n Y hm
  | next y legal =>
    refine ⟨?_, hcode.2 y legal, Val.token_good y _, henv⟩
    intro n Y hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ha y rfl
    · exact hΓ n Y hm
  | stay _ => exact ⟨hΓ, hcode, henv⟩

/-- Lemma 1, for every set that contains `rep(ρ)`. -/
theorem Run.good {start : Config V} (h0 : TokensIn S start.ctx ∧ SourcedWith ok start.code ∧ Vals.Good S ok start.env) :
    {K : Config V} → (ρ : Run start K) → (∀ n ∈ ρ.rep, S n) → K.Good S ok
  | _, .init, _ => h0
  | _, .step ρ a s, hS =>
    s.good (Run.good h0 ρ (fun n hn => hS n (List.mem_append_right _ hn)))
      (fun y hy => hS y (by subst hy; simp [Run.rep]))

end PaLeqPrss.Machine
