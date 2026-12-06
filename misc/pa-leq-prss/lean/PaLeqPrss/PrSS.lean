import Z2BM4.Source.Foundation.BMS.SeedExpansion
import Z2BM4.Source.Foundation.BMS.WellFoundedness

/-! # The primitive sequence system PrSS

Chapter 1 of the guide. A sequence is a finite list of natural numbers.
The expansion `A[n]` repeats the bad part `n+1` times without increments.
The map `ι` sends a sequence to a BM4 array with at most one row, and it
commutes with expansion. -/

namespace PaLeqPrss.PrSS

open YesMetaZFC.BMS

/-- A sequence `A = (a_0, …, a_{ℓ-1})` (Definition 1). -/
abbrev Seq := List Nat

/-- The parent of index `i`: the largest `j < i` with `a_j < a_i`
(Definition 2). -/
def par (A : Seq) (i : Nat) : Option Nat :=
  if i < A.length then
    greatestBelow? i (fun j =>
      match A[j]?, A[i]? with
      | some l, some r => decide (l < r)
      | _, _ => false)
  else
    none

/-- The expansion `A[n]` (Definition 3). The good part is `A.take b`, the bad
part is `(A.drop b).take (c - b)`, and the bad part appears `n+1` times. -/
def expand (A : Seq) (n : Nat) : Seq :=
  match A.length with
  | 0 => []
  | c + 1 =>
      match par A c with
      | none => A.take c
      | some b => A.take b ++ (List.range (n + 1)).flatMap (fun _ => (A.drop b).take (c - b))

/-- The seed `T_m = (0, 1, …, m)` (Definition 4). -/
def T (m : Nat) : Seq := List.range (m + 1)

/-- Generated sequences (Definition 5). -/
inductive Generated : Seq → Prop
  | seed (m : Nat) : Generated (T m)
  | expand {A : Seq} (h : Generated A) (n : Nat) : Generated (expand A n)

/-- One expansion step `A' → A`, written with the smaller sequence first
(Definition 6). -/
def Step (smaller larger : Seq) : Prop :=
  (∃ n, smaller = expand larger n) ∧ smaller ≠ larger

/-- Generated sequences as a subtype. -/
abbrev GenSeq := {A : Seq // Generated A}

def GenStep (smaller larger : GenSeq) : Prop := Step smaller.1 larger.1

/-- The PrSS relation `A < A'`: one or more expansion steps from `A'` to `A`. -/
def Lt (smaller larger : GenSeq) : Prop := Relation.TransGen GenStep smaller larger

/-! ## Examples (Example 1 and Example 2 of Chapter 1) -/

example : expand [0, 1, 2] 2 = [0, 1, 1, 1] := by decide
example : expand [0, 1, 1] 2 = [0, 1, 0, 1, 0, 1] := by decide
example : expand [0, 1] 3 = [0, 0, 0, 0] := by decide
example : expand [0, 1, 2, 3] 1 = [0, 1, 2, 2] := by decide
example : expand [0, 1, 2, 2] 2 = [0, 1, 2, 1, 2, 1, 2] := by decide
example : expand [0, 0, 0] 5 = [0, 0] := by decide

/-! ## The map ι into BM4 arrays (Definition 7) -/

/-- The untrimmed one-row array `(a_0)(a_1)⋯(a_{ℓ-1})`. -/
def cols (A : Seq) : BMSArray := A.map (fun a => [a])

/-- `ι(A) := trim((a_0)(a_1)⋯(a_{ℓ-1}))`. -/
def ι (A : Seq) : BMSArray := trimZeroRows (cols A)

theorem uniform_cols (A : Seq) : UniformHeight 1 (cols A) := by
  intro column h
  simp only [cols, List.mem_map] at h
  obtain ⟨a, _, rfl⟩ := h
  rfl

theorem entry?_cols (A : Seq) (j : Nat) : entry? (cols A) j 0 = A[j]? := by
  simp only [entry?, cols, List.getElem?_map]
  cases A[j]? <;> rfl

theorem length_cols (A : Seq) : (cols A).length = A.length := List.length_map ..

theorem parent_cols (A : Seq) (i : Nat) : parent 0 (cols A) i = par A i := by
  simp only [parent, par, entry?_cols, length_cols]
  split
  · congr 1
  · rfl

theorem copyBlock_zero (array block : BMSArray) (p q : Nat) (last : List Nat) :
    copyBlock array block 0 p q last = block := by
  simp only [copyBlock, ascending, Nat.not_lt_zero, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx]
  cases block[i]? with
  | none => rfl
  | some column =>
      simp only [Option.map_some]
      congr 1
      apply List.ext_getElem?
      intro r
      simp only [List.getElem?_mapIdx]
      cases column[r]? <;> rfl

theorem maximalParentRow_cols {A : Seq} {c : Nat} (h : A.length = c + 1) :
    maximalParentRow (cols A) = if (par A c).isSome then some 0 else none := by
  have hc : c < A.length := by omega
  have hcol : (cols A)[c]? = some [A[c]] := by
    simp [cols, List.getElem?_map, List.getElem?_eq_getElem hc]
  simp only [maximalParentRow, cols, List.length_map, h] at hcol ⊢
  simp only [hcol, Option.map_some, List.length_singleton, Option.getD_some,
    greatestBelow?]
  rw [← cols, parent_cols]

/-- On untrimmed one-row arrays, BM4 expansion is PrSS expansion. -/
theorem expandRaw_cols (A : Seq) (n : Nat) : expandRaw (cols A) n = cols (expand A n) := by
  cases hA : A.length with
  | zero =>
      have : A = [] := List.eq_nil_of_length_eq_zero hA
      subst this
      rfl
  | succ c =>
      have hmax := maximalParentRow_cols hA
      unfold expandRaw expand
      simp only [length_cols, hA, hmax]
      cases hp : par A c with
      | none => simp [cols, List.map_take]
      | some b =>
          simp only [Option.isSome_some, ↓reduceIte, parent_cols, hp]
          simp only [copyBlock_zero, slice, cols, List.map_append, List.map_take,
            List.map_drop, List.map_flatMap]

/-! ## Trimming one-row arrays -/

theorem supportHeight_singleton (a : Nat) : supportHeight [a] = if a = 0 then 0 else 1 := by
  rw [supportHeight_cons_l]
  simp [show supportHeight [] = 0 from rfl]

theorem trimHeight_le_of_support {array : BMSArray} {k : Nat}
    (h : ∀ column ∈ array, supportHeight column ≤ k) : trimHeight array ≤ k := by
  unfold trimHeight
  suffices ∀ init, init ≤ k →
      array.foldl (fun r c => max r (supportHeight c)) init ≤ k from this 0 (Nat.zero_le _)
  induction array with
  | nil => intro init hi; simpa using hi
  | cons c rest ih =>
      intro init hi
      simp only [List.foldl_cons]
      exact ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) _
        (Nat.max_le.mpr ⟨hi, h c List.mem_cons_self⟩)

/-- If `A` has a nonzero term, `ι(A)` is the one-row array itself. -/
theorem ι_of_nonzero {A : Seq} (h : ∃ a ∈ A, a ≠ 0) : ι A = cols A := by
  obtain ⟨a, ha, hne⟩ := h
  have hle : trimHeight (cols A) ≤ 1 := trimHeight_le_of_uniform (uniform_cols A)
  have hge : 1 ≤ trimHeight (cols A) := by
    have hmem : [a] ∈ cols A := List.mem_map.mpr ⟨a, ha, rfl⟩
    have := supportHeight_le_trimHeight_of_mem hmem
    simpa [supportHeight_singleton, hne] using this
  have h1 : trimHeight (cols A) = 1 := by omega
  show (cols A).map (fun column => column.take (trimHeight (cols A))) = cols A
  rw [h1]
  simp [cols]

/-- If every term of `A` is zero, `ι(A)` has no rows. -/
theorem ι_of_zero {A : Seq} (h : ∀ a ∈ A, a = 0) : ι A = A.map (fun _ => []) := by
  have h0 : trimHeight (cols A) = 0 := by
    apply Nat.le_zero.mp
    apply trimHeight_le_of_support
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    simp [supportHeight_singleton, h a ha]
  show (cols A).map (fun column => column.take (trimHeight (cols A))) = _
  rw [h0]
  simp [cols]

/-- Read a sequence back from an array with at most one row. -/
def decode (X : BMSArray) : Seq := X.map (fun c => c.headD 0)

theorem decode_ι (A : Seq) : decode (ι A) = A := by
  by_cases h : ∃ a ∈ A, a ≠ 0
  · rw [ι_of_nonzero h]
    calc (cols A).map (fun c => c.headD 0) = A.map id := by
          simp only [cols, List.map_map]
          exact List.map_congr_left (fun a _ => rfl)
      _ = A := List.map_id A
  · have h' : ∀ a ∈ A, a = 0 := fun a ha =>
      Classical.byContradiction fun hne => h ⟨a, ha, hne⟩
    rw [ι_of_zero h']
    simp only [decode, List.map_map]
    calc A.map ((fun c : List Nat => c.headD 0) ∘ fun _ => []) = A.map id :=
          List.map_congr_left (fun a ha => by simp [h' a ha])
      _ = A := List.map_id A

/-- Property 1.1: `ι` is injective. -/
theorem ι_injective : Function.Injective ι := fun A B h => by
  rw [← decode_ι A, h, decode_ι]

/-- Property 1.3: `ι(A[n]) = ι(A)[n]`. -/
theorem ι_expand (A : Seq) (n : Nat) : ι (expand A n) = YesMetaZFC.BMS.expand (ι A) n := by
  by_cases h : ∃ a ∈ A, a ≠ 0
  · rw [ι_of_nonzero h, YesMetaZFC.BMS.expand, expandRaw_cols]
    rfl
  · have h' : ∀ a ∈ A, a = 0 := fun a ha =>
      Classical.byContradiction fun hne => h ⟨a, ha, hne⟩
    cases hA : A.length with
    | zero =>
        have : A = [] := List.eq_nil_of_length_eq_zero hA
        subst this
        rfl
    | succ c =>
        have hpar : par A c = none := by
          simp only [par, hA, Nat.lt_succ_self, ↓reduceIte]
          apply greatestBelow?_eq_none_iff.mpr
          intro j hj
          have hjA : j < A.length := by omega
          have hcA : c < A.length := by omega
          simp [List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hcA,
            h' _ (List.getElem_mem hjA), h' _ (List.getElem_mem hcA)]
        have hexp : expand A n = A.take c := by
          unfold expand
          simp only [hA, hpar]
        have htake : ∀ a ∈ A.take c, a = 0 := fun a ha => h' a (List.mem_of_mem_take ha)
        rw [hexp, ι_of_zero htake, ι_of_zero h']
        have hmax : maximalParentRow (A.map (fun _ => ([] : List Nat))) = none := by
          have hc : c < A.length := by omega
          simp [maximalParentRow, hA, List.getElem?_map, List.getElem?_eq_getElem hc, greatestBelow?]
        have hraw : expandRaw (A.map (fun _ => ([] : List Nat))) n
            = (A.take c).map (fun _ => ([] : List Nat)) := by
          unfold expandRaw
          simp only [List.length_map, hA, hmax, List.map_take]
        have hzero : ∀ (B : Seq), trimZeroRows (B.map (fun _ => ([] : List Nat)))
            = B.map (fun _ => ([] : List Nat)) := by
          intro B
          simp [trimZeroRows]
        rw [YesMetaZFC.BMS.expand, hraw, hzero]

theorem supportHeight_pair (i : Nat) : supportHeight [i, 0] = supportHeight [i] :=
  supportHeight_append_zero [i]

/-- Property 1.2: `ι(T_m) = E_2[m]`. -/
theorem ι_T (m : Nat) : ι (T m) = YesMetaZFC.BMS.expand (seed 2) m := by
  have hr : expandRaw (seed 2) m = (T m).map (fun i => [i, 0]) := by
    simpa [T] using SeedExpansion.raw_expand_l 1 m
  rw [YesMetaZFC.BMS.expand, hr]
  have hh : trimHeight ((T m).map (fun i => [i, 0])) = trimHeight (cols (T m)) := by
    simp only [trimHeight, cols, List.foldl_map, supportHeight_pair]
  have hle : trimHeight (cols (T m)) ≤ 1 := trimHeight_le_of_uniform (uniform_cols _)
  unfold ι trimZeroRows
  rw [hh]
  simp only [cols, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [show [i, 0] = [i] ++ [0] from rfl, List.take_append_of_le_length (by simpa [cols] using hle)]

/-! ## Valid arrays and generated arrays (Property 2) -/

theorem rectangular_ι (A : Seq) : rectangular (ι A) = true :=
  rectangular_trimZeroRows (rectangular_iff_exists_uniformHeight.mpr ⟨1, uniform_cols A⟩)

/-- `ι(A)` as a valid BM4 array. -/
def ιv (A : Seq) : ValidArray where
  raw := ι A
  rectangular_eq := rectangular_ι A
  trimmed_eq := trimZeroRows_idempotent _

theorem ιv_injective : Function.Injective ιv := fun A B h =>
  ι_injective (congrArg (fun v : ValidArray => v.raw) h)

theorem ιv_expand (A : Seq) (n : Nat) : ιv (expand A n) = (ιv A).expand n :=
  ValidArray.ext (by simp [ιv, ι_expand])

theorem ιv_T (m : Nat) : ιv (T m) = (validSeed 2).expand m :=
  ValidArray.ext (by simp [ιv, ι_T])

theorem generated_ιv {A : Seq} (h : Generated A) : YesMetaZFC.BMS.Generated (ιv A) := by
  induction h with
  | seed m => rw [ιv_T]; exact .expand (.seed 2) m
  | expand _ n ih => rw [ιv_expand]; exact .expand ih n

open StabilityFrame

/-- The embedding of generated sequences into generated BM4 arrays. -/
def embed (a : GenSeq) : GeneratedArray := ⟨ιv a.1, generated_ιv a.2⟩

theorem embed_injective : Function.Injective embed := fun _ _ h =>
  Subtype.ext (ιv_injective (congrArg Subtype.val h))

theorem step_embed {a b : GenSeq} (h : GenStep a b) : GeneratedStep (embed a) (embed b) := by
  obtain ⟨⟨n, hn⟩, hne⟩ := h
  refine ⟨⟨n, ?_⟩, ?_⟩
  · show ιv a.1 = (ιv b.1).expand n
    rw [hn, ιv_expand]
  · intro heq
    exact hne (ιv_injective heq)

theorem lt_embed {a b : GenSeq} (h : Lt a b) : GeneratedStrictDescent (embed a) (embed b) := by
  induction h with
  | single h => exact .single (step_embed h)
  | tail _ h ih => exact .tail ih (step_embed h)

theorem step_reflect {x : GeneratedArray} {b : GenSeq} (h : GeneratedStep x (embed b)) :
    ∃ a, x = embed a ∧ GenStep a b := by
  obtain ⟨⟨n, hn⟩, hne⟩ := h
  refine ⟨⟨expand b.1 n, Generated.expand b.2 n⟩, ?_, ⟨n, rfl⟩, ?_⟩
  · apply Subtype.ext
    show x.1 = ιv (expand b.1 n)
    rw [ιv_expand]
    exact hn
  · intro heq
    apply hne
    show x.1 = ιv b.1
    rw [hn]
    show (ιv b.1).expand n = ιv b.1
    rw [← ιv_expand]
    exact congrArg ιv heq

theorem reflect {x y : GeneratedArray} (h : GeneratedStrictDescent x y) :
    ∀ b : GenSeq, y = embed b → ∃ a, x = embed a ∧ Lt a b := by
  unfold GeneratedStrictDescent at h
  induction h with
  | single hs =>
      intro b hy
      subst hy
      obtain ⟨a, ha, hab⟩ := step_reflect hs
      exact ⟨a, ha, .single hab⟩
  | tail _ hs ih =>
      intro b hy
      subst hy
      obtain ⟨c, hc, hcb⟩ := step_reflect hs
      obtain ⟨a, ha, hac⟩ := ih c hc
      exact ⟨a, ha, .tail hac hcb⟩

/-- Property 2: the PrSS relation is the BM4 relation on the images. -/
theorem lt_iff (a b : GenSeq) : Lt a b ↔ GeneratedStrictDescent (embed a) (embed b) := by
  refine ⟨lt_embed, fun h => ?_⟩
  obtain ⟨a', ha', hlt⟩ := reflect h b rfl
  rwa [embed_injective ha']

/-- Theorem 1: the PrSS relation is a strict well-order, given that the BM4
relation is one. -/
theorem strictWellOrder (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) :
    StrictWellOrder GenSeq Lt where
  wellFounded := Subrelation.wf (fun h => lt_embed h) (InvImage.wf embed wo.wellFounded)
  transitive := fun h1 h2 => Relation.TransGen.trans h1 h2
  trichotomy := fun a b => by
    rcases wo.trichotomy (embed a) (embed b) with h | h | h
    · exact Or.inl (embed_injective h)
    · exact Or.inr (Or.inl ((lt_iff a b).2 h))
    · exact Or.inr (Or.inr ((lt_iff b a).2 h))

end PaLeqPrss.PrSS
