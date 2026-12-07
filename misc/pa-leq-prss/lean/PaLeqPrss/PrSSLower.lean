import PaLeqPrss.PrSSOrdinal
import PaLeqPrss.Tower

/-! # A lower bound of `ord(T_h)` (section 6.8 of chapter 6)

* `ordP_append`: if `Y` starts with `0`, then `ord(X) + ord(Y) ≤ ord(X ⁀ Y)`.
* `phi_le_ordP_E`: with `E(A) = (0, a_0+1, …, a_{ℓ-1}+1)`,
  `φ(ord(A)) ≤ ord(E(A))`.
* `tower_le_ordP_seed`: `τ(h) ≤ ord(T_h)`. -/

namespace PaLeqPrss.PrSS

open YesMetaZFC.BMS (greatestBelow?)

open PaLeqPrss.Tower

/-! ## The search for the parent -/

theorem gB_add (P : Nat → Bool) (m : Nat) : ∀ n, greatestBelow? (m + n) P =
    match greatestBelow? n (fun k => P (m + k)) with
    | some k => some (m + k)
    | none => greatestBelow? m P
  | 0 => rfl
  | n + 1 => by
    show greatestBelow? (m + n + 1) P = _
    simp only [greatestBelow?]
    by_cases h : P (m + n) = true
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact gB_add P m n

theorem gB_some {P : Nat → Bool} : ∀ {n j : Nat}, greatestBelow? n P = some j → j < n ∧ P j = true
  | 0, _, h => by simp [greatestBelow?] at h
  | n + 1, j, h => by
    simp only [greatestBelow?] at h
    split at h
    · cases h
      exact ⟨Nat.lt_succ_self n, by assumption⟩
    · have := gB_some h
      exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩

theorem gB_none {P : Nat → Bool} : ∀ {n : Nat}, greatestBelow? n P = none → ∀ j < n, P j = false
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    simp only [greatestBelow?] at h
    split at h
    · cases h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact gB_none h j hj
      · simpa using (by assumption : ¬ P j = true)

theorem gB_none_of {P : Nat → Bool} : ∀ {n : Nat}, (∀ j < n, P j = false) → greatestBelow? n P = none
  | 0, _ => rfl
  | n + 1, h => by
    simp only [greatestBelow?, h n (Nat.lt_succ_self n), Bool.false_eq_true, if_false]
    exact gB_none_of (fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- The test used by `par`. -/
def parP (A : Seq) (i j : Nat) : Bool :=
  match A[j]?, A[i]? with
  | some l, some r => decide (l < r)
  | _, _ => false

theorem par_eq (A : Seq) (i : Nat) (h : i < A.length) : par A i = greatestBelow? i (parP A i) := by
  unfold par
  rw [if_pos h]
  rfl

theorem par_some {A : Seq} {i b : Nat} (h : par A i = some b) : b < i := by
  unfold par at h
  split at h
  · exact (gB_some h).1
  · cases h

/-! ## Expansion -/

theorem expand_eq (A : Seq) {c : Nat} (hc : A.length = c + 1) (n : Nat) :
    expand A n = match par A c with
      | none => A.take c
      | some b => A.take b ++ (List.range (n + 1)).flatMap (fun _ => (A.drop b).take (c - b)) := by
  unfold expand
  split
  · next h => rw [hc] at h; cases h
  · next c' h =>
    rw [hc] at h
    cases h
    rfl

/-- `rep k L` is `L` repeated `k` times. -/
def rep (k : Nat) (L : Seq) : Seq := (List.range k).flatMap (fun _ => L)

theorem rep_succ (k : Nat) (L : Seq) : rep (k + 1) L = rep k L ++ L := by
  simp [rep, List.range_succ, List.flatMap_append]

theorem rep_one (L : Seq) : rep 1 L = L := by simp [rep]

theorem rep_comm (L : Seq) : ∀ k, rep k L ++ L = L ++ rep k L
  | 0 => by simp [rep]
  | k + 1 => by
    calc rep (k + 1) L ++ L = (rep k L ++ L) ++ L := by rw [rep_succ]
      _ = (L ++ rep k L) ++ L := by rw [rep_comm L k]
      _ = L ++ (rep k L ++ L) := List.append_assoc ..
      _ = L ++ rep (k + 1) L := by rw [rep_succ]

theorem rep_succ' (L : Seq) (k : Nat) : rep (k + 1) L = L ++ rep k L := by
  rw [rep_succ, rep_comm]

theorem length_rep (L : Seq) : ∀ k, (rep k L).length = k * L.length
  | 0 => by simp [rep]
  | k + 1 => by rw [rep_succ, List.length_append, length_rep L k, Nat.succ_mul]

theorem expand_some {A : Seq} {c b : Nat} (hc : A.length = c + 1) (hp : par A c = some b) (n : Nat) :
    expand A n = A.take b ++ rep (n + 1) ((A.drop b).take (c - b)) := by
  rw [expand_eq A hc, hp]
  rfl

theorem expand_none {A : Seq} {c : Nat} (hc : A.length = c + 1) (hp : par A c = none) (n : Nat) :
    expand A n = A.take c := by
  rw [expand_eq A hc, hp]

theorem expand_nil (n : Nat) : expand [] n = [] := rfl

theorem expand_zero (A : Seq) : expand A 0 = A.dropLast := by
  rcases A.eq_nil_or_concat with rfl | ⟨L, a, rfl⟩
  · rfl
  · have hc : (L ++ [a]).length = L.length + 1 := by simp
    rw [List.concat_eq_append, List.dropLast_concat]
    cases hp : par (L ++ [a]) L.length with
    | none => rw [expand_none hc hp]; simp
    | some b =>
      have hb := par_some hp
      rw [expand_some hc hp, rep_one, ← List.take_add, Nat.add_sub_cancel' hb.le]
      simp

theorem expand_prefix (A : Seq) (n : Nat) : ∃ R, expand A n = A.dropLast ++ R := by
  rcases A.eq_nil_or_concat with rfl | ⟨L, a, rfl⟩
  · exact ⟨[], rfl⟩
  · have hc : (L ++ [a]).length = L.length + 1 := by simp
    rw [List.concat_eq_append, List.dropLast_concat]
    cases hp : par (L ++ [a]) L.length with
    | none => exact ⟨[], by rw [expand_none hc hp]; simp⟩
    | some b =>
      have hb := par_some hp
      refine ⟨rep n (((L ++ [a]).drop b).take (L.length - b)), ?_⟩
      rw [expand_some hc hp, rep_succ', ← List.append_assoc, ← List.take_add,
        Nat.add_sub_cancel' hb.le]
      simp

theorem head_expand {Y : Seq} (h0 : Y.head? = some 0) (n : Nat) (hne : expand Y n ≠ []) :
    (expand Y n).head? = some 0 := by
  obtain ⟨R, hR⟩ := expand_prefix Y n
  rcases Y with _ | ⟨y, Y⟩
  · simp at h0
  · simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    rcases Y with _ | ⟨z, Y⟩
    · exfalso
      apply hne
      have hc : [0].length = 0 + 1 := rfl
      rw [expand_none hc (by rw [par_eq _ _ (by decide)]; rfl)]
      rfl
    · rw [hR]
      simp

/-! ## Expansion of a concatenation -/

theorem par_append (X Y : Seq) {c : Nat} (hc : Y.length = c + 1) (h0 : Y.head? = some 0) :
    par (X ++ Y) (X.length + c) = (par Y c).map (X.length + ·) := by
  rw [par_eq _ _ (by simp; omega), par_eq _ _ (by omega), gB_add]
  have hP : (fun k => parP (X ++ Y) (X.length + c) (X.length + k)) = parP Y c := by
    funext k
    simp [parP, List.getElem?_append_right]
  rw [hP]
  cases h : greatestBelow? c (parP Y c) with
  | some k => rfl
  | none =>
    simp only [Option.map_none]
    have hY0 : Y[0]? = some 0 := by rw [← List.head?_eq_getElem?]; exact h0
    have hc0 : Y[c]? = some 0 := by
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exact hY0
      · have := gB_none h 0 hcpos
        simp only [parP, hY0] at this
        rcases hYc : Y[c]? with _ | v
        · simp at hYc; omega
        · rw [hYc] at this
          simp at this
          rw [this]
    have hXc : (X ++ Y)[X.length + c]? = some 0 := by
      rw [List.getElem?_append_right (by omega)]
      simpa using hc0
    apply gB_none_of
    intro j hj
    simp only [parP, List.getElem?_append_left hj, hXc]
    cases X[j]? <;> simp

theorem expand_append (X Y : Seq) (h0 : Y.head? = some 0) (n : Nat) :
    expand (X ++ Y) n = X ++ expand Y n := by
  obtain ⟨c, hc⟩ : ∃ c, Y.length = c + 1 := by
    rcases Y with _ | ⟨y, Y⟩
    · simp at h0
    · exact ⟨Y.length, rfl⟩
  have hc' : (X ++ Y).length = X.length + c + 1 := by simp [hc]; omega
  rw [expand_eq _ hc', expand_eq _ hc, par_append X Y hc h0]
  cases par Y c with
  | none =>
    simp [List.take_append]
  | some b =>
    simp only [Option.map_some]
    have e1 : (X ++ Y).take (X.length + b) = X ++ Y.take b := by simp [List.take_append]
    have e2 : (X ++ Y).drop (X.length + b) = Y.drop b := by simp [List.drop_append]
    rw [e1, e2, List.append_assoc, show X.length + c - (X.length + b) = c - b by omega]

/-! ## The map `E` -/

/-- `E(A) = (0, a_0+1, …, a_{ℓ-1}+1)`. -/
def E (A : Seq) : Seq := 0 :: A.map (· + 1)

theorem par_E (A : Seq) {c : Nat} (hc : A.length = c + 1) :
    par (E A) (c + 1) = some ((par A c).elim 0 (· + 1)) := by
  rw [par_eq _ _ (by simp [E, hc]), show c + 1 = 1 + c by omega, gB_add]
  have hP : (fun k => parP (E A) (1 + c) (1 + k)) = parP A c := by
    funext k
    rw [show 1 + k = k + 1 by omega, show 1 + c = c + 1 by omega]
    simp only [parP, E, List.getElem?_cons_succ, List.getElem?_map]
    cases A[k]? <;> cases A[c]? <;> simp
  rw [hP, ← par_eq A c (by omega)]
  cases par A c with
  | some b => simp; omega
  | none =>
    simp only [Option.elim_none]
    have h0 : parP (E A) (1 + c) 0 = true := by
      rw [show 1 + c = c + 1 by omega]
      simp only [parP, E, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_map]
      have : c < A.length := by omega
      rw [List.getElem?_eq_getElem this]
      simp
    simp [greatestBelow?, h0]

theorem expand_E_some {A : Seq} {c b : Nat} (hc : A.length = c + 1) (hp : par A c = some b)
    (n : Nat) : expand (E A) n = E (expand A n) := by
  have hcE : (E A).length = (c + 1) + 1 := by simp [E, hc]
  rw [expand_eq _ hcE, par_E A hc, hp, expand_some hc hp]
  simp only [Option.elim_some, E, List.take_succ_cons, List.drop_succ_cons, List.map_append,
    List.cons_append, rep, List.map_flatMap, List.map_take, List.map_drop]
  congr 3
  funext _
  congr 1
  omega

theorem expand_E_none {A : Seq} {c : Nat} (hc : A.length = c + 1) (hp : par A c = none)
    (n : Nat) : expand (E A) n = rep (n + 1) (E (A.take c)) := by
  have hcE : (E A).length = (c + 1) + 1 := by simp [E, hc]
  rw [expand_eq _ hcE, par_E A hc, hp]
  simp [rep, E, List.map_take]

theorem E_T (h : Nat) : E (T h) = T (h + 1) := by
  simp only [E, T]
  rw [List.range_succ_eq_map (n := h + 1)]

/-! ## Order types -/

/-- `ord(A)`. -/
noncomputable abbrev ordP (A : GenSeq) : Ordinal.{0} := Ordinal.typein Lt A

theorem ordP_lt {A B : GenSeq} (h : Lt A B) : ordP A < ordP B :=
  (Ordinal.typein_lt_typein Lt).mpr h

theorem step_lt (A : GenSeq) (n : Nat) (hn : expand A.1 n ≠ A.1) :
    Lt ⟨expand A.1 n, A.2.expand n⟩ A :=
  Relation.TransGen.single ⟨⟨n, rfl⟩, hn⟩

theorem ordP_expand_le (A : GenSeq) (n : Nat) : ordP ⟨expand A.1 n, A.2.expand n⟩ ≤ ordP A := by
  by_cases hn : expand A.1 n = A.1
  · have : (⟨expand A.1 n, A.2.expand n⟩ : GenSeq) = A := Subtype.ext hn
    rw [this]
  · exact (ordP_lt (step_lt A n hn)).le

theorem ord_upper (A : GenSeq) {β : Ordinal.{0}} (h : β < ordP A) :
    ∃ n, expand A.1 n ≠ A.1 ∧ β ≤ ordP ⟨expand A.1 n, A.2.expand n⟩ := by
  obtain ⟨Z, rfl⟩ := Ordinal.typein_surj Lt (h.trans (Ordinal.typein_lt_type Lt A))
  have hZ : Lt Z A := (Ordinal.typein_lt_typein Lt).mp h
  cases hZ with
  | single hs =>
    obtain ⟨⟨n, hn⟩, hne⟩ := hs
    refine ⟨n, hn ▸ hne, le_of_eq ?_⟩
    exact congrArg ordP (Subtype.ext hn)
  | tail hZW hs =>
    obtain ⟨⟨n, hn⟩, hne⟩ := hs
    refine ⟨n, hn ▸ hne, (ordP_lt hZW).le.trans (le_of_eq ?_)⟩
    exact congrArg ordP (Subtype.ext hn)

theorem ordP_nil (h : Generated []) : ordP ⟨[], h⟩ = 0 := by
  by_contra hne
  obtain ⟨n, hn, -⟩ := ord_upper ⟨[], h⟩ (pos_iff_ne_zero.mpr hne)
  exact hn rfl

/-! ## Prefixes -/

theorem take_succ_dropLast (A : Seq) (k : Nat) (hk : k < A.length) :
    (A.take (k + 1)).dropLast = A.take k := by
  rw [List.dropLast_eq_take, List.length_take, List.take_take]
  congr 1
  omega

theorem gen_take' {A : Seq} (hA : Generated A) : ∀ j k, k + j = A.length → Generated (A.take k)
  | 0, k, h => by
    rw [List.take_of_length_le (by omega)]
    exact hA
  | j + 1, k, h => by
    have h2 := (gen_take' hA j (k + 1) (by omega)).expand 0
    rwa [expand_zero, take_succ_dropLast A k (by omega)] at h2

theorem gen_take {A : Seq} (hA : Generated A) (k : Nat) : Generated (A.take k) := by
  by_cases h : k ≤ A.length
  · exact gen_take' hA (A.length - k) k (by omega)
  · rw [List.take_of_length_le (by omega)]
    exact hA

/-- The prefix of length `k` as a generated sequence. -/
def takeG (A : GenSeq) (k : Nat) : GenSeq := ⟨A.1.take k, gen_take A.2 k⟩

theorem takeG_lt_succ (A : GenSeq) (k : Nat) (hk : k < A.1.length) :
    Lt (takeG A k) (takeG A (k + 1)) := by
  have hne : expand (takeG A (k + 1)).1 0 ≠ (takeG A (k + 1)).1 := by
    rw [expand_zero]
    intro h
    have := congrArg List.length h
    simp [takeG] at this
    omega
  have e : (⟨expand (takeG A (k + 1)).1 0, (takeG A (k + 1)).2.expand 0⟩ : GenSeq) = takeG A k :=
    Subtype.ext (by simp only [takeG, expand_zero, take_succ_dropLast _ _ hk])
  rw [← e]
  exact step_lt _ 0 hne

theorem takeG_lt (A : GenSeq) : ∀ j k, k + j + 1 = A.1.length → Lt (takeG A k) A
  | 0, k, h => by
    have e : takeG A (k + 1) = A := Subtype.ext (List.take_of_length_le (by omega))
    have h2 := takeG_lt_succ A k (by omega)
    rw [e] at h2
    exact h2
  | j + 1, k, h => (takeG_lt_succ A k (by omega)).trans (takeG_lt A j (k + 1) (by omega))

theorem gen_prefix {X R : Seq} (h : Generated (X ++ R)) : Generated X := by
  have := gen_take h X.length
  rwa [List.take_left] at this

theorem prefix_lt {X R : Seq} (h : Generated (X ++ R)) (hR : R ≠ []) :
    Lt ⟨X, gen_prefix h⟩ ⟨X ++ R, h⟩ := by
  have e : takeG ⟨X ++ R, h⟩ X.length = ⟨X, gen_prefix h⟩ := Subtype.ext (List.take_left ..)
  rw [← e]
  refine takeG_lt _ (R.length - 1) X.length ?_
  have : R.length ≠ 0 := by simpa using hR
  show X.length + (R.length - 1) + 1 = (X ++ R).length
  rw [List.length_append]
  omega

theorem prefix_le {X R : Seq} (h : Generated (X ++ R)) :
    ordP ⟨X, gen_prefix h⟩ ≤ ordP ⟨X ++ R, h⟩ := by
  by_cases hR : R = []
  · subst hR
    exact le_of_eq (congrArg ordP (Subtype.ext (List.append_nil X).symm))
  · exact (ordP_lt (prefix_lt h hR)).le

theorem one_le_ordP (A : GenSeq) (h : A.1 ≠ []) : 1 ≤ ordP A := by
  have hne : expand A.1 0 ≠ A.1 := by
    rw [expand_zero]
    intro e
    have h1 := congrArg List.length e
    rw [List.length_dropLast] at h1
    have h2 : A.1.length ≠ 0 := by simpa using h
    omega
  exact Order.one_le_iff_pos.mpr ((zero_le ..).trans_lt (ordP_lt (step_lt A 0 hne)))

/-! ## Concatenation -/

theorem ordP_append : ∀ Y : GenSeq, Y.1.head? = some 0 → ∀ (X : Seq) (hXY : Generated (X ++ Y.1)),
    ordP ⟨X, gen_prefix hXY⟩ + ordP Y ≤ ordP ⟨X ++ Y.1, hXY⟩ := by
  intro Y
  refine WellFounded.induction (C := fun Y : GenSeq => Y.1.head? = some 0 →
    ∀ (X : Seq) (hXY : Generated (X ++ Y.1)),
      ordP ⟨X, gen_prefix hXY⟩ + ordP Y ≤ ordP ⟨X ++ Y.1, hXY⟩) wellOrdered.wellFounded Y ?_
  intro Y ih hY X hXY
  rcases eq_or_ne (ordP Y) 0 with h0 | h0
  · rw [h0, add_zero]
    exact prefix_le hXY
  rw [Ordinal.add_le_iff h0]
  intro d hd
  obtain ⟨n, hn, hdn⟩ := ord_upper Y hd
  have he : expand (X ++ Y.1) n = X ++ expand Y.1 n := expand_append X Y.1 hY n
  have hne : expand (X ++ Y.1) n ≠ X ++ Y.1 := by
    rw [he]
    intro h
    exact hn (List.append_cancel_left h)
  have hlt := ordP_lt (step_lt ⟨X ++ Y.1, hXY⟩ n hne)
  by_cases hE : expand Y.1 n = []
  · have hd0 : d = 0 := by
      have e : (⟨expand Y.1 n, Y.2.expand n⟩ : GenSeq) = ⟨[], hE ▸ Y.2.expand n⟩ := Subtype.ext hE
      have h' : ordP ⟨expand Y.1 n, Y.2.expand n⟩ = 0 := by rw [e]; exact ordP_nil _
      exact le_antisymm (hdn.trans (le_of_eq h')) (zero_le ..)
    rw [hd0, add_zero]
    refine lt_of_eq_of_lt (congrArg ordP (Subtype.ext ?_)) hlt
    simp [he, hE]
  · have hY' : (expand Y.1 n).head? = some 0 := head_expand hY n hE
    have hg : Generated (X ++ expand Y.1 n) := he ▸ hXY.expand n
    have ih' := ih ⟨expand Y.1 n, Y.2.expand n⟩ (step_lt Y n hn) hY' X hg
    calc ordP ⟨X, gen_prefix hXY⟩ + d
        ≤ ordP ⟨X, gen_prefix hXY⟩ + ordP ⟨expand Y.1 n, Y.2.expand n⟩ := add_le_add le_rfl hdn
      _ ≤ ordP ⟨X ++ expand Y.1 n, hg⟩ := ih'
      _ = ordP ⟨expand (X ++ Y.1) n, hXY.expand n⟩ := congrArg ordP (Subtype.ext he.symm)
      _ < ordP ⟨X ++ Y.1, hXY⟩ := hlt

theorem ordP_rep (Z : GenSeq) (hZ : Z.1.head? = some 0) :
    ∀ k (h : Generated (rep (k + 1) Z.1)), ordP Z * ((k + 1 : Nat) : Ordinal.{0}) ≤ ordP ⟨rep (k + 1) Z.1, h⟩
  | 0, h => by
    rw [Nat.cast_one, mul_one]
    exact le_of_eq (congrArg ordP (Subtype.ext (rep_one Z.1).symm))
  | k + 1, h => by
    have h' : Generated (rep (k + 1) Z.1 ++ Z.1) := rep_succ (k + 1) Z.1 ▸ h
    have IH := ordP_rep Z hZ k (gen_prefix h')
    have hA := ordP_append Z hZ (rep (k + 1) Z.1) h'
    rw [Nat.cast_succ, mul_add_one]
    refine (add_le_add IH le_rfl).trans (hA.trans (le_of_eq ?_))
    exact congrArg ordP (Subtype.ext (rep_succ (k + 1) Z.1).symm)

/-! ## The map `E` and `φ` -/

theorem phi_le_ordP_E : ∀ (A : GenSeq) (hE : Generated (E A.1)), phi (ordP A) ≤ ordP ⟨E A.1, hE⟩ := by
  intro A
  refine WellFounded.induction (C := fun A : GenSeq => ∀ hE : Generated (E A.1),
    phi (ordP A) ≤ ordP ⟨E A.1, hE⟩) wellOrdered.wellFounded A ?_
  intro A ih hE
  apply phi_le_of (one_le_ordP _ (by simp [E]))
  intro β hβ m
  obtain ⟨n, hn, hβn⟩ := ord_upper A hβ
  obtain ⟨c, hc⟩ : ∃ c, A.1.length = c + 1 := by
    rcases hA : A.1 with _ | ⟨a, L⟩
    · rw [hA] at hn
      exact absurd rfl hn
    · exact ⟨L.length, rfl⟩
  cases hp : par A.1 c with
  | none =>
    have hAn : expand A.1 n = A.1.take c := expand_none hc hp n
    have hEA' : Generated (E (A.1.take c)) := by
      have := hE.expand 0
      rwa [expand_E_none hc hp, rep_one] at this
    let A' : GenSeq := ⟨A.1.take c, gen_take A.2 c⟩
    have hA'lt : Lt A' A := by
      have e : (⟨expand A.1 n, A.2.expand n⟩ : GenSeq) = A' := Subtype.ext hAn
      rw [← e]
      exact step_lt A n hn
    have IH := ih A' hA'lt hEA'
    have hβ' : β ≤ ordP A' := hβn.trans (le_of_eq (congrArg ordP (Subtype.ext hAn)))
    have hR : Generated (rep (m + 1) (E (A.1.take c))) := by
      have := hE.expand m
      rwa [expand_E_none hc hp] at this
    have hrep := ordP_rep ⟨E (A.1.take c), hEA'⟩ (by simp [E]) m hR
    calc phi β * (m : Ordinal.{0}) ≤ phi β * ((m + 1 : Nat) : Ordinal.{0}) :=
          mul_le_mul' le_rfl (Nat.cast_le.mpr (Nat.le_succ m))
      _ ≤ ordP ⟨E (A.1.take c), hEA'⟩ * ((m + 1 : Nat) : Ordinal.{0}) :=
          mul_le_mul' ((phi_mono hβ').trans IH) le_rfl
      _ ≤ ordP ⟨rep (m + 1) (E (A.1.take c)), hR⟩ := hrep
      _ = ordP ⟨expand (E A.1) m, hE.expand m⟩ :=
          congrArg ordP (Subtype.ext (expand_E_none hc hp m).symm)
      _ ≤ ordP ⟨E A.1, hE⟩ := ordP_expand_le ⟨E A.1, hE⟩ m
  | some b =>
    have hb := par_some hp
    set L := (A.1.drop b).take (c - b) with hL
    have hLlen : L.length = c - b := by simp [hL]; omega
    have hpre : expand A.1 (n + 2) = expand A.1 n ++ (L ++ L) := by
      rw [expand_some hc hp, expand_some hc hp, rep_succ, rep_succ]
      simp only [List.append_assoc, hL]
    have hlen : (expand A.1 (n + 2)).length = b + (n + 3) * (c - b) := by
      rw [expand_some hc hp, List.length_append, length_rep, hLlen, List.length_take]
      simp only [min_eq_left (show b ≤ A.1.length by omega)]
    have hne2 : expand A.1 (n + 2) ≠ A.1 := by
      intro h
      have := congrArg List.length h
      rw [hlen, hc] at this
      have : (n + 3) * (c - b) ≥ 3 * (c - b) := Nat.mul_le_mul_right _ (by omega)
      omega
    let A2 : GenSeq := ⟨expand A.1 (n + 2), A.2.expand (n + 2)⟩
    have hLt : Lt ⟨expand A.1 n, A.2.expand n⟩ A2 := by
      have hg : Generated (expand A.1 n ++ (L ++ L)) := hpre ▸ A.2.expand (n + 2)
      have hl := prefix_lt hg (by
        intro h
        have := congrArg List.length h
        simp [hLlen] at this
        omega)
      have e : (⟨expand A.1 n ++ (L ++ L), hg⟩ : GenSeq) = A2 := Subtype.ext hpre.symm
      rw [← e]
      exact hl
    have hE2 : Generated (E A2.1) := by
      have := hE.expand (n + 2)
      rwa [expand_E_some hc hp] at this
    have IH := ih A2 (step_lt A (n + 2) hne2) hE2
    calc phi β * (m : Ordinal.{0}) ≤ phi (ordP ⟨expand A.1 n, A.2.expand n⟩) * Ordinal.omega0 :=
          mul_le_mul' (phi_mono hβn) (Ordinal.natCast_lt_omega0 m).le
      _ ≤ phi (ordP A2) := mul_omega_le_phi (ordP_lt hLt)
      _ ≤ ordP ⟨E A2.1, hE2⟩ := IH
      _ = ordP ⟨expand (E A.1) (n + 2), hE.expand (n + 2)⟩ :=
          congrArg ordP (Subtype.ext (expand_E_some hc hp (n + 2)).symm)
      _ ≤ ordP ⟨E A.1, hE⟩ := ordP_expand_le ⟨E A.1, hE⟩ (n + 2)

/-! ## Seeds -/

theorem tower_le_ordP_seed : ∀ h : Nat, tower h ≤ ordP (seed h)
  | 0 => one_le_ordP (seed 0) (by simp [seed, T])
  | h + 1 => by
    have hE : Generated (E (seed h).1) := by
      rw [show (seed h).1 = T h from rfl, E_T]
      exact .seed (h + 1)
    calc tower (h + 1) = phi (tower h) := rfl
      _ ≤ phi (ordP (seed h)) := phi_mono (tower_le_ordP_seed h)
      _ ≤ ordP ⟨E (seed h).1, hE⟩ := phi_le_ordP_E (seed h) hE
      _ = ordP (seed (h + 1)) := congrArg ordP (Subtype.ext (E_T h))

end PaLeqPrss.PrSS
