import Submission.Lib.FixedPriceRankInfrastructure.Saturation
import Mathlib.Data.Set.Card

/-!
# Good rows outside the saturated alphabet

This specializes the finite saturation construction to the bad-row seed and
records exactly the row properties needed in the relative planar word lemma.
-/

namespace Submission.Lib.FixedPriceRankInfrastructure

variable {n : ℕ}

lemma coe_rowColumns (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    (rowColumns c t : Set (Fin n)) = Set.range (c t) := by
  ext v
  simp [mem_rowColumns]

lemma neighbors_card_eq_ncard (c : Fin n → Fin 100 → Fin n) (T : Finset (Fin n)) :
    (neighbors c T).card = Set.ncard {v : Fin n | ∃ t ∈ T, ∃ i, c t i = v} := by
  have hset : (neighbors c T : Set (Fin n)) = {v : Fin n | ∃ t ∈ T, ∃ i, c t i = v} := by
    ext v
    exact mem_neighbors c T v
  rw [← hset, Set.ncard_coe_finset]

lemma neighbors_card_le (c : Fin n → Fin 100 → Fin n) (T : Finset (Fin n)) :
    (neighbors c T).card ≤ 100 * T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [neighbors]
  | @insert t T ht ih =>
      simp only [neighbors, Finset.biUnion_insert]
      have h := Finset.card_union_le (rowColumns c t) (neighbors c T)
      have htcard := rowColumns_card_le c t
      rw [Finset.card_insert_of_notMem ht]
      change (rowColumns c t ∪ neighbors c T).card ≤ 100 * (T.card + 1)
      omega

/-- The frozen bad-row predicate from the deterministic rank theorem. -/
def IsBadRow (c : Fin n → Fin 100 → Fin n) (t : Fin n) : Prop :=
  ¬ Function.Injective (c t) ∨ ∃ y : Fin n, y ≠ t ∧
    2 ≤ Set.ncard (Set.range (c t) ∩ Set.range (c y))

/-- All bad rows of the finite row system. -/
noncomputable def badRows (c : Fin n → Fin 100 → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (IsBadRow c)

lemma mem_badRows (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    t ∈ badRows c ↔ IsBadRow c t := by
  classical
  simp [badRows]

lemma badRows_card_eq_ncard (c : Fin n → Fin 100 → Fin n) :
    (badRows c).card = Set.ncard {t : Fin n | IsBadRow c t} := by
  have hset : (badRows c : Set (Fin n)) = {t : Fin n | IsBadRow c t} := by
    ext t
    exact mem_badRows c t
  rw [← hset, Set.ncard_coe_finset]

lemma row_subset_neighbors (c : Fin n → Fin 100 → Fin n) {T : Finset (Fin n)}
    {t : Fin n} (ht : t ∈ T) : rowColumns c t ⊆ neighbors c T := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨t, ht, hv⟩

lemma good_row_injective (c : Fin n → Fin 100 → Fin n) {t : Fin n}
    (ht : ¬ IsBadRow c t) : Function.Injective (c t) := by
  by_contra hinj
  exact ht (Or.inl hinj)

lemma good_row_overlap_le_one (c : Fin n → Fin 100 → Fin n) {t y : Fin n}
    (ht : ¬ IsBadRow c t) (hy : y ≠ t) :
    (rowColumns c t ∩ rowColumns c y).card ≤ 1 := by
  have hcard : (rowColumns c t ∩ rowColumns c y).card =
      Set.ncard (Set.range (c t) ∩ Set.range (c y)) := by
    rw [← coe_rowColumns c t, ← coe_rowColumns c y, ← Finset.coe_inter,
      Set.ncard_coe_finset]
  rw [hcard]
  by_contra hnot
  exact ht (Or.inr ⟨y, hy, by omega⟩)

lemma good_row_card (c : Fin n → Fin 100 → Fin n) {t : Fin n}
    (ht : ¬ IsBadRow c t) : (rowColumns c t).card = 100 := by
  have hinj := good_row_injective c ht
  simp only [rowColumns, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

/-- A saturated alphabet absorbs every bad row.  Every remaining row has at
least ninety-one distinct exterior columns and meets every other row in at
most one column. -/
theorem outside_row_properties (c : Fin n → Fin 100 → Fin n) (S : Finset (Fin n))
    (hseed : neighbors c (badRows c) ⊆ S)
    (hsat : ∀ t, 10 ≤ (rowColumns c t ∩ S).card → rowColumns c t ⊆ S)
    {t : Fin n} (ht : ¬ rowColumns c t ⊆ S) :
    Function.Injective (c t) ∧ 91 ≤ (rowColumns c t \ S).card ∧
      ∀ y : Fin n, y ≠ t → (rowColumns c t ∩ rowColumns c y).card ≤ 1 := by
  have hgood : ¬ IsBadRow c t := by
    intro hbad
    exact ht ((row_subset_neighbors c ((mem_badRows c t).mpr hbad)).trans hseed)
  refine ⟨good_row_injective c hgood, ?_, fun y hy => good_row_overlap_le_one c hgood hy⟩
  have hsmall : (rowColumns c t ∩ S).card < 10 := by
    by_contra hnot
    exact ht (hsat t (by omega))
  have hsum := Finset.card_sdiff_add_card_inter (rowColumns c t) S
  have hcard := good_row_card c hgood
  omega

/-- Section 7, saturation with the constants coming from a graph of rank `k`
and at most `3*k` arcs. -/
theorem exists_rank_saturated_alphabet (c : Fin n → Fin 100 → Fin n)
    {a k : ℕ} (arcs : Fin a → Finset (Fin n)) (α : ℝ)
    (hα : 0 < α) (hαsmall : α < 1 / 200) (hr : 1 ≤ α * n)
    (hbad : 100 * ((badRows c).card : ℝ) ≤ α * n)
    (hexpand : ∀ T : Finset (Fin n), 1 ≤ T.card → (T.card : ℝ) ≤ α * n →
      96 * T.card < Set.ncard {v : Fin n | ∃ t ∈ T, ∃ i, c t i = v})
    (ha : a ≤ 3 * k) (hk : (k : ℝ) ≤ α * n / 100) :
    ∃ S : Finset (Fin n),
      neighbors c (badRows c) ⊆ S ∧ S.card < n ∧
      (S.card : ℝ) < 92 * (α * n) ∧
      (∀ j, (arcs j \ S).card ≤ 30 → arcs j ⊆ S) ∧
      (∀ t, 10 ≤ (rowColumns c t ∩ S).card → rowColumns c t ⊆ S) ∧
      (∀ t, ¬ rowColumns c t ⊆ S →
        Function.Injective (c t) ∧ 91 ≤ (rowColumns c t \ S).card ∧
          ∀ y : Fin n, y ≠ t → (rowColumns c t ∩ rowColumns c y).card ≤ 1) := by
  have hseed := neighbors_card_le c (badRows c)
  have hseedR : ((neighbors c (badRows c)).card : ℝ) ≤ 100 * (badRows c).card := by
    exact_mod_cast hseed
  have haR : (a : ℝ) ≤ 3 * k := by exact_mod_cast ha
  have hbudget : ((neighbors c (badRows c)).card : ℝ) + 30 * a < 2 * (α * n) := by
    linarith
  obtain ⟨S, hBS, hcard, harcs, hrows⟩ := exists_saturated_alphabet c arcs
    (neighbors c (badRows c)) (α * n) hr hbudget (by
      intro T hTpos hTsmall
      rw [neighbors_card_eq_ncard]
      exact hexpand T hTpos hTsmall)
  refine ⟨S, hBS, ?_, hcard, harcs, hrows,
    fun t ht => outside_row_properties c S hBS hrows ht⟩
  have hn : (0 : ℝ) < n := by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hscale : 92 * (α * n) < n := by nlinarith
  exact_mod_cast hcard.trans hscale

end Submission.Lib.FixedPriceRankInfrastructure
