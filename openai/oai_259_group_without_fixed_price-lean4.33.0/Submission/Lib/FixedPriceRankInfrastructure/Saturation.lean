import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Saturating a small coefficient alphabet

The finite saturation argument in Section 7 of the supplied paper.  Arc supports
are absorbed when they have at most thirty remaining distinct columns; rows are
absorbed when they already contain ten distinct columns of the alphabet.
-/

namespace Submission.Lib.FixedPriceRankInfrastructure

/-- The columns appearing in a row. -/
def rowColumns {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.image (c t)

/-- The columns appearing in a finite family of rows. -/
def neighbors {n : ℕ} (c : Fin n → Fin 100 → Fin n) (T : Finset (Fin n)) :
    Finset (Fin n) :=
  T.biUnion (rowColumns c)

lemma mem_rowColumns {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t v : Fin n) :
    v ∈ rowColumns c t ↔ ∃ i, c t i = v := by
  simp [rowColumns]

lemma mem_neighbors {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (T : Finset (Fin n)) (v : Fin n) :
    v ∈ neighbors c T ↔ ∃ t ∈ T, ∃ i, c t i = v := by
  simp [neighbors, rowColumns]

lemma rowColumns_card_le {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n) :
    (rowColumns c t).card ≤ 100 := by
  simpa [rowColumns] using Finset.card_image_le (s := Finset.univ) (f := c t)

/-- A finite maximality version of the saturation process.  The seed and the
thirty-column budget for every arc together must cost less than twice the
expansion scale. -/
theorem exists_saturated_alphabet {n a : ℕ} (c : Fin n → Fin 100 → Fin n)
    (arcs : Fin a → Finset (Fin n)) (B : Finset (Fin n)) (r : ℝ)
    (hr : 1 ≤ r)
    (hbudget : (B.card : ℝ) + 30 * a < 2 * r)
    (hexpand : ∀ T : Finset (Fin n), 1 ≤ T.card → (T.card : ℝ) ≤ r →
      96 * T.card < (neighbors c T).card) :
    ∃ S : Finset (Fin n), B ⊆ S ∧ (S.card : ℝ) < 92 * r ∧
      (∀ j, (arcs j \ S).card ≤ 30 → arcs j ⊆ S) ∧
      (∀ t, 10 ≤ (rowColumns c t ∩ S).card → rowColumns c t ⊆ S) := by
  classical
  let s := ⌊r⌋₊
  have hr0 : 0 ≤ r := by linarith
  have hs1 : 1 ≤ s := Nat.le_floor (by simpa using hr)
  have hsr : (s : ℝ) ≤ r := Nat.floor_le hr0
  have hrs : r < (s : ℝ) + 1 := Nat.lt_floor_add_one r
  let P : Finset (Fin n) → Prop := fun S =>
    B ⊆ S ∧ ∃ (I : Finset (Fin a)) (T : Finset (Fin n)),
      (∀ j ∈ I, arcs j ⊆ S) ∧ neighbors c T ⊆ S ∧ T.card ≤ s ∧
      S.card ≤ B.card + 30 * I.card + 90 * T.card
  have hrows_lt : ∀ {S I T},
      neighbors c T ⊆ S → T.card ≤ s →
      S.card ≤ B.card + 30 * (I : Finset (Fin a)).card + 90 * T.card →
      T.card < s := by
    intro S I T hNT hTs hcard
    by_contra hlt
    have hTeq : T.card = s := by omega
    have he := hexpand T (by omega) (by simpa [hTeq] using hsr)
    have hN := Finset.card_le_card hNT
    have hI : I.card ≤ a := by simpa using Finset.card_le_univ I
    have hcardR : (S.card : ℝ) ≤ B.card + 30 * I.card + 90 * T.card := by
      exact_mod_cast hcard
    have hIR : (I.card : ℝ) ≤ a := by exact_mod_cast hI
    have hNR : ((neighbors c T).card : ℝ) ≤ S.card := by exact_mod_cast hN
    have heR : (96 : ℝ) * T.card < (neighbors c T).card := by exact_mod_cast he
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    rw [hTeq] at hcardR heR
    linarith
  have hPB : P B := by
    refine ⟨Finset.Subset.refl _, ∅, ∅, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [neighbors]
    · simp
    · simp
  obtain ⟨S, hSP, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter P) Finset.card ⟨B, by simp [hPB]⟩
  have hPS : P S := (Finset.mem_filter.mp hSP).2
  obtain ⟨hBS, I, T, hIS, hTS, hTs, hcard⟩ := hPS
  have hTlt : T.card < s := hrows_lt hTS hTs hcard
  have hmax' : ∀ S', P S' → S ⊆ S' → S' = S := by
    intro S' hP hSS'
    exact (Finset.eq_of_subset_of_card_le hSS'
      (hmax S' (by simp [hP]))).symm
  refine ⟨S, hBS, ?_, ?_, ?_⟩
  · have hI : I.card ≤ a := by simpa using Finset.card_le_univ I
    have hIR : (I.card : ℝ) ≤ a := by exact_mod_cast hI
    have hTR : (T.card : ℝ) ≤ r := (by exact_mod_cast hTs : (T.card : ℝ) ≤ s).trans hsr
    have hcardR : (S.card : ℝ) ≤ B.card + 30 * I.card + 90 * T.card := by
      exact_mod_cast hcard
    linarith
  · intro j hj
    by_cases hsub : arcs j ⊆ S
    · exact hsub
    have hjI : j ∉ I := fun hjmem => hsub (hIS j hjmem)
    have hnew : (S ∪ arcs j).card ≤ S.card + 30 := by
      have h := Finset.card_sdiff_add_card (arcs j) S
      rw [Finset.union_comm] at h
      omega
    have hP : P (S ∪ arcs j) := by
      refine ⟨hBS.trans Finset.subset_union_left, insert j I, T, ?_,
        hTS.trans Finset.subset_union_left, hTs, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact Finset.subset_union_right
        · exact (hIS k hk).trans Finset.subset_union_left
      · rw [Finset.card_insert_of_notMem hjI]
        omega
    have heq := hmax' (S ∪ arcs j) hP Finset.subset_union_left
    exact heq ▸ Finset.subset_union_right
  · intro t ht
    by_cases hsub : rowColumns c t ⊆ S
    · exact hsub
    have htT : t ∉ T := by
      intro htmem
      apply hsub
      intro v hv
      exact hTS (Finset.mem_biUnion.mpr ⟨t, htmem, hv⟩)
    have hdiff : (rowColumns c t \ S).card ≤ 90 := by
      have h := Finset.card_sdiff_add_card_inter (rowColumns c t) S
      have hrow := rowColumns_card_le c t
      omega
    have hnew : (S ∪ rowColumns c t).card ≤ S.card + 90 := by
      have h := Finset.card_sdiff_add_card (rowColumns c t) S
      rw [Finset.union_comm] at h
      omega
    have hP : P (S ∪ rowColumns c t) := by
      refine ⟨hBS.trans Finset.subset_union_left, I, insert t T, ?_, ?_, ?_, ?_⟩
      · intro j hj
        exact (hIS j hj).trans Finset.subset_union_left
      · simp only [neighbors, Finset.biUnion_insert]
        exact Finset.union_subset Finset.subset_union_right
          (hTS.trans Finset.subset_union_left)
      · rw [Finset.card_insert_of_notMem htT]
        omega
      · rw [Finset.card_insert_of_notMem htT]
        omega
    have heq := hmax' (S ∪ rowColumns c t) hP Finset.subset_union_left
    exact heq ▸ Finset.subset_union_right

end Submission.Lib.FixedPriceRankInfrastructure
