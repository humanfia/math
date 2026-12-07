import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

/-- A group retaining less than half its earlier mass can be discarded
at a cost bounded by its ACTUAL earlier loss. -/
theorem group_mass_le_deficit_of_below_half {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {C Q : Set Ω}
    (hQ : MeasurableSet Q) (hQC : Q ⊆ C)
    (hsmall : μ Q ≤ (1/2 : ENNReal)*μ C) : μ Q ≤ μ (C \ Q) := by
  have hsplit : μ Q+μ (C \ Q) = μ C := by
    simpa only [inter_eq_right.mpr hQC] using measure_inter_add_sdiff (μ := μ) C hQ
  have hs := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hs
  have hh := ENNReal.toReal_mono (by finiteness : (1/2 : ENNReal)*μ C ≠ ⊤) hsmall
  norm_num only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at hh
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
  linarith

/-- Keep only groups whose post-cleanup mass is at least half their
immediately preceding long-line mass. The contributing prior remains the
ORIGINAL prior on those long lines. -/
theorem retain_efficient_groups {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : I → Measure (X × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (ν : I → Measure X) (w : I → ENNReal)
    (C Q : I → Set (X × ℝ)) (Λ : I → Set X)
    (hC : ∀ i, MeasurableSet (C i)) (hQ : ∀ i, MeasurableSet (Q i))
    (hΛ : ∀ i, MeasurableSet (Λ i)) (hQC : ∀ i, Q i ⊆ C i)
    (hQL : ∀ i, Q i ⊆ Prod.fst ⁻¹' Λ i) {threshold : ENNReal}
    (hprior : ∀ i, threshold*ν i (Λ i) ≤ μ i (C i)) :
    ∃ (R : I → Set (X × ℝ)) (Λ' : I → Set X),
      (∀ i, MeasurableSet (R i)) ∧ (∀ i, MeasurableSet (Λ' i)) ∧
      (∀ i, R i ⊆ Q i) ∧ (∀ i, R i = Q i ∨ R i = ∅) ∧ (∀ i, Λ' i ⊆ Λ i) ∧
      (∀ i, R i ⊆ Prod.fst ⁻¹' Λ' i) ∧
      (∀ i, threshold*ν i (Λ' i) ≤ 2*μ i (R i)) ∧
      (∑ i, w i*μ i (Q i \ R i)) ≤ ∑ i, w i*μ i (C i \ Q i) := by
  classical
  let Good i : Prop := (1/2 : ENNReal)*μ i (C i) ≤ μ i (Q i)
  let R i := if Good i then Q i else ∅
  let Λ' i := if Good i then Λ i else ∅
  have hRm i : MeasurableSet (R i) := by
    dsimp only [R]
    split_ifs <;> simp_all only [MeasurableSet.empty]
  have hLm i : MeasurableSet (Λ' i) := by
    dsimp only [Λ']
    split_ifs <;> simp_all only [MeasurableSet.empty]
  refine ⟨R,Λ',hRm,hLm,?_,?_,?_,?_,?_,?_⟩
  · intro i
    dsimp only [R]
    split_ifs
    · exact subset_rfl
    · exact empty_subset _
  · intro i
    dsimp only [R]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i
    dsimp only [Λ']
    split_ifs
    · exact subset_rfl
    · exact empty_subset _
  · intro i
    dsimp only [R,Λ']
    split_ifs
    · exact hQL i
    · exact empty_subset _
  · intro i
    dsimp only [R,Λ']
    split_ifs with hi
    · have hh : μ i (C i) ≤ 2*μ i (Q i) := by
        calc
          _ = 2*((1/2 : ENNReal)*μ i (C i)) := by
            rw [one_div,← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
          _ ≤ _ := mul_le_mul' le_rfl hi
      exact (hprior i).trans hh
    · simp only [measure_empty,mul_zero,le_refl]
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul' le_rfl
    dsimp only [R]
    split_ifs with hi
    · simp only [Set.sdiff_self,measure_empty,zero_le]
    · rw [sdiff_empty]
      exact group_mass_le_deficit_of_below_half (μ i) (hQ i) (hQC i) (le_of_not_ge hi)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
