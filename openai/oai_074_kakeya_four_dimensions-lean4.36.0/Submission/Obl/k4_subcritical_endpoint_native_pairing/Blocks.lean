import Submission.Obl.k4_subcritical_endpoint_native_pairing.Model

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing

open Set

/-- Half-open native blocks give pointwise unique time labels. -/
noncomputable def halfOpenTimeBlock (T : ℕ) (j : Fin (2 ^ T)) : Set ℝ :=
  Ico ((j : ℝ) / (2 : ℝ) ^ T) (((j : ℝ) + 1) / (2 : ℝ) ^ T)

theorem measurableSet_halfOpenTimeBlock (T : ℕ) (j : Fin (2 ^ T)) :
    MeasurableSet (halfOpenTimeBlock T j) := measurableSet_Ico

theorem halfOpenTimeBlock_code (T : ℕ) (j : Fin (2 ^ T)) {t : ℝ}
    (ht : t ∈ halfOpenTimeBlock T j) :
    ⌊t / ((2 : ℝ) ^ T)⁻¹⌋ = (j : ℕ) := by
  have hden : 0 < (2 : ℝ) ^ T := by positivity
  apply Int.floor_eq_iff.mpr
  constructor
  · simpa only [Int.cast_natCast, div_inv_eq_mul] using (div_le_iff₀ hden).mp ht.1
  · simpa only [Int.cast_natCast, div_inv_eq_mul] using (lt_div_iff₀ hden).mp ht.2

theorem halfOpenTimeBlock_subset_I (T : ℕ) (j : Fin (2 ^ T)) :
    halfOpenTimeBlock T j ⊆ Submission.Obl.k4_critical_intercept_concentration.Data.I T j :=
  fun _ ht => ⟨ht.1, ht.2.le⟩

theorem halfOpenTimeBlock_disjoint (T : ℕ) : Pairwise (fun i j : Fin (2 ^ T) =>
    Disjoint (halfOpenTimeBlock T i) (halfOpenTimeBlock T j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  apply hij
  apply Fin.ext
  exact_mod_cast (halfOpenTimeBlock_code T i hi).symm.trans (halfOpenTimeBlock_code T j hj)

end Submission.Obl.k4_subcritical_endpoint_native_pairing
