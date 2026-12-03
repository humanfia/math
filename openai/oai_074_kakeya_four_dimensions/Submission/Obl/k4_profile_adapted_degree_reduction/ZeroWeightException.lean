import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- Removing every point in a zero-weight world has no weighted cost. -/
def zeroWeightException {ι Ω : Type*} (ω : ι → ℝ) (w : ι) : Set Ω :=
  if ω w = 0 then univ else ∅

theorem measurableSet_zeroWeightException {ι Ω : Type*} [MeasurableSpace Ω]
    (ω : ι → ℝ) (w : ι) : MeasurableSet (zeroWeightException (Ω := Ω) ω w) := by
  classical
  by_cases h : ω w = 0 <;> simp only [zeroWeightException,h,if_pos,if_neg]
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

theorem zeroWeightException_weighted_mass {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ω : ι → ℝ) (μ : ι → Measure Ω) :
    (∑ w, ENNReal.ofReal (ω w)*μ w (zeroWeightException ω w)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro w hw
  by_cases h : ω w = 0 <;> simp [zeroWeightException,h]

/-- A prepared exception budget is preserved exactly when all
zero-weight worlds are discarded before the source census. -/
theorem union_zeroWeightException_weighted_mass_le {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (ω : ι → ℝ) (μ : ι → Measure Ω)
    (bad : ι → Set Ω) {budget : ENNReal}
    (hbad : (∑ w, ENNReal.ofReal (ω w)*μ w (bad w)) ≤ budget) :
    (∑ w, ENNReal.ofReal (ω w)*μ w (bad w ∪ zeroWeightException ω w)) ≤ budget := by
  calc
    _ ≤ ∑ w, ENNReal.ofReal (ω w)*(μ w (bad w)+μ w (zeroWeightException ω w)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul' le_rfl (measure_union_le _ _)
    _ = (∑ w, ENNReal.ofReal (ω w)*μ w (bad w))+
        (∑ w, ENNReal.ofReal (ω w)*μ w (zeroWeightException ω w)) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ budget := by rw [zeroWeightException_weighted_mass,add_zero]; exact hbad

/-- Any nonempty retained source that avoids the pre-census zero-world
exception lies in a world of strictly positive original weight. -/
theorem positive_weight_of_avoids_zeroWeightException {ι Ω : Type*}
    {ω : ι → ℝ} {w : ι} (hω : 0 ≤ ω w) {Source : Set Ω} (hSource : Source.Nonempty)
    (hAvoid : ∀ p ∈ Source, p ∉ zeroWeightException ω w) : 0 < ω w := by
  classical
  by_contra h
  have hz : ω w = 0 := by linarith only [hω,h]
  obtain ⟨p,hp⟩ := hSource
  exact hAvoid p hp (by simp [zeroWeightException,hz])

end
end Submission.Obl.k4_profile_adapted_degree_reduction
