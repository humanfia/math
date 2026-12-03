import Submission.Lib.K4HighRetention

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4StateFractionKeep Submission.Lib.K4HighRetention

noncomputable section

/-- At a fixed countable measurable partition, discard cells dominated
by an actual atypical part. The charge is at most twice that SAME part,
and every cell containing a kept point is controlled by its typical mass.
No supremum over windows and no geometric enclosure is asserted here. -/
theorem exists_fixed_cell_typicality
    {X I : Type*} [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (μ : Measure X) [IsFiniteMeasure μ] (state : X → I) (hstate : Measurable state)
    (bad : Set X) (hbad : MeasurableSet bad) :
    ∃ keep : Set X, MeasurableSet keep ∧ keep ⊆ badᶜ ∧ μ keepᶜ ≤ 2*μ bad ∧
      ∀ x ∈ keep, μ (state ⁻¹' {state x}) ≤ 2*μ ((state ⁻¹' {state x}) \ bad) := by
  let keep := fractionKeep μ state badᶜ (ENNReal.ofReal (1/2 : ℝ))
  have hkeep : MeasurableSet keep := measurableSet_fractionKeep hstate hbad.compl _
  have hloss : μ keepᶜ ≤ 2*μ bad := by
    have hh := StateRetention.measure_compl_fractionKeep_le μ state hstate badᶜ hbad.compl
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    norm_num only [show (1 : ℝ)/(1-1/2) = 2 by norm_num,ENNReal.ofReal_ofNat,compl_compl] at hh
    exact hh
  refine ⟨keep,hkeep,inter_subset_left,hloss,?_⟩
  intro x hx
  have hh := hx.2
  change ENNReal.ofReal (1/2 : ℝ)*μ (state ⁻¹' {state x}) ≤ μ (badᶜ ∩ state ⁻¹' {state x}) at hh
  have hh' := mul_le_mul' (le_refl (2 : ENNReal)) hh
  have htwo : (2 : ENNReal)*ENNReal.ofReal (1/2 : ℝ) = 1 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  rw [← mul_assoc,htwo,one_mul] at hh'
  have heq : badᶜ ∩ state ⁻¹' {state x} = (state ⁻¹' {state x}) \ bad := by
    ext p
    simp only [mem_inter_iff,mem_compl_iff,mem_sdiff]
    tauto
  rwa [heq] at hh'

end
end Submission.Obl.k4_profile_adapted_degree_reduction
