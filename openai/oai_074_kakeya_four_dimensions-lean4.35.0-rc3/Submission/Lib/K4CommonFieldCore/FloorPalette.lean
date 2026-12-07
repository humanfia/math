/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/FloorPalette.lean. -/
import Mathlib

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open scoped ENNReal Classical

theorem finite_floor_palette_sum (π : Measure ℝ) [IsProbabilityMeasure π]
    (δ : ℝ) (F : Finset ℤ) :
    (∑ j ∈ F, (π {v | ⌊v/δ⌋=j}).toReal) ≤ 1 := by
  have hm (j : ℤ) : MeasurableSet ((fun v : ℝ => ⌊v/δ⌋) ⁻¹' {j}) :=
    (Int.measurable_floor.comp (measurable_id.div_const δ)) (measurableSet_singleton j)
  have h := sum_measureReal_preimage_singleton (μ := π) F (fun j _ => hm j)
  have heq (j : ℤ) : ((fun v : ℝ => ⌊v/δ⌋) ⁻¹' {j}) = {v | ⌊v/δ⌋=j} := by
    ext v
    rfl
  simp_rw [heq] at h
  simp only [measureReal_def] at h
  rw [h]
  exact (measureReal_mono (subset_univ _)).trans_eq (by simp)

/-- The near-direction part of any finite active palette is controlled
by one interval of the ORIGINAL palette, independently of its size. -/
theorem finite_floor_palette_near (π : Measure ℝ) [IsFiniteMeasure π]
    {δ γ : ℝ} (hδ : 0 < δ) (F : Finset ℤ) (x : ℝ) :
    (∑ j ∈ F, (π {v | ⌊v/δ⌋=j}).toReal *
      (if γ ≤ |δ*(j : ℝ)-x| then 0 else 1)) ≤
        (π (Icc (x-(γ+δ)) (x+(γ+δ)))).toReal := by
  let G : Finset ℤ := F.filter (fun j : ℤ => ¬ γ ≤ |δ*(j : ℝ)-x|)
  have hm (j : ℤ) : MeasurableSet ((fun v : ℝ => ⌊v/δ⌋) ⁻¹' {j}) :=
    (Int.measurable_floor.comp (measurable_id.div_const δ)) (measurableSet_singleton j)
  have hsum : (∑ j ∈ F, (π {v | ⌊v/δ⌋=j}).toReal *
      (if γ ≤ |δ*(j : ℝ)-x| then 0 else 1)) =
        (π ((fun v : ℝ => ⌊v/δ⌋) ⁻¹' (G : Set ℤ))).toReal := by
    have hh := sum_measureReal_preimage_singleton (μ := π) G (fun j _ => hm j)
    simp only [measureReal_def] at hh
    rw [← hh, show G=F.filter (fun j : ℤ => ¬ γ ≤ |δ*(j : ℝ)-x|) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : γ ≤ |δ*(j : ℝ)-x| <;> simp [h]
    congr 1
  rw [hsum]
  refine measureReal_mono ?_ (by finiteness)
  intro v hv
  have hj : ¬ γ ≤ |δ*(⌊v/δ⌋ : ℝ)-x| := (Finset.mem_filter.mp hv).2
  have hvδ : |v-δ*(⌊v/δ⌋ : ℝ)| ≤ δ := by
    have hh := Int.floor_le (v/δ)
    have hh' := Int.lt_floor_add_one (v/δ)
    rw [le_div_iff₀ hδ] at hh
    rw [div_lt_iff₀ hδ] at hh'
    rw [abs_le]
    constructor <;> nlinarith
  have hd : |v-x| ≤ γ+δ := by
    calc |v-x| ≤ |v-δ*(⌊v/δ⌋ : ℝ)|+|δ*(⌊v/δ⌋ : ℝ)-x| := abs_sub_le _ _ _
      _ ≤ γ+δ := by linarith [lt_of_not_ge hj]
  rw [abs_le] at hd
  exact ⟨by linarith [hd.1],by linarith [hd.2]⟩

end Submission.Lib.K4CommonFieldCore
