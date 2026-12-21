import Submission.Obl.k4_scalar_guarded_tangent_preparation.DefaultPalette

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open MeasureTheory Set
open scoped ENNReal

/-- A parent's velocity palette is fixed from its reference path law.
A zero-mass parent uses the fixed diffuse default palette. -/
noncomputable def referencePalette {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℝ) : Measure ℝ := by
  classical
  exact if μ univ = 0 then unitPalette else (μ univ)⁻¹ • μ.map V

theorem referencePalette_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {V : Ω → ℝ} (hV : Measurable V) :
    IsProbabilityMeasure (referencePalette μ V) := by
  classical
  unfold referencePalette
  split_ifs with hm
  · exact unitPalette_probability
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hV MeasurableSet.univ,
      preimage_univ, ENNReal.inv_mul_cancel hm (measure_ne_top _ _)]

theorem referencePalette_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {V : Ω → ℝ} (hV : Measurable V) (hm : μ univ ≠ 0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    referencePalette μ V B = (μ univ)⁻¹ * μ (V ⁻¹' B) := by
  classical
  rw [referencePalette, ite_eq_right hm, Measure.smul_apply, smul_eq_mul, Measure.map_apply hV hB]

/-- Every numerator is recovered using the pre-mask parent mass,
including zero-mass parents. -/
theorem referencePalette_numerator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {V : Ω → ℝ} (hV : Measurable V)
    {B : Set ℝ} (hB : MeasurableSet B) :
    μ (V ⁻¹' B) = μ univ * referencePalette μ V B := by
  by_cases hm : μ univ = 0
  · have hzero : μ (V ⁻¹' B) = 0 :=
      le_antisymm ((measure_mono (subset_univ _)).trans_eq hm) bot_le
    rw [hm, zero_mul, hzero]
  · rw [referencePalette_apply μ hV hm hB, ← mul_assoc,
      ENNReal.mul_inv_cancel hm (measure_ne_top _ _), one_mul]

/-- Original angular numerators give caps for the fixed reference
palette after dividing only by the old parent mass. -/
theorem referencePalette_cap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {V : Ω → ℝ} (hV : Measurable V)
    (hm : μ univ ≠ 0) {B : Set ℝ} (hB : MeasurableSet B) {C : ℝ≥0∞}
    (hcap : μ (V ⁻¹' B) ≤ C * μ univ) : referencePalette μ V B ≤ C := by
  rw [referencePalette_numerator μ hV hB, mul_comm (μ univ)] at hcap
  exact (ENNReal.mul_le_mul_iff_left hm (measure_ne_top _ _)).mp hcap

/-- A later incidence restriction changes only angular numerators. -/
theorem submeasure_referencePalette_cap {Ω : Type*} [MeasurableSpace Ω]
    {μ ρ : Measure Ω} [IsFiniteMeasure μ] (hρ : ρ ≤ μ)
    {V : Ω → ℝ} (hV : Measurable V) {B : Set ℝ} (hB : MeasurableSet B) :
    ρ (V ⁻¹' B) ≤ μ univ * referencePalette μ V B := by
  rw [← referencePalette_numerator μ hV hB]
  exact hρ _

/-- The fixed palette expressed with real masses, to match the finite
reference-law likelihood estimates. -/
theorem referencePalette_real_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {V : Ω → ℝ} (hV : Measurable V) (hm : μ univ ≠ 0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (referencePalette μ V).real B = μ.real (V ⁻¹' B) / μ.real univ := by
  simp only [measureReal_def, referencePalette_apply μ hV hm hB,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

end Submission.Obl.k4_scalar_guarded_tangent_preparation
