import Mathlib

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Ω]

/-- The reference path law keeps the original world index and weights. -/
def weightedPathLaw (ω : ι → ℝ) (μ : ι → Measure Ω) : Measure (ι × Ω) :=
  ∑ i, ENNReal.ofReal (ω i) • (μ i).map (Prod.mk i)

/-- A later global mask restricts each world's numerator only. -/
def maskedPathLaw (μ : ι → Measure Ω) (G : Set (ι × Ω)) (i : ι) : Measure Ω :=
  (μ i).restrict (Prod.mk i ⁻¹' G)

omit [Fintype ι] [MeasurableSpace ι] in
theorem maskedPathLaw_le (μ : ι → Measure Ω) (G : Set (ι × Ω)) (i : ι) :
    maskedPathLaw μ G i ≤ μ i := Measure.restrict_le_self

theorem weightedPathLaw_apply (ω : ι → ℝ) (μ : ι → Measure Ω)
    {G : Set (ι × Ω)} (hG : MeasurableSet G) :
    weightedPathLaw ω μ G = ∑ i, ENNReal.ofReal (ω i) * μ i (Prod.mk i ⁻¹' G) := by
  simp only [weightedPathLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Measurable (Prod.mk i : Ω → ι × Ω) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hi hG]

theorem weightedPathLaw_univ (ω : ι → ℝ) (μ : ι → Measure Ω) :
    weightedPathLaw ω μ univ = ∑ i, ENNReal.ofReal (ω i) * μ i univ := by
  rw [weightedPathLaw_apply ω μ MeasurableSet.univ]
  simp only [preimage_univ]

/-- The retained weighted mass is measured with the same original
weights, independently of the normalized law used to choose the mask. -/
theorem maskedPathLaw_weighted_mass (ω : ι → ℝ) (μ : ι → Measure Ω)
    {G : Set (ι × Ω)} (hG : MeasurableSet G) :
    (∑ i, ENNReal.ofReal (ω i) * maskedPathLaw μ G i univ) = weightedPathLaw ω μ G := by
  rw [weightedPathLaw_apply ω μ hG]
  simp only [maskedPathLaw, Measure.restrict_apply_univ]

/-- Entropy uses one normalized reference probability. Its omissions
translate back into original weighted mass, without changing any world
weight or prior. -/
theorem original_mass_after_probability_mask (ω : ι → ℝ) (μ : ι → Measure Ω)
    (hm0 : weightedPathLaw ω μ univ ≠ 0) (hmtop : weightedPathLaw ω μ univ ≠ ⊤)
    {G : Set (ι × Ω)} (hG : MeasurableSet G) {δ : ℝ}
    (hloss : (ProbabilityTheory.cond (weightedPathLaw ω μ) univ).real Gᶜ ≤ δ) :
    ENNReal.ofReal (1 - δ) * (∑ i, ENNReal.ofReal (ω i) * μ i univ) ≤
      ∑ i, ENNReal.ofReal (ω i) * maskedPathLaw μ G i univ := by
  let prep := ProbabilityTheory.cond (weightedPathLaw ω μ) univ
  letI : IsProbabilityMeasure prep := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hm0 hmtop
  have hsum : prep.real G + prep.real Gᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := prep) hG
  have hgood : ENNReal.ofReal (1 - δ) ≤ prep G := by
    have hgoodReal : 1 - δ ≤ prep.real G := by linarith
    have := ENNReal.ofReal_le_ofReal hgoodReal
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top prep G)] using this
  have hmass : prep G * weightedPathLaw ω μ univ = weightedPathLaw ω μ G := by
    simpa only [prep, univ_inter] using
      (ProbabilityTheory.cond_mul_eq_inter' MeasurableSet.univ hmtop G)
  rw [maskedPathLaw_weighted_mass ω μ hG, ← weightedPathLaw_univ]
  exact (mul_le_mul hgood le_rfl bot_le bot_le).trans_eq hmass

end

end Submission.Obl.k4_scalar_guarded_tangent_preparation
