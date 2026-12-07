import Mathlib

open Set MeasureTheory
open scoped ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The local L2 hypotheses in the frozen theorem imply local integrability. -/
theorem locallyIntegrableOn_of_memLp_compacts
    {V : Type*} [NormedAddCommGroup V] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {f : E → V}
    (hf : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp f 2 (μ.restrict K)) :
    LocallyIntegrableOn f U μ := by
  apply (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
  intro K hKU hK
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact MemLp.integrable (by norm_num) (hf K hK hKU)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A locally integrable function can be tested against any continuous compactly
supported function whose support stays in the domain. -/
theorem integrable_mul_test
    {μ : Measure E} {U : Set E} {f φ : E → ℝ}
    (hf : LocallyIntegrableOn f U μ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => f x * φ x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right f φ).trans (subset_tsupport φ))).mp
  exact (hf.integrableOn_compact_subset hφU hφc).mul_continuousOn
    hφ.continuousOn hφc

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A supported function belongs to Lp globally once it belongs to Lp on a
measurable set containing its support. -/
theorem memLp_of_restrict_of_support_subset
    {V : Type*} [NormedAddCommGroup V] {μ : Measure E} {p : ℝ≥0∞}
    {K : Set E} (hK : MeasurableSet K) {f : E → V}
    (hf : MemLp f p (μ.restrict K)) (hsupp : Function.support f ⊆ K) :
    MemLp f p μ := by
  have heq : K.indicator f = f := Set.indicator_eq_self.mpr hsupp
  simpa only [heq] using (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hf

/-- A smooth compactly supported cutoff localizes the two L2 hypotheses and
the Leibniz gradient to global L2 functions. -/
theorem cutoff_memLp
    {μ : Measure E} {U : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hu : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp u 2 (μ.restrict K))
    (hG : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp G 2 (μ.restrict K))
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    MemLp (fun y => χ y * u y) 2 μ ∧
      MemLp (fun y => χ y • G y + u y • fderiv ℝ χ y) 2 μ := by
  have hχtop := hχ.continuous.memLp_top_of_hasCompactSupport hχc
    (μ.restrict (tsupport χ))
  have hdtop := (hχ.continuous_fderiv (by simp)).memLp_top_of_hasCompactSupport
    (hχc.fderiv ℝ) (μ.restrict (tsupport χ))
  have huK := hu (tsupport χ) hχc hχU
  have hGK := hG (tsupport χ) hχc hχU
  constructor
  · apply memLp_of_restrict_of_support_subset (isClosed_tsupport χ).measurableSet
      (hχtop.mul huK)
    exact (Function.support_mul_subset_left χ u).trans (subset_tsupport χ)
  · apply memLp_of_restrict_of_support_subset (isClosed_tsupport χ).measurableSet
      ((hχtop.smul hGK).add (huK.smul hdtop))
    intro x hx
    by_contra hxχ
    have hχzero := image_eq_zero_of_notMem_tsupport hxχ
    have hdχzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) hxχ
    exact hx (by simp [hχzero, hdχzero])

/-- Distributional gradient, using exactly the test class of the frozen theorem. -/
def HasWeakGradientOn (μ : Measure E) (U : Set E) (u : E → ℝ)
    (G : E → E →L[ℝ] ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ U → ∀ v : E,
      ∫ y, u y * fderiv ℝ ψ y v ∂μ = -∫ y, G y v * ψ y ∂μ

omit [FiniteDimensional ℝ E] in
/-- Multiplication by a smooth cutoff turns a local weak gradient into a
global weak gradient, with the usual Leibniz formula. -/
theorem HasWeakGradientOn.cutoff
    {μ : Measure E} {U : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hgrad : HasWeakGradientOn μ U u G)
    (hu : LocallyIntegrableOn u U μ) (hG : LocallyIntegrableOn G U μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasWeakGradientOn μ univ (fun y => χ y * u y)
      (fun y => χ y • G y + u y • fderiv ℝ χ y) := by
  intro ψ hψ hψc hψU v
  have hχd : Continuous (fun y => fderiv ℝ χ y v) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψd : Continuous (fun y => fderiv ℝ ψ y v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGv : LocallyIntegrableOn (fun y => G y v) U μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp hG
  have hI₁ : Integrable (fun y => u y * (χ y * fderiv ℝ ψ y v)) μ :=
    integrable_mul_test hu (hχ.continuous.mul hψd) hχc.mul_right
      (tsupport_mul_subset_left.trans hχU)
  have hI₂ : Integrable (fun y => u y * (ψ y * fderiv ℝ χ y v)) μ :=
    integrable_mul_test hu (hψ.continuous.mul hχd) (hχc.fderiv_apply ℝ v).mul_left
      (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ v).trans hχU))
  have hI₃ : Integrable (fun y => G y v * (χ y * ψ y)) μ :=
    integrable_mul_test hGv (hχ.continuous.mul hψ.continuous) hχc.mul_right
      (tsupport_mul_subset_left.trans hχU)
  have hweak := hgrad (fun y => χ y * ψ y) (hχ.mul hψ) hχc.mul_right
    (tsupport_mul_subset_left.trans hχU) v
  have hder (y : E) :
      fderiv ℝ (fun z => χ z * ψ z) y v =
        χ y * fderiv ℝ ψ y v + ψ y * fderiv ℝ χ y v := by
    rw [fderiv_fun_mul (hχ.differentiable (by simp) y) (hψ.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hder, mul_add] at hweak
  rw [integral_add hI₁ hI₂] at hweak
  have hleft : (fun y => χ y * u y * fderiv ℝ ψ y v) =
      (fun y => u y * (χ y * fderiv ℝ ψ y v)) := by
    funext y
    ring
  have hright :
      (fun y => (χ y • G y + u y • fderiv ℝ χ y) v * ψ y) =
      (fun y => G y v * (χ y * ψ y) + u y * (ψ y * fderiv ℝ χ y v)) := by
    funext y
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hleft, hright, integral_add hI₃ hI₂]
  linarith

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
