import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.WeakGradient

open Set MeasureTheory
open scoped ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pairing a locally integrable vector field with a continuous compactly
supported covector field is integrable. -/
theorem integrable_apply_test
    {μ : Measure E} {U : Set E} {J : E → E} {L : E → E →L[ℝ] ℝ}
    (hJ : LocallyIntegrableOn J U μ) (hL : Continuous L)
    (hLc : HasCompactSupport L) (hLU : tsupport L ⊆ U) :
    Integrable (fun y => L y (J y)) μ := by
  apply memLp_one_iff_integrable.mp
  apply memLp_of_restrict_of_support_subset (isClosed_tsupport L).measurableSet
  · apply MemLp.of_bilin (fun (ℓ : E →L[ℝ] ℝ) (v : E) => ℓ v) 1
      (hL.memLp_top_of_hasCompactSupport hLc (μ.restrict (tsupport L)))
      (memLp_one_iff_integrable.mpr (hJ.integrableOn_compact_subset hLU hLc))
      isBoundedBilinearMap_apply.continuous
    exact Filter.Eventually.of_forall fun y => by simpa using (L y).le_opNNNorm (J y)
  · intro y hy
    by_contra hyL
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hyL])

/-- The weak divergence equation in the sign convention of the obligation. -/
def HasWeakDivergenceOn (μ : Measure E) (U : Set E) (J : E → E)
    (F : E → ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ U →
      ∫ y, fderiv ℝ ψ y (J y) ∂μ = -∫ y, F y * ψ y ∂μ

/-- The product rule for distributional divergence follows by using the
product of the cutoff and test function in the original equation. -/
theorem HasWeakDivergenceOn.cutoff
    {μ : Measure E} {U : Set E} {J : E → E} {F : E → ℝ}
    (hdiv : HasWeakDivergenceOn μ U J F)
    (hJ : LocallyIntegrableOn J U μ) (hF : LocallyIntegrableOn F U μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasWeakDivergenceOn μ univ (fun y => χ y • J y)
      (fun y => χ y * F y + fderiv ℝ χ y (J y)) := by
  intro ψ hψ hψc hψU
  have hL₁ : Continuous (fun y => χ y • fderiv ℝ ψ y) :=
    hχ.continuous.smul (hψ.continuous_fderiv (by simp))
  have hL₂ : Continuous (fun y => ψ y • fderiv ℝ χ y) :=
    hψ.continuous.smul (hχ.continuous_fderiv (by simp))
  have hs₁ : tsupport (fun y => χ y • fderiv ℝ ψ y) ⊆ tsupport χ :=
    tsupport_smul_subset_left χ (fderiv ℝ ψ)
  have hs₂ : tsupport (fun y => ψ y • fderiv ℝ χ y) ⊆ tsupport χ :=
    (tsupport_smul_subset_right ψ (fderiv ℝ χ)).trans (tsupport_fderiv_subset ℝ)
  have hc₁ : HasCompactSupport (fun y => χ y • fderiv ℝ ψ y) :=
    hχc.of_isClosed_subset (isClosed_tsupport _) hs₁
  have hc₂ : HasCompactSupport (fun y => ψ y • fderiv ℝ χ y) :=
    hχc.of_isClosed_subset (isClosed_tsupport _) hs₂
  have hI₁ : Integrable (fun y => χ y * fderiv ℝ ψ y (J y)) μ := by
    simpa only [smul_apply, smul_eq_mul] using
      integrable_apply_test hJ hL₁ hc₁ (hs₁.trans hχU)
  have hI₂ : Integrable (fun y => ψ y * fderiv ℝ χ y (J y)) μ := by
    simpa only [smul_apply, smul_eq_mul] using
      integrable_apply_test hJ hL₂ hc₂ (hs₂.trans hχU)
  have hI₃ : Integrable (fun y => F y * (χ y * ψ y)) μ :=
    integrable_mul_test hF (hχ.continuous.mul hψ.continuous) hχc.mul_right
      (tsupport_mul_subset_left.trans hχU)
  have hweak := hdiv (fun y => χ y * ψ y) (hχ.mul hψ) hχc.mul_right
    (tsupport_mul_subset_left.trans hχU)
  have hder (y : E) :
      fderiv ℝ (fun z => χ z * ψ z) y (J y) =
        χ y * fderiv ℝ ψ y (J y) + ψ y * fderiv ℝ χ y (J y) := by
    rw [fderiv_fun_mul (hχ.differentiable (by simp) y) (hψ.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hder] at hweak
  rw [integral_add hI₁ hI₂] at hweak
  have hright :
      (fun y => (χ y * F y + fderiv ℝ χ y (J y)) * ψ y) =
      (fun y => F y * (χ y * ψ y) + ψ y * fderiv ℝ χ y (J y)) := by
    funext y
    ring
  simp_rw [map_smul, smul_eq_mul]
  rw [hright, integral_add hI₃ hI₂]
  linarith

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
