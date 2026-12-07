import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.WeakGradient

open Set MeasureTheory
open scoped Convolution

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution against a scalar smoothing kernel. -/
noncomputable def mollify (μ : Measure E) (K u : E → ℝ) (x : E) : ℝ :=
  ∫ y, u y * K (x - y) ∂μ

theorem mollify_eq_convolution (μ : Measure E) (K u : E → ℝ) :
    mollify μ K u = u ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] K := rfl

/-- Smooth compactly supported kernels smooth locally integrable functions. -/
theorem contDiff_mollify {μ : Measure E} {K u : E → ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K)
    (hu : LocallyIntegrable u μ) : ContDiff ℝ (⊤ : ℕ∞) (mollify μ K u) :=
  hKc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu hK

/-- A derivative can always be placed on the smooth kernel. -/
theorem fderiv_mollify {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant] {K u : E → ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K)
    (hu : LocallyIntegrable u μ) (x v : E) :
    fderiv ℝ (mollify μ K u) x v =
      mollify μ (fun y => fderiv ℝ K y v) u x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hd := hKc.hasFDerivAt_convolution_right L hu (hK.of_le (by simp)) x
  have hInt : Integrable (fun y => L.precompR E (u y) (fderiv ℝ K (x - y))) μ :=
    (hKc.fderiv ℝ).convolutionExists_right (L.precompR E) hu
      (hK.continuous_fderiv (by simp)) x
  rw [mollify_eq_convolution, hd.fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hInt]
  rfl

/-- Smoothing commutes with a weak directional derivative. This uses only the
weak testing identity, with the translated reflected kernel as the test. -/
theorem fderiv_mollify_of_weakGradient
    {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
    {K u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K)
    (hu : LocallyIntegrable u μ) (hgrad : HasWeakGradientOn μ univ u G)
    (x v : E) :
    fderiv ℝ (mollify μ K u) x v = mollify μ K (fun y => G y v) x := by
  have htest : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => K (x - y)) :=
    hK.comp (contDiff_const.sub contDiff_id)
  have htestc : HasCompactSupport (fun y : E => K (x - y)) :=
    hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hder (y : E) : fderiv ℝ (fun z => K (x - z)) y v =
      -(fderiv ℝ K (x - y) v) := by
    change fderiv ℝ (K ∘ (fun z : E => x - z)) y v = _
    rw [((hK.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).fderiv]
    simp
  have hweak := hgrad (fun y => K (x - y)) htest htestc (subset_univ _) v
  simp_rw [hder, mul_neg, integral_neg] at hweak
  have hweak' := neg_injective hweak
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hd := hKc.hasFDerivAt_convolution_right L hu (hK.of_le (by simp)) x
  have hInt : Integrable (fun y => L.precompR E (u y) (fderiv ℝ K (x - y))) μ :=
    (hKc.fderiv ℝ).convolutionExists_right (L.precompR E) hu
      (hK.continuous_fderiv (by simp)) x
  rw [mollify_eq_convolution, hd.fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hInt]
  exact hweak'

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
