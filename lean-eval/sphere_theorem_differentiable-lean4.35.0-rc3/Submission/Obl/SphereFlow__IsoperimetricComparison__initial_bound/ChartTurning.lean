import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartCoefficients
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.CurveFrames
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PlaneTurning

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_partialChart_curve
    (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
    {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (hcφ : ∀ t, c t ∈ φ.source) (t : ℝ) :
    mfderiv 𝓘(ℝ) I (φ ∘ c) t 1 = mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (c t) (deriv c t) := by
  have hφ := (φ.isLocalDiffeomorphAt _ _ _ (hcφ t)).mdifferentiableAt (by simp)
  have hcd := ((hc.differentiable (by simp)) t).hasDerivAt
  have hcm := hcd.differentiableAt.mdifferentiableAt
  erw [mfderiv_comp t hφ hcm, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
    hcd.hasFDerivAt.fderiv]
  simp [NormedSpace.fromTangentSpace, tangentSpaceCastModel]
  rfl

/-- A regular simple periodic curve has odd tangent turning in the actual
positive orthonormal frame of any chart containing the curve. -/
theorem chart_frameLoop_turning_odd
    (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
    {Z : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγφ : ∀ t, γ t ∈ φ.target)
    (hp : Function.Periodic γ (2 * Real.pi))
    (hvel : ∀ t, mfderiv 𝓘(ℝ) I γ t 1 = Z (γ t)) (hne : ∀ t, Z (γ t) ≠ 0)
    (hchord : ∀ t ε, ε ∈ Ioc (0 : ℝ) Real.pi → γ (t + ε) ≠ γ t)
    (hg : ContDiff ℝ ∞ (frameLoop (partialChartFrame φ) Z γ)) :
    ∃ n : ℤ, frameLogPeriod (partialChartFrame φ) Z γ =
      ((2 * n + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  let c : ℝ → ℝ × ℝ := φ.symm ∘ γ
  have hc : ContDiff ℝ ∞ c := (φ.symm.contMDiffOn.comp_contMDiff hγ hγφ).contDiff
  have hcφ (t : ℝ) : c t ∈ φ.source := φ.map_target (hγφ t)
  have hcomp (t : ℝ) : φ (c t) = γ t := φ.right_inv (hγφ t)
  have he : (φ ∘ c : ℝ → M) = γ := funext hcomp
  have hcvel (t : ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (c t) (deriv c t) = Z (φ (c t)) := by
    rw [← mfderiv_partialChart_curve φ hc hcφ, he, hcomp, hvel]
  have hcr (t : ℝ) : deriv c t ≠ 0 := by
    intro h
    let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ (c t)) := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (c t)
    have hv : A (deriv c t) = Z (φ (c t)) := hcvel t
    rw [h, map_zero, hcomp] at hv
    exact hne t hv.symm
  have hcp : Function.Periodic c (2 * Real.pi) := fun t => congrArg φ.symm (hp t)
  have hcc (t ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) Real.pi) : c (t + ε) ≠ c t := by
    intro h
    apply hchord t ε hε
    simpa only [hcomp] using congrArg φ h
  apply plane_curve_coframe_turning_odd hc hg hcp
  · intro t
    exact congrArg (fun x => (inner ℝ (Z x) ((partialChartFrame φ).first x) : ℝ) +
      (inner ℝ (Z x) ((partialChartFrame φ).second x) : ℝ) * Complex.I) (hp t)
  · exact hcr
  · exact hcc
  · intro t
    obtain ⟨A, B, C, hA, hC, hco⟩ := partialChartFrame_triangular φ (hcφ t)
    refine ⟨A, B, C, hA, hC, ?_⟩
    have h1 := (hco (deriv c t)).1
    have h2 := (hco (deriv c t)).2
    have hx := congrArg (fun w : TangentSpace I (φ (c t)) =>
      inner ℝ w ((partialChartFrame φ).first (φ (c t)))) (hcvel t)
    have hy := congrArg (fun w : TangentSpace I (φ (c t)) =>
      inner ℝ w ((partialChartFrame φ).second (φ (c t)))) (hcvel t)
    have hγx := congrArg (fun x => inner ℝ (Z x) ((partialChartFrame φ).first x)) (hcomp t)
    have hγy := congrArg (fun x => inner ℝ (Z x) ((partialChartFrame φ).second x)) (hcomp t)
    exact congrArg₂ (fun a b : ℝ => (a : ℂ) + (b : ℂ) * Complex.I)
      (hγx.symm.trans (hx.symm.trans h1)) (hγy.symm.trans (hy.symm.trans h2))

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
