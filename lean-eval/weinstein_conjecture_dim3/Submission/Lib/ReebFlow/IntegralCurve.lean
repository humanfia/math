import Submission.Lib.ReebFlow.Contact

namespace Submission.Lib.ReebFlow

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Filter Function
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {R : (x : M) → TangentSpace I x} {γ : ℝ → M}

/-- In a local chart, the derivative of an integral curve is the vector field
composed with the curve. Each iteration gives one more derivative of the curve. -/
theorem contMDiffAt_of_isMIntegralCurveAt {t : ℝ} (hγ : IsMIntegralCurveAt γ R t)
    (hR : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x ↦ (⟨x, R x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffAt 𝓘(ℝ) I ∞ γ t := by
  apply contMDiffAt_infty.mpr
  intro n
  induction n with
  | zero =>
    obtain ⟨s, hs, h⟩ := isMIntegralCurveAt_iff.mp hγ
    exact (contMDiffOn_zero_iff.mpr h.continuousOn).contMDiffAt hs
  | succ n ih =>
    refine contMDiffAt_iff_target.mpr ⟨hγ.continuousAt, ?_⟩
    rw [contMDiffAt_iff_contDiffAt]
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    let V (y : M) := tangentCoordChange I y (γ t) y (R y)
    refine ⟨fun s ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (V (γ s)), ?_, ?_⟩
    · exact (hγ.eventually_hasDerivAt.mono fun _ h ↦ h.hasFDerivAt).exists_mem
    · have hV : ContMDiffAt I 𝓘(ℝ, E) ∞ V (γ t) :=
        (Bundle.contMDiffAt_section_iff (γ t)).mp hR
      exact contDiffAt_const.smulRight (contMDiffAt_iff_contDiffAt.mp
        ((hV.of_le (mod_cast le_top)).comp t ih))

/-- Mathlib's integral curves of a smooth field satisfy the problem's integral-curve predicate. -/
theorem integralCurve_of_isMIntegralCurve (hγ : IsMIntegralCurve γ R)
    (hR : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ (⟨x, R x⟩ : TangentBundle I M))) :
    IsIntegralCurve I R γ := by
  refine ⟨fun t ↦ contMDiffAt_of_isMIntegralCurveAt (hγ.isMIntegralCurveAt t) (hR (γ t)), ?_⟩
  intro t
  rw [(hγ t).mfderiv]
  exact one_smul ℝ (R (γ t))

omit [IsManifold I ∞ M] in
theorem isMIntegralCurve_of_integralCurve (hγ : IsIntegralCurve I R γ) :
    IsMIntegralCurve γ R := by
  intro t
  apply (hγ.1.mdifferentiable (by simp) t).hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  exact (hγ.2 t).trans (one_smul ℝ (R (γ t))).symm

variable {α : OneForm I (M := M)} {dα : TwoForm I (M := M)}

/-- The normalization `α(R) = 1` rules out a constant trajectory. -/
theorem integralCurve_nonconstant (hR : IsReebVectorField I α dα R)
    (hγ : IsIntegralCurve I R γ) : ∃ s t, γ s ≠ γ t := by
  by_contra! h
  have heq : γ = fun _ ↦ γ 0 := funext fun t ↦ h t 0
  have hzero := hγ.2 0
  rw [heq, mfderiv_const] at hzero
  have := (hR (γ 0)).1
  simp [← hzero] at this

variable [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)] [T2Space M] [I.Boundaryless]

/-- It suffices to find one integral curve which returns to a previous point. -/
theorem hasClosedReebOrbit_iff_exists_noninjective (hα : IsContactForm3 I α dα)
    (hR : IsReebVectorField I α dα R) :
    HasClosedReebOrbit I R ↔ ∃ γ : ℝ → M, IsMIntegralCurve γ R ∧ ¬ Injective γ := by
  constructor
  · rintro ⟨γ, T, hT, hper, hγ, _⟩
    exact ⟨γ, isMIntegralCurve_of_integralCurve hγ, hper.not_injective hT.ne'⟩
  · rintro ⟨γ, hγ, hni⟩
    have hs := contMDiff_reeb hα hR
    obtain ⟨T, hT, hper⟩ := xor_iff_iff_not.mp
      (hγ.periodic_xor_injective (hs.of_le (by simp))) |>.mpr hni
    have hcurve := integralCurve_of_isMIntegralCurve hγ hs
    exact ⟨γ, T, hT, hper, hcurve, integralCurve_nonconstant hR hcurve⟩

end Submission.Lib.ReebFlow
