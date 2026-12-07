import Submission.Obl.SphereFlow__surface_poisson_normalization.Curvature

set_option linter.unusedVariables false

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

/-- The curvature expression in the frozen hypotheses is a smooth, everywhere
positive function of the point, independent of the chosen orthonormal fields. -/
theorem positive_curvature_function : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) → ∃ K : M → ℝ,
  ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) K ∧
  (∀ x : M, 0 < K x) ∧
  ∀ (X Y : (x : M) → TangentSpace I x),
    ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
    ∀ x : M, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
      g₀.inner x (X x) (Y x) = 0 →
      g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) = K x := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g hdim hg cov hc htor hmet hpos
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ ↦ rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by rw [hdim]; decide)
  obtain ⟨K, hK, hKpos, hform⟩ :=
    exists_positive_smooth_gaussianCurvature cov htor hmet hdim (by
      intro X Y x hX hY hXY
      rw [curvatureForm_apply, curvature_eq cov htor]
      exact hpos X Y X.contMDiff Y.contMDiff x hX hY hXY)
  refine ⟨K, hK, hKpos, ?_⟩
  intro X Y hX hY x hXX hYY hXY
  have h := hform ⟨X, hX⟩ ⟨Y, hY⟩ x
  rw [curvatureForm_apply, curvature_eq cov htor, gram_apply] at h
  change g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
    K x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) -
      g.inner x (X x) (Y x) ^ 2) at h
  simpa only [hXX, hYY, hXY, one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] using h

end Submission.Obl.SphereFlow__surface_poisson_normalization
