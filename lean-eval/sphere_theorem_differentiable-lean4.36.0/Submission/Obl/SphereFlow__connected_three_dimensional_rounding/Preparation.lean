import Submission.Obl.SphereFlow__connected_three_dimensional_rounding.Pointwise
import Submission.Obl.SphereFlow__connected_three_dimensional_rounding.Ricci

/-!
The full geometric positive-Ricci input derived from the frozen hypothesis.
The tensor in the conclusion is specified by its action on all globally smooth
fields, so its trace is the intrinsic Ricci curvature, independent of extensions.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__connected_three_dimensional_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A smooth positively sectionally curved three-manifold has a pointwise curvature
 tensor whose Jacobi operators have positive trace at every nonzero tangent vector. -/
theorem positiveRicciInput
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 3)
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) :
    ∃ R : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
        TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Z x)) →
        ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x) ∧
      ∀ x (v : TangentSpace I x), v ≠ 0 →
        0 < LinearMap.trace ℝ (TangentSpace I x) (((R x).flip v).flip v) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  refine ⟨pointwiseCurvature cov, ?_, ?_⟩
  · intro X Y Z hX hY hZ x
    exact pointwiseCurvature_eq cov htor hmet x ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩
  · intro x v hv
    exact ricciQuadratic_pos (pointwiseCurvature cov x) hdim
      (pointwiseCurvature_skew cov x)
      (pointwiseCurvature_sectional_pos cov htor hpos x) v hv

end Submission.Obl.SphereFlow__connected_three_dimensional_rounding
