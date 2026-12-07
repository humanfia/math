import Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include htor hmet

lemma curv_inner_mixed_symm (U X Y : Fields I M) (x : M) :
    inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov U X Y x) (U x) =
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov U Y X x) (U x) := by
  by_cases hU : U x = 0
  · simp [hU]
  · rw [← curvature_eq cov htor, ← curvature_eq cov htor]
    change curvatureForm cov x U X Y U = curvatureForm cov x U Y X U
    have hc := curvatureForm_cyclic cov htor x U X Y U
    have hf := curvatureForm_first cov x Y U X U
    have hl := curvatureForm_last cov htor hmet U x hU X Y U U
    linarith

variable [T2Space M]

lemma tensor_inner_mixed_symm
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x)
    (x : M) (w u v : TangentSpace I x) :
    @inner ℝ (TangentSpace I x) _ (R x w u v) w =
      @inner ℝ (TangentSpace I x) _ (R x w v u) w := by
  obtain ⟨W, hW, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq w
  obtain ⟨X, hX, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u
  obtain ⟨Y, hY, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  rw [hR W X Y hW hX hY x, hR W Y X hW hY hX x]
  exact curv_inner_mixed_symm cov htor hmet ⟨W, hW⟩ ⟨X, hX⟩ ⟨Y, hY⟩ x

end Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge
