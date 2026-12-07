import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Geometry

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative D ∞]

/-- Raising the last index of the curvature form produces the pointwise
vector-valued curvature tensor. -/
noncomputable def curvatureVector (htor : D.torsion = 0) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x := by
  let L : (TangentSpace I x →ₗ[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x :=
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.toContinuousLinearMap :
        (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).toLinearMap
  let R := Submission.Obl.constant_curvature_sphere.curvatureForm D htor x
  refine LinearMap.mk₂ ℝ (fun a b => L.comp (R a b)) ?_ ?_ ?_ ?_
  · intro a b c
    ext d
    simp [map_add]
  · intro t a b
    ext c
    simp [map_smul]
  · intro a b c
    ext d
    simp [map_add]
  · intro t a b
    ext c
    simp [map_smul]

lemma curvatureVector_inner (htor : D.torsion = 0) (x : M)
    (a b c d : TangentSpace I x) :
    inner ℝ (curvatureVector D htor x a b c) d =
      Submission.Obl.constant_curvature_sphere.curvatureForm D htor x a b c d := by
  exact InnerProductSpace.toDual_symm_apply

lemma curvatureVector_apply (htor : D.torsion = 0)
    {X Y Z : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : M) :
    curvatureVector D htor x (X x) (Y x) (Z x) = curv D X Y Z x := by
  apply ext_inner_right ℝ
  intro w
  rw [curvatureVector_inner,
    Submission.Obl.constant_curvature_sphere.curvatureForm_apply D htor hX hY hZ x w]

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
