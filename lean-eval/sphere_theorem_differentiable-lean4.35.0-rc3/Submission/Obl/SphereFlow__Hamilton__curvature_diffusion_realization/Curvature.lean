import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Frames
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Regularity
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

set_option linter.unusedSectionVars false

open Bundle Set Filter
open scoped Manifold ContDiff Topology Classical

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- Raising the last index of a four-linear curvature form. -/
noncomputable def raiseCovector (x : M) :
    (TangentSpace I x →ₗ[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm.toLinearEquiv.toLinearMap.comp
    LinearMap.toContinuousLinearMap.toLinearMap

theorem inner_raiseCovector (x : M) (l : TangentSpace I x →ₗ[ℝ] ℝ)
    (v : TangentSpace I x) : inner ℝ (raiseCovector x l) v = l v :=
  InnerProductSpace.toDual_symm_apply

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞] (htor : cov.torsion = 0)

/-- The curvature on smooth fields, as a pointwise vector-valued tensor. -/
noncomputable def pointCurvature (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun a :=
    { toFun := fun b => (raiseCovector x).comp
        (Submission.Obl.constant_curvature_sphere.curvatureForm cov htor x a b)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem pointCurvature_apply
    {X Y Z : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)))
    (hZ : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x))) (x : M) :
    pointCurvature cov htor x (X x) (Y x) (Z x) =
      LeanEval.Geometry.SphereTheorem.curv cov X Y Z x := by
  apply ext_inner_right ℝ
  intro w
  change inner ℝ (raiseCovector x
    (Submission.Obl.constant_curvature_sphere.curvatureForm cov htor x (X x) (Y x) (Z x))) w = _
  rw [inner_raiseCovector]
  exact Submission.Obl.constant_curvature_sphere.curvatureForm_apply cov htor hX hY hZ x w

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
