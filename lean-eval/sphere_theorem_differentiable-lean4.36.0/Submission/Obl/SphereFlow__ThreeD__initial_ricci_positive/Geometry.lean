import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__quarter_pinched_pic2

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov c₀ : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  [CovariantDerivative.ContMDiffCovariantDerivative c₀ ∞]

/-- Levi-Civita uniqueness identifies covariant differentiation on smooth fields. -/
lemma nabla_eq_of_leviCivita
    (hcov : cov.IsLeviCivitaConnection) (hc₀ : c₀.IsLeviCivitaConnection)
    (X Y : Fields I M) : nabla cov X Y = nabla c₀ X Y := by
  ext x
  exact hcov.uniqueness I hc₀ Y.mdifferentiableAt (X x)

/-- Smooth Levi-Civita representatives have the same curvature on smooth fields. -/
lemma curv_eq_of_leviCivita
    (hcov : cov.IsLeviCivitaConnection) (hc₀ : c₀.IsLeviCivitaConnection)
    (X Y Z : Fields I M) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv cov X Y Z x =
      LeanEval.Geometry.SphereTheorem.curv c₀ X Y Z x := by
  rw [← curvature_eq cov hcov.torsion, ← curvature_eq c₀ hc₀.torsion]
  have h : curvature cov X Y Z = curvature c₀ X Y Z := by
    simp only [curvature, bracket_apply, nabla_eq_of_leviCivita cov c₀ hcov hc₀]
  exact congrArg (fun W : Fields I M ↦ W x) h

end Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive
