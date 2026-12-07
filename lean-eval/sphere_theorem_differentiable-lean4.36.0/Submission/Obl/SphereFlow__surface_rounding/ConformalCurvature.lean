import Submission.Obl.SphereFlow__surface_rounding.Conformal
import Submission.Obl.SphereFlow__surface_rounding.ConformalAlgebra

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Use the metric dual of the smooth field `A` in the conformal connection. -/
noncomputable def metricConformalConnection (A : Fields I M) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  conformalConnection RiemannianBundle.g cov
    (fun x => RiemannianBundle.g.inner x (A x)) A

lemma metricConformalConnection_apply (A X Y : Fields I M) (x : M) :
    metricConformalConnection cov A Y x (X x) = conformalNabla cov A X Y x := by
  change cov Y x (X x) + inner ℝ (A x) (Y x) • X x +
      inner ℝ (A x) (X x) • Y x - inner ℝ (Y x) (X x) • A x =
    cov Y x (X x) + inner ℝ (A x) (Y x) • X x +
      inner ℝ (A x) (X x) • Y x - inner ℝ (X x) (Y x) • A x
  rw [real_inner_comm (X x) (Y x)]

/-- On smooth fields the unbundled curvature in the challenge is exactly the
curvature computed from the conformal derivative on bundled fields. -/
theorem curv_metricConformalConnection
    (htor : cov.torsion = 0) (A X Y Z : Fields I M) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv (metricConformalConnection cov A) X Y Z x =
      (conformalNabla cov A X (conformalNabla cov A Y Z) -
        conformalNabla cov A Y (conformalNabla cov A X Z) -
        conformalNabla cov A (bracket cov X Y) Z) x := by
  have hYZ : (fun y => metricConformalConnection cov A Z y (Y y)) =
      (conformalNabla cov A Y Z : (y : M) → TangentSpace I y) :=
    funext fun y => metricConformalConnection_apply cov A Y Z y
  have hXZ : (fun y => metricConformalConnection cov A Z y (X y)) =
      (conformalNabla cov A X Z : (y : M) → TangentSpace I y) :=
    funext fun y => metricConformalConnection_apply cov A X Z y
  unfold LeanEval.Geometry.SphereTheorem.curv
  rw [hYZ, hXZ, ← bracket_eq cov htor X Y]
  simp only [metricConformalConnection_apply, ContMDiffSection.coe_sub, Pi.sub_apply]

/-- The sectional numerator for the explicit changed connection, still paired
with the original metric. -/
theorem metricConformalConnection_sectional
    (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (A X Y : Fields I M) (x : M)
    (hXX : inner ℝ (X x) (X x) = 1)
    (hYY : inner ℝ (Y x) (Y x) = 1)
    (hXY : inner ℝ (X x) (Y x) = 0) :
    inner ℝ (LeanEval.Geometry.SphereTheorem.curv (metricConformalConnection cov A)
      X Y Y x) (X x) = curvatureForm cov x X Y Y X -
      inner ℝ (nabla cov X A x) (X x) - inner ℝ (nabla cov Y A x) (Y x) +
      inner ℝ (A x) (X x) ^ 2 + inner ℝ (A x) (Y x) ^ 2 -
      inner ℝ (A x) (A x) := by
  rw [curv_metricConformalConnection cov htor]
  exact conformalNabla_sectional cov hmet A X Y x hXX hYY hXY

end Submission.Obl.SphereFlow__surface_rounding
