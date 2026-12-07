import Submission.Obl.SphereFlow__surface_rounding.Gaussian

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The product rule for the bundled covariant derivative. -/
lemma nabla_fmul (X Y : Fields I M) (f : Scalars I M) :
    nabla cov X (fmul f Y) = fmul f (nabla cov X Y) + fmul (direction X f) Y := by
  ext x
  change cov (fun y => f y • Y y) x (X x) =
    f x • cov Y x (X x) + mvfderiv I f x (X x) • Y x
  have h := cov.isCovariantDerivativeOnUniv.leibniz Y.mdifferentiableAt
    (f.contMDiff.mdifferentiable (by simp) x)
  exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (X x)) h

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The conformal connection on smooth fields, expressed without changing the
metric instance used to calculate the correction. -/
noncomputable def conformalNabla (A X Y : Fields I M) : Fields I M :=
  nabla cov X Y + fmul (pairing A Y) X + fmul (pairing A X) Y - fmul (pairing X Y) A

/-- The curvature correction on an orthonormal pair. The squared-gradient terms
cancel in dimension two; this lemma itself works in every dimension. -/
theorem conformalNabla_sectional
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (A X Y : Fields I M) (x : M)
    (hXX : inner ℝ (X x) (X x) = 1)
    (hYY : inner ℝ (Y x) (Y x) = 1)
    (hXY : inner ℝ (X x) (Y x) = 0) :
    inner ℝ ((conformalNabla cov A X (conformalNabla cov A Y Y) -
      conformalNabla cov A Y (conformalNabla cov A X Y) -
      conformalNabla cov A (bracket cov X Y) Y) x) (X x) =
    curvatureForm cov x X Y Y X - inner ℝ (nabla cov X A x) (X x) -
      inner ℝ (nabla cov Y A x) (Y x) + inner ℝ (A x) (X x) ^ 2 +
      inner ℝ (A x) (Y x) ^ 2 - inner ℝ (A x) (A x) := by
  simp only [conformalNabla, map_add, map_sub, nabla_fmul, direction_pairing cov hmet]
  simp only [curvatureForm_apply, curvature, bracket_apply,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    fmul_apply, pairing_apply, ContMDiffMap.coe_add, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hXX, hYY, hXY, real_inner_comm (X x) (Y x), real_inner_comm (A x) (X x)]
  ring

end Submission.Obl.SphereFlow__surface_rounding
