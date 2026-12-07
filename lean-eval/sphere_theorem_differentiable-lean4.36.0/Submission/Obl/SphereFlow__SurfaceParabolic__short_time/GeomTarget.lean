import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Charts

/-!
# The contract between the geometric identification and the assembly

`frozenExpr g₀ cov f X Y x` is the expression of the frozen statement (Hessian traced along the
orthonormal pair `X x, Y x`, minus the sectional curvature). `GeomData` packages, for every base
point `x₀`, smooth chart coefficients in `R2` coordinates for which the frozen expression equals the
chart formula of an elliptic operator minus a smooth chart function `Kc`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- The chart formula of a second-order operator in `R2` coordinates. -/
noncomputable def chartFormula (a : R2 → Fin 2 → Fin 2 → ℝ) (b : R2 → Fin 2 → ℝ) (g : R2 → ℝ)
    (y : R2) : ℝ :=
  ∑ j, ∑ l, a y j l * fderiv ℝ (fun y' => fderiv ℝ g y' (eb l)) y (eb j) +
    ∑ j, b y j * fderiv ℝ g y (eb j)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The expression of the frozen statement: the Hessian of `f` traced along `X x` and `Y x`, minus
the curvature term. -/
noncomputable def frozenExpr (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (f : M → ℝ)
    (X Y : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  ((mvfderiv I (fun y : M => mvfderiv I f y (X y)) x (X x) - mvfderiv I f x (cov X x (X x))) +
    (mvfderiv I (fun y : M => mvfderiv I f y (Y y)) x (Y x) - mvfderiv I f x (cov Y x (Y x)))) -
    g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)

variable [I.Boundaryless]

/-- Chart data identifying the frozen expression with an elliptic chart operator minus a smooth
curvature function, in the `R2`-valued chart `chR2 I hdim x₀` at every base point `x₀`. -/
structure GeomData (hdim : Module.finrank ℝ E = 2)
    (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) where
  a : M → R2 → Fin 2 → Fin 2 → ℝ
  b : M → R2 → Fin 2 → ℝ
  Kc : M → R2 → ℝ
  a_smooth : ∀ x₀ j l, ContDiffOn ℝ ∞ (fun y => a x₀ y j l) (chR2 I hdim x₀).target
  b_smooth : ∀ x₀ j, ContDiffOn ℝ ∞ (fun y => b x₀ y j) (chR2 I hdim x₀).target
  K_smooth : ∀ x₀, ContDiffOn ℝ ∞ (Kc x₀) (chR2 I hdim x₀).target
  a_symm : ∀ x₀ y j l, a x₀ y j l = a x₀ y l j
  a_pos : ∀ x₀, ∀ y ∈ (chR2 I hdim x₀).target, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 →
    0 < ∑ j, ∑ l, a x₀ y j l * ξ j * ξ l
  ident : ∀ x₀, ∀ x ∈ (chR2 I hdim x₀).source, ∀ f : M → ℝ,
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f →
    ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
    g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 →
    frozenExpr g₀ cov f X Y x =
      chartFormula (a x₀) (b x₀) (f ∘ (chR2 I hdim x₀).symm) (chR2 I hdim x₀ x) -
        Kc x₀ (chR2 I hdim x₀ x)

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
