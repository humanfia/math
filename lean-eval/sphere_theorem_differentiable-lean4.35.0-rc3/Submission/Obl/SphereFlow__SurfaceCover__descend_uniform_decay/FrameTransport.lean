import Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay.Operators

/-! # Matching arbitrary fields on the cover to fields on the base -/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
open Submission.Obl.SphereFlow__surface_poisson_normalization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  {p : N → M} (hp : IsLocalDiffeomorph J I ∞ p)

/-- Extend the pushforward of the value of a field at one chosen point. -/
noncomputable def matchingField (_hp : IsLocalDiffeomorph J I ∞ p)
    (y : N) (X : Fields J N) : Fields I M :=
  smoothExtension (I := I) (p y) (mfderiv J I p y (X y))

@[simp] theorem matchingField_apply (y : N) (X : Fields J N) :
    matchingField hp y X (p y) = mfderiv J I p y (X y) :=
  smoothExtension_apply _ _

@[simp] theorem pullFields_matchingField (y : N) (X : Fields J N) :
    pullFields hp (matchingField hp y X) y = X y := by
  rw [pullFields_apply, matchingField_apply]
  exact (hp.isInvertible_mfderiv (by simp) y).inverse_apply_self _

variable
  (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
  (gN : RiemannianMetric (TangentSpace J : N → Type _)) (hgN : SmoothMetric gN)
  (hiso : ∀ y (u v : TangentSpace J y),
    gN.inner y u v = g.inner (p y) (mfderiv J I p y u) (mfderiv J I p y v))
  (c : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cN : CovariantDerivative J F (TangentSpace J : N → Type _))
  [c.ContMDiffCovariantDerivative ∞] [cN.ContMDiffCovariantDerivative ∞]
  (htor : c.torsion = 0) (htorN : cN.torsion = 0)
  (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
    (RiemannianBundle.mk g) c)
  (hmetN : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible F _ _ K _ J N _ _ _
    (RiemannianBundle.mk gN) cN)

include hiso in
theorem metric_matchingField (y : N) (X Y : Fields J N) :
    g.inner (p y) (matchingField hp y X (p y)) (matchingField hp y Y (p y)) =
      gN.inner y (X y) (Y y) := by
  rw [matchingField_apply, matchingField_apply, hiso]

include hg hgN hiso htor htorN hmet hmetN

/-- Curvature of arbitrary upstairs fields is computed using their matching base fields. -/
theorem curvature_matchingField (y : N) (X Y Z : Fields J N) :
    mfderiv J I p y (LeanEval.Geometry.SphereTheorem.curv cN X Y Z y) =
      LeanEval.Geometry.SphereTheorem.curv c
        (matchingField hp y X) (matchingField hp y Y) (matchingField hp y Z) (p y) := by
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN⟩
  let : IsContMDiffRiemannianBundle J ∞ F (TangentSpace J : N → Type _) :=
    ⟨gN.inner, hgN, fun _ _ _ => rfl⟩
  have heq : LeanEval.Geometry.SphereTheorem.curv cN X Y Z y =
      LeanEval.Geometry.SphereTheorem.curv cN
        (pullFields hp (matchingField hp y X)) (pullFields hp (matchingField hp y Y))
        (pullFields hp (matchingField hp y Z)) y := by
    rw [← pointwiseCurvature_eq cN htorN hmetN,
      ← pointwiseCurvature_eq cN htorN hmetN]
    simp only [pullFields_matchingField]
    rfl
  rw [heq]
  exact curvature_natural hp g hg gN hgN hiso c cN htor htorN hmet hmetN _ _ _ y

theorem sectional_matchingField (y : N) (X Y : Fields J N) :
    gN.inner y (LeanEval.Geometry.SphereTheorem.curv cN X Y Y y) (X y) =
      g.inner (p y) (LeanEval.Geometry.SphereTheorem.curv c
        (matchingField hp y X) (matchingField hp y Y) (matchingField hp y Y) (p y))
        (matchingField hp y X (p y)) := by
  rw [hiso, matchingField_apply,
    curvature_matchingField hp g hg gN hgN hiso c cN htor htorN hmet hmetN]

include hp in
/-- Strictly positive sectional curvature lifts under a local isometry. -/
theorem positive_curvature_lift
    (hK : ∀ X Y : Fields I M, ∀ x,
      g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
      g.inner x (X x) (Y x) = 0 →
      0 < g.inner x (LeanEval.Geometry.SphereTheorem.curv c X Y Y x) (X x)) :
    ∀ X Y : Fields J N, ∀ y,
      gN.inner y (X y) (X y) = 1 → gN.inner y (Y y) (Y y) = 1 →
      gN.inner y (X y) (Y y) = 0 →
      0 < gN.inner y (LeanEval.Geometry.SphereTheorem.curv cN X Y Y y) (X y) := by
  intro X Y y hXX hYY hXY
  rw [sectional_matchingField hp g hg gN hgN hiso c cN htor htorN hmet hmetN]
  apply hK (matchingField hp y X) (matchingField hp y Y) (p y)
  · exact (metric_matchingField hp g gN hiso y X X).trans hXX
  · exact (metric_matchingField hp g gN hiso y Y Y).trans hYY
  · exact (metric_matchingField hp g gN hiso y X Y).trans hXY

variable [Nontrivial F]

/-- The Hessian of a lifted scalar function only uses the values of the upstairs fields. -/
theorem hessian_matchingField (f : Scalars I M) (y : N) (X Y : Fields J N) :
    hessian cN (pullScalars hp f) X Y y =
      hessian c f (matchingField hp y X) (matchingField hp y Y) (p y) := by
  calc
    _ = hessian cN (pullScalars hp f)
        (pullFields hp (matchingField hp y X)) (pullFields hp (matchingField hp y Y)) y :=
      hessian_congr cN htorN (pullScalars hp f) X Y _ _ y
        (pullFields_matchingField hp y X).symm (pullFields_matchingField hp y Y).symm
    _ = _ := congrArg (fun a : Scalars J N => a y)
      (hessian_natural hp g hg gN hgN hiso c cN htor htorN hmet hmetN
        f (matchingField hp y X) (matchingField hp y Y))

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
