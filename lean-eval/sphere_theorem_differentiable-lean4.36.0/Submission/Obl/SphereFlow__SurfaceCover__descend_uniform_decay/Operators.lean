import Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay.LocalIsometry

/-! # Curvature and scalar Hessians under a local isometry -/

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

/-- Smooth scalar functions pull back by composition. -/
noncomputable def pullScalars : Scalars I M →ₗ[ℝ] Scalars J N where
  toFun f := ⟨f ∘ p, f.contMDiff.comp hp.contMDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pullScalars_apply (f : Scalars I M) (y : N) :
    pullScalars hp f y = f (p y) := rfl

theorem direction_natural (X : Fields I M) (f : Scalars I M) :
    direction (pullFields hp X) (pullScalars hp f) = pullScalars hp (direction X f) := by
  ext y
  exact mvfderiv_comp_pullFields hp X f f.contMDiff y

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

include hg hgN hiso htor htorN hmet hmetN

theorem pullFields_nabla (X Y : Fields I M) :
    pullFields hp (nabla c X Y) = nabla cN (pullFields hp X) (pullFields hp Y) := by
  ext y
  apply (hp.isInvertible_mfderiv (by simp) y).injective
  rw [mfderiv_pullFields]
  exact (connection_natural hp g hg gN hgN hiso c cN htor htorN hmet hmetN X Y y).symm

theorem pullFields_bracket (X Y : Fields I M) :
    pullFields hp (bracket c X Y) = bracket cN (pullFields hp X) (pullFields hp Y) := by
  simp only [bracket_apply, map_sub,
    pullFields_nabla hp g hg gN hgN hiso c cN htor htorN hmet hmetN]

theorem pullFields_curvature (X Y Z : Fields I M) :
    pullFields hp (curvature c X Y Z) =
      curvature cN (pullFields hp X) (pullFields hp Y) (pullFields hp Z) := by
  simp only [curvature, map_sub,
    pullFields_nabla hp g hg gN hgN hiso c cN htor htorN hmet hmetN,
    pullFields_bracket hp g hg gN hgN hiso c cN htor htorN hmet hmetN]

/-- Curvature intertwines with the differential of a local isometry. -/
theorem curvature_natural (X Y Z : Fields I M) (y : N) :
    mfderiv J I p y (LeanEval.Geometry.SphereTheorem.curv cN
      (pullFields hp X) (pullFields hp Y) (pullFields hp Z) y) =
      LeanEval.Geometry.SphereTheorem.curv c X Y Z (p y) := by
  have h := congrArg (fun U : Fields J N => mfderiv J I p y (U y))
    (pullFields_curvature hp g hg gN hgN hiso c cN htor htorN hmet hmetN X Y Z)
  rw [mfderiv_pullFields, curvature_eq c htor, curvature_eq cN htorN] at h
  exact h.symm

/-- Hessians of pulled-back functions intertwine with pulled-back fields. -/
theorem hessian_natural (f : Scalars I M) (X Y : Fields I M) :
    hessian cN (pullScalars hp f) (pullFields hp X) (pullFields hp Y) =
      pullScalars hp (hessian c f X Y) := by
  unfold hessian
  rw [map_sub, direction_natural, direction_natural,
    ← pullFields_nabla hp g hg gN hgN hiso c cN htor htorN hmet hmetN X Y,
    direction_natural]

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
