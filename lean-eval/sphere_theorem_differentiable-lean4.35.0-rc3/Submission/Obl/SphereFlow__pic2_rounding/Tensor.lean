import Submission.Obl.SphereFlow__pic2_rounding.Pointwise

/-!
The symmetries of the smooth-field curvature form imply that its value depends only
on the four tangent vectors at the evaluation point. In particular, the pullback
along a linear smooth extension is independent of the extension.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBundle : RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Last-pair skew symmetry does not require a separately chosen nonzero field. -/
theorem curvatureForm_last_skew (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = -curvatureForm cov x X Y W Z := by
  by_cases hW : W x = 0
  · by_cases hZ : Z x = 0
    · simp only [curvatureForm_apply, hW, hZ, inner_zero_right, neg_zero]
    · exact curvatureForm_last cov htor hmet Z x hZ X Y Z W
  · exact curvatureForm_last cov htor hmet W x hW X Y Z W

/-- Interchanging the two pairs preserves the curvature form. -/
theorem curvatureForm_pairs (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = curvatureForm cov x Z W X Y :=
  pair_exchange (curvatureForm cov x) (curvatureForm_first cov x)
    (curvatureForm_last_skew cov htor hmet x) (curvatureForm_cyclic cov htor x) X Y Z W

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The last slot of the curvature form is pointwise by its definition. -/
theorem curvatureForm_congr_last (x : M) (X Y Z W W' : Fields I M)
    (hW : W x = W' x) :
    curvatureForm cov x X Y Z W = curvatureForm cov x X Y Z W' := by
  change inner ℝ (curvature cov X Y Z x) (W x) =
    inner ℝ (curvature cov X Y Z x) (W' x)
  rw [hW]

/-- Tensoriality in all four slots follows from the curvature symmetries. -/
theorem curvatureForm_congr (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z W X' Y' Z' W' : Fields I M)
    (hX : X x = X' x) (hY : Y x = Y' x) (hZ : Z x = Z' x) (hW : W x = W' x) :
    curvatureForm cov x X Y Z W = curvatureForm cov x X' Y' Z' W' := by
  have hthird (A B C C' D : Fields I M) (hC : C x = C' x) :
      curvatureForm cov x A B C D = curvatureForm cov x A B C' D := by
    rw [curvatureForm_last_skew cov htor hmet x A B C D,
      curvatureForm_last_skew cov htor hmet x A B C' D,
      curvatureForm_congr_last cov x A B D C C' hC]
  calc
    curvatureForm cov x X Y Z W = curvatureForm cov x Z W X Y :=
      curvatureForm_pairs cov htor hmet x X Y Z W
    _ = curvatureForm cov x Z W X' Y := hthird Z W X X' Y hX
    _ = curvatureForm cov x Z W X' Y' := curvatureForm_congr_last cov x Z W X' Y Y' hY
    _ = curvatureForm cov x X' Y' Z W := curvatureForm_pairs cov htor hmet x Z W X' Y'
    _ = curvatureForm cov x X' Y' Z' W := hthird X' Y' Z Z' W hZ
    _ = curvatureForm cov x X' Y' Z' W' := curvatureForm_congr_last cov x X' Y' Z' W W' hW

/-- A pullback of curvature along a right inverse computes the curvature of any
smooth fields with the specified values. -/
theorem pulledCurvatureForm_eq (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M) (hS : ∀ v, S v x = v)
    (X Y Z W : Fields I M) :
    pulledCurvatureForm cov x S ![X x, Y x, Z x, W x] = curvatureForm cov x X Y Z W := by
  rw [pulledCurvatureForm_quad]
  exact curvatureForm_congr cov htor hmet x _ _ _ _ X Y Z W
    (hS _) (hS _) (hS _) (hS _)

/-- Different linear smooth extensions give exactly the same continuous four-form. -/
theorem pulledCurvatureForm_independent (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (S T : TangentSpace I x →ₗ[ℝ] Fields I M)
    (hS : ∀ v, S v x = v) (hT : ∀ v, T v x = v) :
    pulledCurvatureForm cov x S = pulledCurvatureForm cov x T := by
  ext U
  change curvatureForm cov x (S (U 0)) (S (U 1)) (S (U 2)) (S (U 3)) =
    curvatureForm cov x (T (U 0)) (T (U 1)) (T (U 2)) (T (U 3))
  exact curvatureForm_congr cov htor hmet x _ _ _ _ _ _ _ _
    ((hS _).trans (hT _).symm) ((hS _).trans (hT _).symm)
    ((hS _).trans (hT _).symm) ((hS _).trans (hT _).symm)

variable [T2Space M]

/-- The vector-valued curvature on smooth fields depends only on their values at the point. -/
theorem curvature_congr (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z X' Y' Z' : Fields I M)
    (hX : X x = X' x) (hY : Y x = Y' x) (hZ : Z x = Z' x) :
    curvature cov X Y Z x = curvature cov X' Y' Z' x := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨W, hW, hWx⟩ :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) w
  have h := curvatureForm_congr cov htor hmet x X Y Z ⟨W, hW⟩
    X' Y' Z' ⟨W, hW⟩ hX hY hZ rfl
  change inner ℝ (curvature cov X Y Z x) (W x) =
    inner ℝ (curvature cov X' Y' Z' x) (W x) at h
  simpa only [hWx] using h

end Submission.Obl.SphereFlow__pic2_rounding
