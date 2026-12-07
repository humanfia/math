import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__quarter_pinched_pic2

/-!
Pointwise curvature on a smooth Riemannian manifold. The metric curvature symmetries
move any argument to the final slot, where dependence on the value at a point is
immediate. Thus the smooth-field identities already in the accepted library imply
pointwise tensoriality, without needing a second local-frame argument.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__connected_three_dimensional_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Evaluation of a globally smooth vector field is a linear map. -/
def fieldEvaluation (x : M) : Fields I M →ₗ[ℝ] TangentSpace I x where
  toFun X := X x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompleteSpace E] in
lemma fieldEvaluation_surjective (x : M) : Function.Surjective (fieldEvaluation (I := I) x) := by
  intro v
  obtain ⟨X, hX, hx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  exact ⟨⟨X, hX⟩, hx⟩

/-- A linear choice of smooth extensions at a fixed point. -/
noncomputable def extendTangent (x : M) : TangentSpace I x →ₗ[ℝ] Fields I M :=
  Classical.choose ((fieldEvaluation (I := I) x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fieldEvaluation_surjective x)))

omit [CompleteSpace E] in
@[simp] lemma extendTangent_at (x : M) (v : TangentSpace I x) :
    extendTangent x v x = v := by
  have h := Classical.choose_spec ((fieldEvaluation (I := I) x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fieldEvaluation_surjective x)))
  exact LinearMap.congr_fun h v

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

omit [T2Space M] in
lemma curvatureForm_last_symmetry (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = -curvatureForm cov x X Y W Z := by
  by_cases hZ : Z x = 0
  · by_cases hW : W x = 0
    · simp [curvatureForm_apply, hZ, hW]
    · exact curvatureForm_last cov htor hmet W x hW X Y Z W
  · exact curvatureForm_last cov htor hmet Z x hZ X Y Z W

omit [T2Space M] in
lemma curvatureForm_pair_symmetry (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = curvatureForm cov x Z W X Y :=
  pair_exchange (curvatureForm cov x) (curvatureForm_first cov x)
    (curvatureForm_last_symmetry cov htor hmet x) (curvatureForm_cyclic cov htor x) X Y Z W

omit [T2Space M] in
/-- Curvature paired with a fourth field depends only on all four values at the point. -/
lemma curvatureForm_pointwise (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z W X' Y' Z' W' : Fields I M)
    (hX : X x = X' x) (hY : Y x = Y' x) (hZ : Z x = Z' x) (hW : W x = W' x) :
    curvatureForm cov x X Y Z W = curvatureForm cov x X' Y' Z' W' := by
  have last (A B C D D' : Fields I M) (h : D x = D' x) :
      curvatureForm cov x A B C D = curvatureForm cov x A B C D' := by
    simp only [curvatureForm_apply, h]
  have third (A B C C' D : Fields I M) (h : C x = C' x) :
      curvatureForm cov x A B C D = curvatureForm cov x A B C' D := by
    rw [curvatureForm_last_symmetry cov htor hmet x A B C D,
      curvatureForm_last_symmetry cov htor hmet x A B C' D, last A B D C C' h]
  calc
    curvatureForm cov x X Y Z W = curvatureForm cov x Z W X Y :=
      curvatureForm_pair_symmetry cov htor hmet x X Y Z W
    _ = curvatureForm cov x Z W X' Y := third Z W X X' Y hX
    _ = curvatureForm cov x Z W X' Y' := last Z W X' Y Y' hY
    _ = curvatureForm cov x X' Y' Z W :=
      curvatureForm_pair_symmetry cov htor hmet x Z W X' Y'
    _ = curvatureForm cov x X' Y' Z' W := third X' Y' Z Z' W hZ
    _ = curvatureForm cov x X' Y' Z' W' := last X' Y' Z' W W' hW

/-- Curvature on smooth fields depends only on their pointwise values. -/
lemma curvature_pointwise (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z X' Y' Z' : Fields I M)
    (hX : X x = X' x) (hY : Y x = Y' x) (hZ : Z x = Z' x) :
    curvature cov X Y Z x = curvature cov X' Y' Z' x := by
  apply ext_inner_right ℝ
  intro w
  let W := extendTangent x w
  have hw : W x = w := extendTangent_at x w
  have h := curvatureForm_pointwise cov htor hmet x X Y Z W X' Y' Z' W hX hY hZ rfl
  simpa only [curvatureForm_apply, hw] using h

/-- The curvature tensor on a tangent space, constructed from smooth extensions. -/
noncomputable def pointwiseCurvature (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ curvature cov (extendTangent x u) (extendTangent x v)
            (extendTangent x w) x
          map_add' := by intros; simp [curvature_add_right]
          map_smul' := by intros; simp [curvature_smul_right] }
      map_add' := by intros; ext; simp [curvature_add_middle]
      map_smul' := by intros; ext; simp [curvature_smul_middle] }
  map_add' := by intros; ext; simp [curvature_add_left]
  map_smul' := by intros; ext; simp [curvature_smul_left]

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
@[simp] lemma pointwiseCurvature_apply (x : M) (u v w : TangentSpace I x) :
    pointwiseCurvature cov x u v w =
      curvature cov (extendTangent x u) (extendTangent x v) (extendTangent x w) x := rfl

lemma pointwiseCurvature_eq (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (X Y Z : Fields I M) :
    pointwiseCurvature cov x (X x) (Y x) (Z x) =
      LeanEval.Geometry.SphereTheorem.curv cov X Y Z x := by
  rw [pointwiseCurvature_apply, ← curvature_eq cov htor]
  exact curvature_pointwise cov htor hmet x _ _ _ X Y Z
    (extendTangent_at x _) (extendTangent_at x _) (extendTangent_at x _)

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- Agreement with curvature on smooth fields determines the tangent tensor uniquely. -/
lemma pointwiseCurvature_unique (htor : cov.torsion = 0)
    (x : M) (R : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hR : ∀ X Y Z : Fields I M,
      R (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x) :
    R = pointwiseCurvature cov x := by
  ext u v w
  have h := hR (extendTangent x u) (extendTangent x v) (extendTangent x w)
  simpa only [extendTangent_at, pointwiseCurvature_apply, curvature_eq cov htor] using h

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma pointwiseCurvature_skew (x : M) (u v w : TangentSpace I x) :
    pointwiseCurvature cov x u v w = -pointwiseCurvature cov x v u w := by
  simp only [pointwiseCurvature_apply, curvature_skew cov (extendTangent x u)]
  rfl

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
lemma pointwiseCurvature_bianchi (htor : cov.torsion = 0)
    (x : M) (u v w : TangentSpace I x) :
    pointwiseCurvature cov x u v w + pointwiseCurvature cov x v w u +
      pointwiseCurvature cov x w u v = 0 := by
  exact congrArg (fun X : Fields I M ↦ X x)
    (curvature_bianchi cov htor (extendTangent x u) (extendTangent x v) (extendTangent x w))

lemma pointwiseCurvature_metric_skew (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (pointwiseCurvature cov x u v w) z =
      -inner ℝ (pointwiseCurvature cov x u v z) w := by
  have h := curvatureForm_last_symmetry cov htor hmet x
    (extendTangent x u) (extendTangent x v) (extendTangent x w) (extendTangent x z)
  simpa only [pointwiseCurvature_apply, curvatureForm_apply, extendTangent_at] using h

lemma pointwiseCurvature_pair_symmetry (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (pointwiseCurvature cov x u v w) z =
      inner ℝ (pointwiseCurvature cov x w z u) v := by
  have h := curvatureForm_pair_symmetry cov htor hmet x
    (extendTangent x u) (extendTangent x v) (extendTangent x w) (extendTangent x z)
  simpa only [pointwiseCurvature_apply, curvatureForm_apply, extendTangent_at] using h

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The hypothesis on smooth orthonormal fields is positivity on each tangent plane. -/
lemma pointwiseCurvature_sectional_pos (htor : cov.torsion = 0)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Y x)) →
      ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 →
        0 < inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    (x : M) (u v : TangentSpace I x)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    0 < inner ℝ (pointwiseCurvature cov x u v v) u := by
  have h := hpos (extendTangent x u) (extendTangent x v)
    (extendTangent x u).contMDiff (extendTangent x v).contMDiff x
    (by simpa using hu) (by simpa using hv) (by simpa using huv)
  simpa only [pointwiseCurvature_apply, curvature_eq cov htor, extendTangent_at] using h

end Submission.Obl.SphereFlow__connected_three_dimensional_rounding
