import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry
import Submission.Obl.constant_curvature_sphere.MetricCurvature
import Submission.Obl.SphereFlow__connection_regularity.Metric

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Covariant derivative of curvature, on smooth vector fields. -/
noncomputable def dcurv (A X Y Z : Fields I M) : Fields I M :=
  nabla cov A (curvature cov X Y Z) - curvature cov (nabla cov A X) Y Z -
    curvature cov X (nabla cov A Y) Z - curvature cov X Y (nabla cov A Z)

/-- The second Bianchi identity follows from Jacobi for the torsion-free bracket. -/
lemma dcurv_bianchi (htor : cov.torsion = 0) (A X Y Z : Fields I M) :
    dcurv cov A X Y Z + dcurv cov X Y A Z + dcurv cov Y A X Z = 0 := by
  have h := congrArg (fun V : Fields I M => nabla cov V Z)
    (bracket_jacobi cov htor A X Y)
  simp only [bracket_apply, map_sub, map_add, LinearMap.sub_apply,
    LinearMap.add_apply] at h
  have h' := sub_eq_zero.mpr h.symm
  simp only [dcurv, curvature, bracket_apply, map_sub, LinearMap.sub_apply]
  convert h' using 1 <;> abel

/-- Directional differentiation as an additive map on smooth functions. -/
noncomputable def dir (A : Fields I M) : Scalars I M →+ Scalars I M where
  toFun := direction A
  map_zero' := by
    ext x
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (A x)) mvfderiv_zero
  map_add' := direction_add A

@[simp] lemma dir_apply (A : Fields I M) (f : Scalars I M) (x : M) :
    dir A f x = mvfderiv I f x (A x) := rfl

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The smooth scalar curvature pairing. -/
noncomputable def rm (X Y Z W : Fields I M) : Scalars I M :=
  pairing (curvature cov X Y Z) W

@[simp] lemma rm_apply (X Y Z W : Fields I M) (x : M) :
    rm cov X Y Z W x = curvatureForm cov x X Y Z W := rfl

lemma rm_first (X Y Z W : Fields I M) :
    rm cov X Y Z W = -rm cov Y X Z W := by
  ext x
  exact curvatureForm_first cov x X Y Z W

variable [T2Space M]

lemma rm_last (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (X Y Z W : Fields I M) : rm cov X Y Z W = -rm cov X Y W Z := by
  ext x
  simpa only [ContMDiffMap.coe_neg, Pi.neg_apply, rm_apply, curvatureForm_apply,
    curvature_eq cov htor] using
    Submission.Obl.constant_curvature_sphere.inner_curv_skew_last cov hmet htor
      X.contMDiff Y.contMDiff Z.contMDiff W.contMDiff x

lemma rm_pair (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (X Y Z W : Fields I M) : rm cov X Y Z W = rm cov Z W X Y := by
  ext x
  simpa only [rm_apply, curvatureForm_apply, curvature_eq cov htor] using
    Submission.Obl.constant_curvature_sphere.inner_curv_pair_symmetry cov hmet htor
      X.contMDiff Y.contMDiff Z.contMDiff W.contMDiff x

/-- The fully covariant derivative of the metric curvature tensor. -/
noncomputable def drm (A X Y Z W : Fields I M) : Scalars I M :=
  pairing (dcurv cov A X Y Z) W

lemma drm_eq (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (A X Y Z W : Fields I M) (x : M) :
    drm cov A X Y Z W x = dir A (rm cov X Y Z W) x -
      rm cov (nabla cov A X) Y Z W x - rm cov X (nabla cov A Y) Z W x -
      rm cov X Y (nabla cov A Z) W x - rm cov X Y Z (nabla cov A W) x := by
  have h := congrArg (fun f : Scalars I M => f x)
    (direction_pairing cov hmet A (curvature cov X Y Z) W)
  change mvfderiv I (rm cov X Y Z W) x (A x) =
    inner ℝ (nabla cov A (curvature cov X Y Z) x) (W x) +
      inner ℝ (curvature cov X Y Z x) (nabla cov A W x) at h
  simp only [drm, pairing_apply, dcurv, ContMDiffSection.coe_sub, Pi.sub_apply,
    inner_sub_left, dir_apply, rm_apply, curvatureForm_apply]
  linarith

lemma drm_first (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (A X Y Z W : Fields I M) (x : M) :
    drm cov A X Y Z W x = -drm cov A Y X Z W x := by
  simp only [drm_eq cov hmet]
  rw [rm_first cov X Y Z W, rm_first cov (nabla cov A X) Y Z W,
    rm_first cov X (nabla cov A Y) Z W, rm_first cov X Y (nabla cov A Z) W,
    rm_first cov X Y Z (nabla cov A W), map_neg]
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply]
  ring

lemma drm_last (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (A X Y Z W : Fields I M) (x : M) :
    drm cov A X Y Z W x = -drm cov A X Y W Z x := by
  simp only [drm_eq cov hmet]
  rw [rm_last cov htor hmet X Y Z W, rm_last cov htor hmet (nabla cov A X) Y Z W,
    rm_last cov htor hmet X (nabla cov A Y) Z W,
    rm_last cov htor hmet X Y (nabla cov A Z) W,
    rm_last cov htor hmet X Y Z (nabla cov A W), map_neg]
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply]
  ring

lemma drm_pair (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (A X Y Z W : Fields I M) (x : M) :
    drm cov A X Y Z W x = drm cov A Z W X Y x := by
  simp only [drm_eq cov hmet]
  rw [rm_pair cov htor hmet X Y Z W, rm_pair cov htor hmet (nabla cov A X) Y Z W,
    rm_pair cov htor hmet X (nabla cov A Y) Z W,
    rm_pair cov htor hmet X Y (nabla cov A Z) W,
    rm_pair cov htor hmet X Y Z (nabla cov A W)]
  ring

lemma drm_bianchi (htor : cov.torsion = 0) (A X Y Z W : Fields I M) (x : M) :
    drm cov A X Y Z W x + drm cov X Y A Z W x + drm cov Y A X Z W x = 0 := by
  have h := congrArg (fun V : Fields I M => inner ℝ (V x) (W x))
    (dcurv_bianchi cov htor A X Y Z)
  simpa only [drm, pairing_apply, ContMDiffSection.coe_add, Pi.add_apply, inner_add_left,
    ContMDiffSection.coe_zero, Pi.zero_apply, inner_zero_left] using h

end Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
