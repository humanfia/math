import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Algebra
import Submission.Seed.SphereBridge

set_option backward.isDefEq.respectTransparency false

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound

open Submission.Obl.SphereFlow__quarter_pinched_pic2

/-- Lower the output index of a trilinear map using the inner product. -/
noncomputable def lowerCurvature {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => (innerₗ V).comp (R a b))
    (fun a a' b => by ext c d; simp)
    (fun t a b => by ext c d; simp)
    (fun a b b' => by ext c d; simp)
    (fun t a b => by ext c d; simp)

lemma lowerCurvature_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (a b c d : V) :
    lowerCurvature R a b c d = inner ℝ (R a b c) d := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
  (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hR : ∀ X Y Z : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
    ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x)

omit [T2Space M] in
include hR htor in
lemma lowerCurvature_fields (x : M) (X Y Z W : Fields I M) :
    lowerCurvature (V := TangentSpace I x) (R x) (X x) (Y x) (Z x) (W x) =
      curvatureForm cov x X Y Z W := by
  erw [lowerCurvature_apply, hR X Y Z X.contMDiff Y.contMDiff Z.contMDiff x,
    curvatureForm_apply, curvature_eq cov htor]

include hR htor hmet in
/-- The tensor identified with connection curvature inherits all the algebraic symmetries. -/
lemma lowerCurvature_symmetries (x : M) :
    (∀ a b c d, lowerCurvature (V := TangentSpace I x) (R x) a b c d =
      -lowerCurvature (V := TangentSpace I x) (R x) b a c d) ∧
    (∀ a b c d, lowerCurvature (V := TangentSpace I x) (R x) a b c d =
      -lowerCurvature (V := TangentSpace I x) (R x) a b d c) ∧
    (∀ a b c d, lowerCurvature (V := TangentSpace I x) (R x) a b c d +
      lowerCurvature (V := TangentSpace I x) (R x) b c a d +
      lowerCurvature (V := TangentSpace I x) (R x) c a b d = 0) := by
  have heq := lowerCurvature_fields cov htor R hR x
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    obtain ⟨X, hX, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq a
    obtain ⟨Y, hY, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq b
    obtain ⟨Z, hZ, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq c
    obtain ⟨W, hW, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq d
    erw [heq ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ ⟨W, hW⟩,
      heq ⟨Y, hY⟩ ⟨X, hX⟩ ⟨Z, hZ⟩ ⟨W, hW⟩]
    exact curvatureForm_first cov x _ _ _ _
  · intro a b c d
    by_cases hc : c = 0
    · simp [hc]
    obtain ⟨X, hX, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq a
    obtain ⟨Y, hY, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq b
    obtain ⟨Z, hZ, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq c
    obtain ⟨W, hW, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq d
    erw [heq ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ ⟨W, hW⟩,
      heq ⟨X, hX⟩ ⟨Y, hY⟩ ⟨W, hW⟩ ⟨Z, hZ⟩]
    exact curvatureForm_last cov htor hmet ⟨Z, hZ⟩ x hc _ _ _ _
  · intro a b c d
    obtain ⟨X, hX, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq a
    obtain ⟨Y, hY, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq b
    obtain ⟨Z, hZ, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq c
    obtain ⟨W, hW, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq d
    erw [heq ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ ⟨W, hW⟩,
      heq ⟨Y, hY⟩ ⟨Z, hZ⟩ ⟨X, hX⟩ ⟨W, hW⟩,
      heq ⟨Z, hZ⟩ ⟨X, hX⟩ ⟨Y, hY⟩ ⟨W, hW⟩]
    exact curvatureForm_cyclic cov htor x _ _ _ _

include hR htor hmet in
/-- A sectional test-field bound gives the full pointwise tensor bound in the same metric. -/
lemma tensor_curvature_bound (K : ℝ)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
      inner ℝ (X x) (Y x) = 0 →
      |inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)| ≤ K)
    (x : M) (a b d e : TangentSpace I x) :
    |@inner ℝ (TangentSpace I x) _ (R x a b d) e| ≤
      (8 * |K|) * Real.sqrt (inner ℝ a a) * Real.sqrt (inner ℝ b b) *
        Real.sqrt (inner ℝ d d) * Real.sqrt (inner ℝ e e) := by
  obtain ⟨hf, hl, hc⟩ := lowerCurvature_symmetries cov htor hmet R hR x
  have hs (u v : TangentSpace I x) (hu : inner ℝ u u = 1)
      (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
      |lowerCurvature (V := TangentSpace I x) (R x) u v v u| ≤ |K| := by
    obtain ⟨X, hX, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u
    obtain ⟨Y, hY, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
    erw [lowerCurvature_apply, hR X Y Y hX hY hY x]
    exact (hsec X Y hX hY x hu hv huv).trans (le_abs_self K)
  have h := full_curvature_bound (V := TangentSpace I x) (lowerCurvature (R x))
    hf hl hc |K| (abs_nonneg K) hs a b d e
  simp only [norm_eq_sqrt_real_inner] at h
  exact h

end Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound
