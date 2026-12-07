import Submission.Obl.SphereFlow__PIC2__curvature_compact
import Submission.Obl.SphereFlow__connection_regularity

/-!
# The curvature tensor of a smooth Levi-Civita connection

The curvature `curv cov X Y Z x` of smooth fields depends only on `X x`, `Y x`, `Z x`
(`curvatureForm_congr` pairs it with every smooth field). Evaluating it on chosen smooth
extensions of tangent vectors therefore gives a trilinear map on each tangent space.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__curvature_compact

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A globally smooth vector field taking a prescribed value at `x`. -/
noncomputable def extField (x : M) (u : TangentSpace I x) : Fields I M :=
  ⟨Classical.choose (Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u),
    (Classical.choose_spec (Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u)).1⟩

omit [CompleteSpace E] in
@[simp] lemma extField_apply (x : M) (u : TangentSpace I x) : extField x u x = u :=
  (Classical.choose_spec (Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u)).2

variable [Nontrivial E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include htor hmet

/-- The curvature vector of smooth fields depends only on their values at the point. -/
lemma curvature_congr (x : M) {X Y Z X' Y' Z' : Fields I M}
    (hX : X x = X' x) (hY : Y x = Y' x) (hZ : Z x = Z' x) :
    curvature cov X Y Z x = curvature cov X' Y' Z' x := by
  apply ext_inner_right ℝ
  intro w
  have h := curvatureForm_congr cov htor hmet x hX hY hZ (rfl : extField x w x = extField x w x)
  simpa only [curvatureForm_apply, extField_apply] using h

/-- The curvature evaluated on smooth extensions of tangent vectors. -/
noncomputable def curvAt (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  curvature cov (extField x u) (extField x v) (extField x w) x

lemma curvAt_eq (x : M) (X Y Z : Fields I M) :
    curvAt cov x (X x) (Y x) (Z x) = curvature cov X Y Z x :=
  curvature_congr cov htor hmet x (by simp) (by simp) (by simp)

lemma curvAt_add_left (x : M) (u u' v w : TangentSpace I x) :
    curvAt cov x (u + u') v w = curvAt cov x u v w + curvAt cov x u' v w := by
  have h := curvAt_eq cov htor hmet x (extField x u + extField x u') (extField x v)
    (extField x w)
  simp only [ContMDiffSection.coe_add, Pi.add_apply, extField_apply] at h
  rw [h, curvature_add_left]
  simp only [ContMDiffSection.coe_add, Pi.add_apply]
  rfl

lemma curvAt_smul_left (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    curvAt cov x (c • u) v w = c • curvAt cov x u v w := by
  have h := curvAt_eq cov htor hmet x (c • extField x u) (extField x v) (extField x w)
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, extField_apply] at h
  rw [h, curvature_smul_left]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply]
  rfl

lemma curvAt_add_middle (x : M) (u v v' w : TangentSpace I x) :
    curvAt cov x u (v + v') w = curvAt cov x u v w + curvAt cov x u v' w := by
  have h := curvAt_eq cov htor hmet x (extField x u) (extField x v + extField x v')
    (extField x w)
  simp only [ContMDiffSection.coe_add, Pi.add_apply, extField_apply] at h
  rw [h, curvature_add_middle]
  simp only [ContMDiffSection.coe_add, Pi.add_apply]
  rfl

lemma curvAt_smul_middle (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    curvAt cov x u (c • v) w = c • curvAt cov x u v w := by
  have h := curvAt_eq cov htor hmet x (extField x u) (c • extField x v) (extField x w)
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, extField_apply] at h
  rw [h, curvature_smul_middle]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply]
  rfl

lemma curvAt_add_right (x : M) (u v w w' : TangentSpace I x) :
    curvAt cov x u v (w + w') = curvAt cov x u v w + curvAt cov x u v w' := by
  have h := curvAt_eq cov htor hmet x (extField x u) (extField x v)
    (extField x w + extField x w')
  simp only [ContMDiffSection.coe_add, Pi.add_apply, extField_apply] at h
  rw [h, curvature_add_right]
  simp only [ContMDiffSection.coe_add, Pi.add_apply]
  rfl

lemma curvAt_smul_right (x : M) (c : ℝ) (u v w : TangentSpace I x) :
    curvAt cov x u v (c • w) = c • curvAt cov x u v w := by
  have h := curvAt_eq cov htor hmet x (extField x u) (extField x v) (c • extField x w)
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, extField_apply] at h
  rw [h, curvature_smul_right]
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply]
  rfl

/-- The curvature of a smooth torsion-free compatible connection as a pointwise tensor. -/
theorem exists_curvTensor :
    ∃ Rt : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, Rt x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x := by
  refine ⟨fun x =>
    { toFun := fun u => LinearMap.mk₂ ℝ (fun v w => curvAt cov x u v w)
        (fun v v' w => curvAt_add_middle cov htor hmet x u v v' w)
        (fun c v w => curvAt_smul_middle cov htor hmet x c u v w)
        (fun v w w' => curvAt_add_right cov htor hmet x u v w w')
        (fun c v w => curvAt_smul_right cov htor hmet x c u v w)
      map_add' := fun u u' => by
        ext v w
        exact curvAt_add_left cov htor hmet x u u' v w
      map_smul' := fun c u => by
        ext v w
        exact curvAt_smul_left cov htor hmet x c u v w }, ?_⟩
  intro X Y Z hX hY hZ x
  have h := curvAt_eq cov htor hmet x ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩
  rw [curvature_eq cov htor] at h
  exact h

end Tensor

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M]

/-- The curvature tensor of the torsion-free connection compatible with a smooth metric. -/
theorem exists_curvTensor_of_metric (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg₀ : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) :
    ∃ Rt : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, Rt x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg₀, fun _ _ _ ↦ rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    Submission.SphereFlow.connection_regularity g₀ hg₀ cov htor hmet
  exact exists_curvTensor cov htor hmet

end Metric

end Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
