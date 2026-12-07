import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__PIC2__curvature_compact

/-!
Geometric preparation for classical Ricci flow. A smooth metric supplies a smooth
Levi-Civita connection and a pointwise trilinear curvature representative. These
constructions do not assert existence of a solution to the evolution equation.
-/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Smoothness of a metric, with the bundle model used by the frozen theorem. -/
def SmoothMetric (g : RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))

/-- Evaluation of a globally smooth vector field at a point. -/
def fieldEval (x : M) : Fields I M →ₗ[ℝ] E where
  toFun X := X x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma fieldEval_surjective (x : M) : Function.Surjective (fieldEval (I := I) x) := by
  intro v
  obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
    (I := I) (x := x) v
  exact ⟨⟨X, hX⟩, hXx⟩

/-- A linear choice of smooth extensions of vectors at one fixed point. -/
noncomputable def smoothExtension (x : M) : E →ₗ[ℝ] Fields I M :=
  Classical.choose ((fieldEval (I := I) x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fieldEval_surjective x)))

@[simp] lemma smoothExtension_apply (x : M) (v : E) :
    smoothExtension (I := I) x v x = v := by
  have h := Classical.choose_spec ((fieldEval (I := I) x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fieldEval_surjective x)))
  exact congrArg (fun f : E →ₗ[ℝ] E => f v) h

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Curvature evaluated on the fixed linear extensions. -/
noncomputable def pointwiseCurvature (x : M) : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun w => curvature cov (smoothExtension x u)
            (smoothExtension x v) (smoothExtension x w) x
          map_add' := by
            intro w w'
            simp only [map_add, curvature_add_right, ContMDiffSection.coe_add, Pi.add_apply]; rfl
          map_smul' := by
            intro a w
            simp only [map_smul, curvature_smul_right, ContMDiffSection.coe_smul,
              Pi.smul_apply, RingHom.id_apply]; rfl }
      map_add' := by
        intro v v'
        ext w
        simp only [map_add, curvature_add_middle, ContMDiffSection.coe_add, Pi.add_apply,
          LinearMap.add_apply, LinearMap.coe_mk]; rfl
      map_smul' := by
        intro a v
        ext w
        simp only [map_smul, curvature_smul_middle, ContMDiffSection.coe_smul,
          Pi.smul_apply, RingHom.id_apply, LinearMap.smul_apply,
          LinearMap.coe_mk]; rfl }
  map_add' := by
    intro u u'
    ext v w
    simp only [map_add, curvature_add_left, ContMDiffSection.coe_add, Pi.add_apply,
      LinearMap.add_apply, LinearMap.coe_mk]; rfl
  map_smul' := by
    intro a u
    ext v w
    simp only [map_smul, curvature_smul_left, ContMDiffSection.coe_smul,
      Pi.smul_apply, RingHom.id_apply, LinearMap.smul_apply,
      LinearMap.coe_mk]; rfl

section Metric

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- For a Levi-Civita connection this representative agrees with curvature on all
smooth fields, independently of the extensions chosen at the point. -/
lemma pointwiseCurvature_eq (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (X Y Z : Fields I M) (x : M) :
    pointwiseCurvature cov x (X x) (Y x) (Z x) =
      LeanEval.Geometry.SphereTheorem.curv cov X Y Z x := by
  rcases subsingleton_or_nontrivial E with h | h
  · exact Subsingleton.elim _ _
  · change curvature cov (smoothExtension x (X x)) (smoothExtension x (Y x))
        (smoothExtension x (Z x)) x = _
    rw [← curvature_eq cov htor X Y Z x]
    apply ext_inner_right ℝ
    intro w
    obtain ⟨W, hW, hWx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
      (I := I) (x := x) w
    rw [← hWx]
    change curvatureForm cov x (smoothExtension x (X x)) (smoothExtension x (Y x))
      (smoothExtension x (Z x)) ⟨W, hW⟩ = curvatureForm cov x X Y Z ⟨W, hW⟩
    exact Submission.Obl.SphereFlow__PIC2__curvature_compact.curvatureForm_congr
      cov htor hmet x (smoothExtension_apply (I := I) x (X x))
      (smoothExtension_apply (I := I) x (Y x)) (smoothExtension_apply (I := I) x (Z x)) rfl

end Metric

/-- The pointwise representative of curvature on smooth fields is unique. -/
lemma curvature_representative_unique
    (R S : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ X Y Z : Fields I M, ∀ x,
      R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x)
    (hS : ∀ X Y Z : Fields I M, ∀ x,
      S x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x) :
    R = S := by
  funext x
  ext u v w
  simpa only [smoothExtension_apply] using
    (hR (smoothExtension x u) (smoothExtension x v) (smoothExtension x w) x).trans
      (hS (smoothExtension x u) (smoothExtension x v) (smoothExtension x w) x).symm

section Existence

variable [I.Boundaryless] [CompactSpace M]

/-- All geometric witnesses in the flow statement exist for each smooth metric.
Only the time evolution is an additional analytic requirement. -/
theorem exists_connection_curvature
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g) :
    ∃ (c : CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      c.ContMDiffCovariantDerivative ∞ ∧ c.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk g) c ∧
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv c X Y Z x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  let c := CovariantDerivative.leviCivitaConnection I M
  have htor : c.torsion = 0 := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
  have hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible c :=
    Submission.Seed.SphereBridge.isMetricCompatible_leviCivitaConnection
  have hc : c.ContMDiffCovariantDerivative ∞ :=
    Submission.SphereFlow.connection_regularity g hg c htor hmet
  refine ⟨c, pointwiseCurvature c, hc, htor, hmet, ?_⟩
  intro X Y Z hX hY hZ x
  exact pointwiseCurvature_eq c htor hmet ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ x

end Existence

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
