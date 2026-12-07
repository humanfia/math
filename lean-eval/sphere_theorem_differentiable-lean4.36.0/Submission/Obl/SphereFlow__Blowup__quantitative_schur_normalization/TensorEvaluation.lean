import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.GeometryAlgebra
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FrameRegularity

set_option linter.unusedSectionVars false

open Bundle Finset
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A smooth covariant tensor, expressed as a multilinear map over smooth functions. -/
abbrev SmoothTensor (k : ℕ) :=
  MultilinearMap (RingHom.id (Scalars I M)) (fun _ : Fin k => Fields I M) (Scalars I M)

variable {κ : Type} [Fintype κ]
  (F : SmoothSpanningFrame (I := I) (M := M) κ)

noncomputable def fieldCoefficients (X : Fields I M) (a : κ) : Scalars I M :=
  ⟨fun x => F.coefficients x (X x) a, F.smooth_coefficients a X⟩

lemma field_eq_coefficient_sum (X : Fields I M) :
    X = ∑ a, fieldCoefficients F X a • F.field a := by
  ext x
  change X x = Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.fieldEval x
    (∑ a, fieldCoefficients F X a • F.field a)
  rw [map_sum]
  exact (F.reconstruct x (X x)).symm

/-- Pointwise tensor evaluation is a finite-dimensional multilinear map. -/
noncomputable def pointTensor {k : ℕ} (T : SmoothTensor (I := I) (M := M) k) (x : M) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => TangentSpace I x) ℝ :=
  ∑ J : Fin k → κ, (T (fun i => F.field (J i)) x) •
    (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap
      (fun i => (LinearMap.proj (J i)).comp (F.coefficients x))

lemma pointTensor_apply {k : ℕ} (T : SmoothTensor (I := I) (M := M) k) (x : M)
    (v : Fin k → TangentSpace I x) :
    pointTensor F T x v =
      ∑ J : Fin k → κ, (T (fun i => F.field (J i)) x) * ∏ i, F.coefficients x (v i) (J i) := by
  simp [pointTensor, MultilinearMap.mkPiAlgebra_apply]

/-- A tensor on smooth sections agrees with its tangent-space evaluation. -/
lemma pointTensor_fields {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (X : Fin k → Fields I M) (x : M) :
    pointTensor F T x (fun i => X i x) = T X x := by
  classical
  have hX : X = fun i => ∑ a, fieldCoefficients F (X i) a • F.field a :=
    funext fun i => field_eq_coefficient_sum F (X i)
  have he : T X = ∑ J : Fin k → κ,
      (∏ i, fieldCoefficients F (X i) (J i)) • T (fun i => F.field (J i)) := by
    conv_lhs => rw [hX]
    rw [T.map_sum]
    apply Finset.sum_congr rfl
    intro J _
    exact T.map_smul_univ _ _
  rw [he, pointTensor_apply]
  change _ = (ContMDiffMap.evalRingHom x) (∑ J : Fin k → κ,
    (∏ i, fieldCoefficients F (X i) (J i)) * T (fun i => F.field (J i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [map_mul, map_prod]
  exact mul_comm _ _

include F in
/-- Smooth multilinear tensors depend only on the values of their arguments. -/
lemma smoothTensor_congr {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
    (X Y : Fin k → Fields I M) (x : M) (h : ∀ i, X i x = Y i x) :
    T X x = T Y x := by
  rw [← pointTensor_fields F T X x, ← pointTensor_fields F T Y x]
  congr 1
  funext i
  exact h i

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
