import Submission.Obl.SphereFlow__pic2_rounding.TensorDerivative
import Submission.Obl.SphereFlow__pic2_rounding.Tensor

/-! Curvature and its first two covariant derivatives in the static tensor API. -/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

noncomputable def staticCurvatureEvaluation :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => Fields I M) (Scalars I M) :=
  MultilinearMap.mk' (fun X => rm cov (X 0) (X 1) (X 3) (X 2))
    (by
      intro X i U V
      ext x
      simp only [rm_apply]
      fin_cases i <;> simp [Function.update, map_add])
    (by
      intro X i a U
      ext x
      simp only [rm_apply]
      fin_cases i <;> simp [Function.update, map_smul])

/-- The curvature convention used in the frozen six-field hypothesis. -/
noncomputable def staticCurvatureTensor (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov) :
    SmoothTensor (I := I) (M := M) 4 where
  eval := staticCurvatureEvaluation cov
  tensorial := by
    intro x X Y h
    exact curvatureForm_congr cov htor hmet x
      (X 0) (X 1) (X 3) (X 2) (Y 0) (Y 1) (Y 3) (Y 2)
      (h 0) (h 1) (h 3) (h 2)

theorem staticCurvatureTensor_eval (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (X : Fin 4 → Fields I M) (x : M) :
    (staticCurvatureTensor cov htor hmet).eval X x =
      rm cov (X 0) (X 1) (X 3) (X 2) x := rfl

/-- Unbundled curvature and derivative expressions, retaining the slot order
of the six-field bound. -/
noncomputable def staticRawR (X Y Z W : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y W x) (Z x)

noncomputable def staticRawDR (V X Y Z W : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (staticRawR cov X Y Z W) x (V x)
    - staticRawR cov (fun y => cov X y (V y)) Y Z W x
    - staticRawR cov X (fun y => cov Y y (V y)) Z W x
    - staticRawR cov X Y (fun y => cov Z y (V y)) W x
    - staticRawR cov X Y Z (fun y => cov W y (V y)) x

noncomputable def staticRawDDR (U V X Y Z W : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (staticRawDR cov V X Y Z W) x (U x)
    - staticRawDR cov (fun y => cov V y (U y)) X Y Z W x
    - staticRawDR cov V (fun y => cov X y (U y)) Y Z W x
    - staticRawDR cov V X (fun y => cov Y y (U y)) Z W x
    - staticRawDR cov V X Y (fun y => cov Z y (U y)) W x
    - staticRawDR cov V X Y Z (fun y => cov W y (U y)) x

variable (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include htor in
lemma staticRawR_eq (X Y Z W : Fields I M) :
    staticRawR cov X Y Z W = rm cov X Y W Z := by
  funext x
  rw [rm_apply, curvatureForm_apply, curvature_eq cov htor]
  rfl

lemma staticCurvatureTensor_raw (X : Fin 4 → Fields I M) :
    ((staticCurvatureTensor cov htor hmet).eval X : M → ℝ) =
      staticRawR cov (X 0) (X 1) (X 2) (X 3) :=
  (staticRawR_eq cov htor _ _ _ _).symm

variable [CompactSpace M]

noncomputable def staticCurvatureDTensor : SmoothTensor (I := I) (M := M) 5 :=
  (staticCurvatureTensor cov htor hmet).covariantDerivative cov

noncomputable def staticCurvatureDDTensor : SmoothTensor (I := I) (M := M) 6 :=
  (staticCurvatureDTensor cov htor hmet).covariantDerivative cov

theorem staticCurvatureTensor_isDerivative :
    (staticCurvatureTensor cov htor hmet).IsDerivative cov
      (staticCurvatureDTensor cov htor hmet) :=
  SmoothTensor.isDerivative_covariantDerivative cov _

theorem staticCurvatureDTensor_isDerivative :
    (staticCurvatureDTensor cov htor hmet).IsDerivative cov
      (staticCurvatureDDTensor cov htor hmet) :=
  SmoothTensor.isDerivative_covariantDerivative cov _

theorem staticCurvatureDTensor_raw (X : Fin 5 → Fields I M) :
    ((staticCurvatureDTensor cov htor hmet).eval X : M → ℝ) =
      staticRawDR cov (X 0) (X 1) (X 2) (X 3) (X 4) := by
  classical
  have h := (staticCurvatureTensor cov htor hmet).covariantDerivative_cons cov
    (X 0) (Fin.tail X)
  rw [Fin.cons_self_tail] at h
  funext x
  have hx := congrArg (fun f : Scalars I M => f x) h
  change (staticCurvatureDTensor cov htor hmet).eval X x =
    mvfderiv I ((staticCurvatureTensor cov htor hmet).eval (Fin.tail X)) x (X 0 x) -
      (ContMDiffMap.evalRingHom x) (∑ i,
        (staticCurvatureTensor cov htor hmet).eval (update (Fin.tail X) i
          (nabla cov (X 0) (Fin.tail X i)))) at hx
  rw [map_sum] at hx
  have heval (f : Scalars I M) : (ContMDiffMap.evalRingHom x) f = f x := rfl
  simp only [heval] at hx
  rw [hx, staticCurvatureTensor_raw]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [staticCurvatureTensor_eval, Fin.tail, Fin.succ_zero_eq_one]
  have hnabla (A B : Fields I M) :
      (nabla cov A B : (x : M) → TangentSpace I x) = fun y => cov B y (A y) := rfl
  simp [staticRawDR, staticRawR, Function.update, Fin.tail, rm_apply,
    curvatureForm_apply, curvature_eq cov htor, nabla_apply, hnabla]
  ring


theorem staticCurvatureDTensor_raw_apply (X : Fin 5 → Fields I M) (x : M) :
    (staticCurvatureDTensor cov htor hmet).eval X x =
      staticRawDR cov (X 0) (X 1) (X 2) (X 3) (X 4) x :=
  congrFun (staticCurvatureDTensor_raw cov htor hmet X) x

theorem staticCurvatureDDTensor_raw (X : Fin 6 → Fields I M) :
    ((staticCurvatureDDTensor cov htor hmet).eval X : M → ℝ) =
      staticRawDDR cov (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) := by
  classical
  have h := (staticCurvatureDTensor cov htor hmet).covariantDerivative_cons cov
    (X 0) (Fin.tail X)
  rw [Fin.cons_self_tail] at h
  funext x
  have hx := congrArg (fun f : Scalars I M => f x) h
  change (staticCurvatureDDTensor cov htor hmet).eval X x =
    mvfderiv I ((staticCurvatureDTensor cov htor hmet).eval (Fin.tail X)) x (X 0 x) -
      (ContMDiffMap.evalRingHom x) (∑ i,
        (staticCurvatureDTensor cov htor hmet).eval (update (Fin.tail X) i
          (nabla cov (X 0) (Fin.tail X i)))) at hx
  rw [map_sum] at hx
  have heval (f : Scalars I M) : (ContMDiffMap.evalRingHom x) f = f x := rfl
  simp only [heval] at hx
  rw [hx, staticCurvatureDTensor_raw]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [staticCurvatureDTensor_raw_apply]
  have hnabla (A B : Fields I M) :
      (nabla cov A B : (x : M) → TangentSpace I x) = fun y => cov B y (A y) := rfl
  simp [staticRawDDR, Fin.tail, Function.update, hnabla]
  ring

theorem staticCurvatureDDTensor_raw_apply (X : Fin 6 → Fields I M) (x : M) :
    (staticCurvatureDDTensor cov htor hmet).eval X x =
      staticRawDDR cov (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) x :=
  congrFun (staticCurvatureDDTensor_raw cov htor hmet X) x

end Submission.Obl.SphereFlow__pic2_rounding
