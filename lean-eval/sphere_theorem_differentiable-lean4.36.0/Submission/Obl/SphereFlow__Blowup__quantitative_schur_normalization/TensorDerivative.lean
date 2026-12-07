import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorEvaluation

open Bundle Finset Function
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- The induced covariant derivative of a smooth covariant tensor.
The differentiation direction occupies the first slot. -/
noncomputable def covariantTensorDerivative {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) : SmoothTensor (I := I) (M := M) (k + 1) :=
  (tensorConnection scalarDirection (fieldConnection cov)
    scalarDirection_mul (fieldConnection_leibniz cov) T).uncurryLeft

lemma covariantTensorDerivative_cons {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) (U : Fields I M) (X : Fin k → Fields I M) :
    covariantTensorDerivative cov T (Fin.cons U X) =
      scalarDirection U (T X) - ∑ i, T (update X i (fieldConnection cov U (X i))) := rfl

lemma covariantTensorDerivative_apply {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) (U : Fields I M) (X : Fin k → Fields I M)
    (x : M) :
    covariantTensorDerivative cov T (Fin.cons U X) x =
      mvfderiv I (T X) x (U x) - ∑ i, T (update X i (fieldConnection cov U (X i))) x := by
  rw [covariantTensorDerivative_cons]
  change _ - (ContMDiffMap.evalRingHom x) (∑ i, T (update X i (fieldConnection cov U (X i)))) = _
  rw [map_sum]
  rfl

lemma covariantTensorDerivative_add {k : ℕ}
    (S T : SmoothTensor (I := I) (M := M) k) :
    covariantTensorDerivative cov (S + T) =
      covariantTensorDerivative cov S + covariantTensorDerivative cov T := by
  ext X x
  change tensorDerivative (scalarDirection (X 0)) (fieldConnection cov (X 0))
    (scalarDirection_mul (X 0)) (fieldConnection_leibniz cov (X 0)) (S + T) (Fin.tail X) x = _
  rw [tensorDerivative_add]
  rfl

/-- A scalar multiple obeys the usual covariant product rule. -/
lemma covariantTensorDerivative_smul_apply {k : ℕ}
    (a : Scalars I M) (T : SmoothTensor (I := I) (M := M) k)
    (U : Fields I M) (X : Fin k → Fields I M) (x : M) :
    covariantTensorDerivative cov (a • T) (Fin.cons U X) x =
      mvfderiv I a x (U x) * T X x + a x * covariantTensorDerivative cov T (Fin.cons U X) x := by
  change tensorDerivative (scalarDirection U) (fieldConnection cov U)
    (scalarDirection_mul U) (fieldConnection_leibniz cov U) (a • T) X x = _
  rw [tensorDerivative_smul]
  rfl


lemma covariantTensorDerivative_neg {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) :
    covariantTensorDerivative cov (-T) = -covariantTensorDerivative cov T := by
  ext X x
  change (scalarDirection (X 0) ((-T) (Fin.tail X)) -
    ∑ i, (-T) (update (Fin.tail X) i (fieldConnection cov (X 0) (X i.succ)))) x = _
  simp only [MultilinearMap.neg_apply, map_neg, Finset.sum_neg_distrib,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, Pi.sub_apply, Pi.neg_apply]
  change -scalarDirection (X 0) (T (Fin.tail X)) x -
    -(∑ i, T (update (Fin.tail X) i (fieldConnection cov (X 0) (X i.succ)))) x =
      -(scalarDirection (X 0) (T (Fin.tail X)) x -
        (∑ i, T (update (Fin.tail X) i (fieldConnection cov (X 0) (X i.succ)))) x)
  ring

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
