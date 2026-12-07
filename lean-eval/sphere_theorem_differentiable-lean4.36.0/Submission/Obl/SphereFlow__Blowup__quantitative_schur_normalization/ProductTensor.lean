import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.CurvatureTensors

/-!
# Products of smooth tensors and the round defect tensor

`prodTensor S T` places a `k`-tensor in the first `k` slots and an `l`-tensor in the last
`l` slots. Its covariant derivative obeys the Leibniz rule. The round tensor is parallel
for a metric connection, so the derivative of the round defect
`Rm ⊗ I - I ⊗ Rm` only differentiates the curvature factors.
-/

open Bundle Function Finset
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Product

variable {k l : ℕ}

lemma castAdd_ne_natAdd (i : Fin k) (j : Fin l) : Fin.castAdd l i ≠ Fin.natAdd k j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

lemma update_castAdd_left (X : Fin (k + l) → Fields I M) (i : Fin k) (W : Fields I M) :
    (fun i' => update X (Fin.castAdd l i) W (Fin.castAdd l i')) =
      update (fun i' => X (Fin.castAdd l i')) i W :=
  update_comp_eq_of_injective' X (Fin.castAdd_injective k l) i W

lemma update_castAdd_right (X : Fin (k + l) → Fields I M) (i : Fin k) (W : Fields I M) :
    (fun j => update X (Fin.castAdd l i) W (Fin.natAdd k j)) = fun j => X (Fin.natAdd k j) :=
  update_comp_eq_of_forall_ne' X W (fun j => (castAdd_ne_natAdd i j).symm)

lemma update_natAdd_left (X : Fin (k + l) → Fields I M) (j : Fin l) (W : Fields I M) :
    (fun i => update X (Fin.natAdd k j) W (Fin.castAdd l i)) = fun i => X (Fin.castAdd l i) :=
  update_comp_eq_of_forall_ne' X W (fun i => castAdd_ne_natAdd i j)

lemma update_natAdd_right (X : Fin (k + l) → Fields I M) (j : Fin l) (W : Fields I M) :
    (fun j' => update X (Fin.natAdd k j) W (Fin.natAdd k j')) =
      update (fun j' => X (Fin.natAdd k j')) j W :=
  update_comp_eq_of_injective' X (Fin.natAdd_injective l k) j W

/-- The product of a tensor in the first `k` slots and a tensor in the last `l` slots. -/
noncomputable def prodTensor (S : SmoothTensor (I := I) (M := M) k)
    (T : SmoothTensor (I := I) (M := M) l) : SmoothTensor (I := I) (M := M) (k + l) :=
  MultilinearMap.mk'
    (fun X => S (fun i => X (Fin.castAdd l i)) * T (fun j => X (Fin.natAdd k j)))
    (by
      intro X i U V
      induction i using Fin.addCases with
      | left i =>
        simp only [update_castAdd_left, update_castAdd_right, S.map_update_add, add_mul]
      | right j =>
        simp only [update_natAdd_left, update_natAdd_right, T.map_update_add, mul_add])
    (by
      intro X i a U
      induction i using Fin.addCases with
      | left i =>
        simp only [update_castAdd_left, update_castAdd_right, S.map_update_smul, smul_eq_mul,
          mul_assoc, RingHom.id_apply]
      | right j =>
        simp only [update_natAdd_left, update_natAdd_right, T.map_update_smul, smul_eq_mul, RingHom.id_apply]
        ring)

lemma prodTensor_apply (S : SmoothTensor (I := I) (M := M) k)
    (T : SmoothTensor (I := I) (M := M) l) (X : Fin (k + l) → Fields I M) :
    prodTensor S T X = S (fun i => X (Fin.castAdd l i)) * T (fun j => X (Fin.natAdd k j)) :=
  rfl

lemma prodTensor_apply_point (S : SmoothTensor (I := I) (M := M) k)
    (T : SmoothTensor (I := I) (M := M) l) (X : Fin (k + l) → Fields I M) (x : M) :
    prodTensor S T X x =
      S (fun i => X (Fin.castAdd l i)) x * T (fun j => X (Fin.natAdd k j)) x :=
  rfl

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- The Leibniz rule for the covariant derivative of a product tensor. -/
lemma covariantTensorDerivative_prodTensor (S : SmoothTensor (I := I) (M := M) k)
    (T : SmoothTensor (I := I) (M := M) l) (U : Fields I M) (X : Fin (k + l) → Fields I M)
    (x : M) :
    covariantTensorDerivative cov (prodTensor S T) (Fin.cons U X) x =
      covariantTensorDerivative cov S (Fin.cons U (fun i => X (Fin.castAdd l i))) x *
          T (fun j => X (Fin.natAdd k j)) x +
        S (fun i => X (Fin.castAdd l i)) x *
          covariantTensorDerivative cov T (Fin.cons U (fun j => X (Fin.natAdd k j))) x := by
  have hd : mvfderiv I (prodTensor S T X) x (U x) =
      mvfderiv I (S (fun i => X (Fin.castAdd l i))) x (U x) *
          T (fun j => X (Fin.natAdd k j)) x +
        S (fun i => X (Fin.castAdd l i)) x *
          mvfderiv I (T (fun j => X (Fin.natAdd k j))) x (U x) :=
    congrArg (fun f : Scalars I M => f x)
      (scalarDirection_mul U (S (fun i => X (Fin.castAdd l i)))
        (T (fun j => X (Fin.natAdd k j))))
  rw [covariantTensorDerivative_apply, covariantTensorDerivative_apply,
    covariantTensorDerivative_apply, Fin.sum_univ_add, hd]
  simp only [prodTensor_apply_point, update_castAdd_left, update_castAdd_right,
    update_natAdd_left, update_natAdd_right]
  simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
  ring

lemma covariantTensorDerivative_sub {m : ℕ} (S T : SmoothTensor (I := I) (M := M) m) :
    covariantTensorDerivative cov (S - T) =
      covariantTensorDerivative cov S - covariantTensorDerivative cov T := by
  rw [sub_eq_add_neg, covariantTensorDerivative_add, covariantTensorDerivative_neg,
    ← sub_eq_add_neg]

end Product

section Round

variable [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

lemma mvfderiv_pairing_apply
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (U X Y : Fields I M) (x : M) :
    mvfderiv I (pairing X Y) x (U x) =
      inner ℝ (fieldConnection cov U X x) (Y x) + inner ℝ (X x) (fieldConnection cov U Y x) :=
  congrArg (fun f : Scalars I M => f x) (scalarDirection_pairing cov hmet U X Y)

/-- The round tensor is parallel for a metric connection. -/
lemma covariantTensorDerivative_unitRound
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (U : Fields I M) (X : Fin 4 → Fields I M) (x : M) :
    covariantTensorDerivative cov (unitRoundTensor (I := I) (M := M)) (Fin.cons U X) x = 0 := by
  have hd : mvfderiv I (unitRoundTensor (I := I) (M := M) X) x (U x) =
      mvfderiv I (pairing (X 0) (X 3)) x (U x) * pairing (X 1) (X 2) x +
        pairing (X 0) (X 3) x * mvfderiv I (pairing (X 1) (X 2)) x (U x) -
      (mvfderiv I (pairing (X 0) (X 2)) x (U x) * pairing (X 1) (X 3) x +
        pairing (X 0) (X 2) x * mvfderiv I (pairing (X 1) (X 3)) x (U x)) := by
    have h := congrArg (fun f : Scalars I M => f x)
      (congrArg (scalarDirection U)
        (show unitRoundTensor (I := I) (M := M) X =
          pairing (X 0) (X 3) * pairing (X 1) (X 2) -
            pairing (X 0) (X 2) * pairing (X 1) (X 3) from rfl))
    rw [map_sub, scalarDirection_mul, scalarDirection_mul] at h
    exact h
  rw [covariantTensorDerivative_apply, hd, Fin.sum_univ_four]
  simp only [mvfderiv_pairing_apply cov hmet, pairing_apply]
  rw [unitRoundTensor_apply, unitRoundTensor_apply, unitRoundTensor_apply,
    unitRoundTensor_apply]
  simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne]
  ring

variable (htor : cov.torsion = 0)

/-- The round defect `Rm ⊗ I - I ⊗ Rm`, which vanishes for constant curvature. -/
noncomputable def roundDefect : SmoothTensor (I := I) (M := M) (4 + 4) :=
  prodTensor (curvatureTensor cov htor) unitRoundTensor -
    prodTensor unitRoundTensor (curvatureTensor cov htor)

lemma roundDefect_apply (X : Fin (4 + 4) → Fields I M) (x : M) :
    roundDefect cov htor X x =
      curvatureTensor cov htor (fun i => X (Fin.castAdd 4 i)) x *
          unitRoundTensor (fun j => X (Fin.natAdd 4 j)) x -
        unitRoundTensor (fun i => X (Fin.castAdd 4 i)) x *
          curvatureTensor cov htor (fun j => X (Fin.natAdd 4 j)) x :=
  rfl

/-- Only the curvature factors of the round defect are differentiated. -/
lemma covariantTensorDerivative_roundDefect
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (U : Fields I M) (X : Fin (4 + 4) → Fields I M) (x : M) :
    covariantTensorDerivative cov (roundDefect cov htor) (Fin.cons U X) x =
      covariantTensorDerivative cov (curvatureTensor cov htor)
          (Fin.cons U (fun i => X (Fin.castAdd 4 i))) x *
          unitRoundTensor (fun j => X (Fin.natAdd 4 j)) x -
        unitRoundTensor (fun i => X (Fin.castAdd 4 i)) x *
          covariantTensorDerivative cov (curvatureTensor cov htor)
            (Fin.cons U (fun j => X (Fin.natAdd 4 j))) x := by
  rw [roundDefect, covariantTensorDerivative_sub]
  change covariantTensorDerivative cov (prodTensor (curvatureTensor cov htor) unitRoundTensor)
      (Fin.cons U X) x -
    covariantTensorDerivative cov (prodTensor unitRoundTensor (curvatureTensor cov htor))
      (Fin.cons U X) x = _
  rw [covariantTensorDerivative_prodTensor, covariantTensorDerivative_prodTensor,
    covariantTensorDerivative_unitRound cov hmet, covariantTensorDerivative_unitRound cov hmet]
  ring

end Round

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
