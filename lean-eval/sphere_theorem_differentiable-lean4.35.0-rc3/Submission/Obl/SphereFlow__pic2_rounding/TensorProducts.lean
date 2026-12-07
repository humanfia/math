import Submission.Obl.SphereFlow__pic2_rounding.TensorSchur

/-! Products of covariant tensors and their derivatives with parallel factors. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTensor

variable {k l : ℕ}

/-- Tensor product, with the arguments of the left factor first. -/
noncomputable def product (T : SmoothTensor (I := I) (M := M) k)
    (S : SmoothTensor (I := I) (M := M) l) : SmoothTensor (I := I) (M := M) (k + l) where
  eval := ((TensorProduct.lift (LinearMap.mul ℝ (Scalars I M))).compMultilinearMap
    (T.eval.domCoprod S.eval)).domDomCongr finSumFinEquiv
  tensorial := by
    intro x X Y hXY
    change (T.eval (fun i => X (Fin.castAdd l i)) * S.eval (fun j => X (Fin.natAdd k j))) x =
      (T.eval (fun i => Y (Fin.castAdd l i)) * S.eval (fun j => Y (Fin.natAdd k j))) x
    change T.eval (fun i => X (Fin.castAdd l i)) x * S.eval (fun j => X (Fin.natAdd k j)) x =
      T.eval (fun i => Y (Fin.castAdd l i)) x * S.eval (fun j => Y (Fin.natAdd k j)) x
    rw [T.tensorial x _ _ (fun i => hXY (Fin.castAdd l i)),
      S.tensorial x _ _ (fun j => hXY (Fin.natAdd k j))]

theorem product_eval (T : SmoothTensor (I := I) (M := M) k)
    (S : SmoothTensor (I := I) (M := M) l) (X : Fin (k + l) → Fields I M) :
    (T.product S).eval X = T.eval (fun i => X (Fin.castAdd l i)) *
      S.eval (fun j => X (Fin.natAdd k j)) := rfl

theorem product_append (T : SmoothTensor (I := I) (M := M) k)
    (S : SmoothTensor (I := I) (M := M) l)
    (X : Fin k → Fields I M) (Y : Fin l → Fields I M) :
    (T.product S).eval (Fin.append X Y) = T.eval X * S.eval Y := by
  simp only [product_eval, Fin.append_left, Fin.append_right]

/-- Difference of tensors of the same valence. -/
noncomputable def sub (T S : SmoothTensor (I := I) (M := M) k) :
    SmoothTensor (I := I) (M := M) k where
  eval := T.eval - S.eval
  tensorial := by
    intro x X Y h
    change T.eval X x - S.eval X x = T.eval Y x - S.eval Y x
    rw [T.tensorial x X Y h, S.tensorial x X Y h]

/-- Reindex the slots by a permutation. -/
noncomputable def reindex (T : SmoothTensor (I := I) (M := M) k) (σ : Equiv.Perm (Fin k)) :
    SmoothTensor (I := I) (M := M) k where
  eval := T.eval.domDomCongr σ
  tensorial := by
    intro x X Y h
    exact T.tensorial x _ _ (fun i => h (σ i))

end SmoothTensor

/-- Updating a left block updates only that block. -/
theorem tensor_left_update {V : Type*} {k l : ℕ} (X : Fin (k + l) → V)
    (i : Fin k) (v : V) :
    (fun j => Function.update X (Fin.castAdd l i) v (Fin.castAdd l j)) =
      Function.update (fun j => X (Fin.castAdd l j)) i v := by
  classical
  funext j
  simp only [Function.update_apply, Fin.castAdd_inj]

theorem tensor_right_update {V : Type*} {k l : ℕ} (X : Fin (k + l) → V)
    (i : Fin l) (v : V) :
    (fun j => Function.update X (Fin.natAdd k i) v (Fin.natAdd k j)) =
      Function.update (fun j => X (Fin.natAdd k j)) i v := by
  classical
  funext j
  simp only [Function.update_apply, Fin.natAdd_inj]

theorem tensor_left_update_right {V : Type*} {k l : ℕ} (X : Fin (k + l) → V)
    (i : Fin l) (v : V) :
    (fun j => Function.update X (Fin.natAdd k i) v (Fin.castAdd l j)) =
      (fun j => X (Fin.castAdd l j)) := by
  classical
  funext j
  apply Function.update_of_ne
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

theorem tensor_right_update_left {V : Type*} {k l : ℕ} (X : Fin (k + l) → V)
    (i : Fin k) (v : V) :
    (fun j => Function.update X (Fin.castAdd l i) v (Fin.natAdd k j)) =
      (fun j => X (Fin.natAdd k j)) := by
  classical
  funext j
  apply Function.update_of_ne
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega


variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- Covariant differentiation of a tensor product with a parallel four-tensor
acts only on the first factor. -/
theorem tensor_product_parallel_derivative {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k)
    (D : SmoothTensor (I := I) (M := M) (k + 1))
    (S : SmoothTensor (I := I) (M := M) 4)
    (hD : T.IsDerivative cov D)
    (hS : ∀ (A : Fields I M) (Y : Fin 4 → Fields I M) (x : M),
      dir A (S.eval Y) x = ∑ j, S.eval (Function.update Y j (nabla cov A (Y j))) x) :
    (T.product S).IsDerivative cov (D.product S) := by
  classical
  intro A X x
  let L : Fin k → Fields I M := fun i => X (Fin.castAdd 4 i)
  let Q : Fin 4 → Fields I M := fun j => X (Fin.natAdd k j)
  have hleft : (fun i : Fin (k + 1) =>
      (Fin.cons A X : Fin (k + 5) → Fields I M) (Fin.castAdd 4 i)) =
      (Fin.cons A L : Fin (k + 1) → Fields I M) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have hright : (fun j : Fin 4 =>
      (Fin.cons A X : Fin (k + 5) → Fields I M) (Fin.natAdd (k + 1) j)) = Q := by
    funext j
    have hi : Fin.natAdd (k + 1) j = (Fin.natAdd k j).succ := by
      ext
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hi, Fin.cons_succ]
  change dir A ((T.product S).eval X) x = (D.product S).eval (Fin.cons A X) x +
    ∑ i, (T.product S).eval (Function.update X i (nabla cov A (X i))) x
  simp only [SmoothTensor.product_eval]
  rw [hleft, hright, schur_dir_mul]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
  have hdL := hD A L x
  change dir A (T.eval L) x = D.eval (Fin.cons A L) x +
    ∑ i, T.eval (Function.update L i (nabla cov A (L i))) x at hdL
  rw [hdL, hS A Q x, Fin.sum_univ_add]
  simp only [tensor_left_update, tensor_right_update_left, tensor_left_update_right,
    tensor_right_update]
  change (D.eval (Fin.cons A L) x + ∑ i, T.eval (Function.update L i (nabla cov A (L i))) x) *
        S.eval Q x + T.eval L x * (∑ j, S.eval (Function.update Q j (nabla cov A (Q j))) x) =
      D.eval (Fin.cons A L) x * S.eval Q x +
        ((∑ i, T.eval (Function.update L i (nabla cov A (L i))) x * S.eval Q x) +
          ∑ j, T.eval L x * S.eval (Function.update Q j (nabla cov A (Q j))) x)
  simp only [add_mul, Finset.sum_mul, Finset.mul_sum, add_assoc]



/-- Lift a slot permutation while keeping the differentiation direction fixed. -/
noncomputable def tensorLiftPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv k).trans ((Equiv.optionCongr σ).trans (finSuccEquiv k).symm)

theorem tensorLiftPerm_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) : tensorLiftPerm σ 0 = 0 := by
  simp [tensorLiftPerm]

theorem tensorLiftPerm_succ {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    tensorLiftPerm σ i.succ = (σ i).succ := by
  simp [tensorLiftPerm]

theorem tensorLiftPerm_cons {V : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (v : V) (X : Fin k → V) :
    (fun i => (Fin.cons v X : Fin (k + 1) → V) (tensorLiftPerm σ i)) =
      (Fin.cons v (fun i => X (σ i)) : Fin (k + 1) → V) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [tensorLiftPerm_zero, Fin.cons_zero]
  · simp only [tensorLiftPerm_succ, Fin.cons_succ]

/-- Reindexing tensor arguments commutes with covariant differentiation. -/
theorem tensor_reindex_derivative {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k)
    (D : SmoothTensor (I := I) (M := M) (k + 1))
    (hD : T.IsDerivative cov D) (σ : Equiv.Perm (Fin k)) :
    (T.reindex σ).IsDerivative cov (D.reindex (tensorLiftPerm σ)) := by
  classical
  intro A X x
  change mvfderiv I (T.eval (fun i => X (σ i))) x (A x) =
    D.eval (fun i => (Fin.cons A X : Fin (k + 1) → Fields I M) (tensorLiftPerm σ i)) x +
      ∑ i, T.eval (fun j => Function.update X i (nabla cov A (X i)) (σ j)) x
  rw [tensorLiftPerm_cons, hD]
  congr 1
  apply Fintype.sum_equiv σ
  intro i
  have h := Function.update_comp_eq_of_injective X σ.injective i (nabla cov A (X (σ i)))
  exact congrArg (fun Y : Fin k → Fields I M => T.eval Y x) h.symm

/-- Covariant differentiation preserves differences of tensors. -/
theorem tensor_sub_derivative {k : ℕ}
    (T S : SmoothTensor (I := I) (M := M) k)
    (D F : SmoothTensor (I := I) (M := M) (k + 1))
    (hD : T.IsDerivative cov D) (hF : S.IsDerivative cov F) :
    (T.sub S).IsDerivative cov (D.sub F) := by
  classical
  intro A X x
  change dir A (T.eval X - S.eval X) x =
    D.eval (Fin.cons A X) x - F.eval (Fin.cons A X) x +
      ∑ i, (T.eval (Function.update X i (nabla cov A (X i))) x -
        S.eval (Function.update X i (nabla cov A (X i))) x)
  have hd := hD A X x
  have hf := hF A X x
  change dir A (T.eval X) x = D.eval (Fin.cons A X) x +
    ∑ i, T.eval (Function.update X i (nabla cov A (X i))) x at hd
  change dir A (S.eval X) x = F.eval (Fin.cons A X) x +
    ∑ i, S.eval (Function.update X i (nabla cov A (X i))) x at hf
  rw [map_sub]
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply]
  rw [hd, hf, Finset.sum_sub_distrib]
  ring

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The metric wedge as a smooth covariant four-tensor. -/
noncomputable def roundTensor : SmoothTensor (I := I) (M := M) 4 where
  eval := MultilinearMap.mk' roundEvaluation (by
      intro X i U V
      ext x
      fin_cases i <;> simp [roundEvaluation, Function.update, pairing_apply,
        inner_add_left, inner_add_right] <;> ring) (by
      intro X i c U
      ext x
      fin_cases i <;> simp [roundEvaluation, Function.update, pairing_apply,
        inner_smul_left, inner_smul_right] <;> ring)
  tensorial := by
    intro x X Y h
    change (inner ℝ (X 0 x) (X 2 x) * inner ℝ (X 1 x) (X 3 x) -
      inner ℝ (X 0 x) (X 3 x) * inner ℝ (X 1 x) (X 2 x)) = _
    rw [h 0, h 1, h 2, h 3]
    rfl

theorem roundTensor_eval (X : Fin 4 → Fields I M) :
    (roundTensor (I := I) (M := M)).eval X = roundEvaluation X := rfl

/-- Metric compatibility makes the metric wedge parallel. -/
theorem roundTensor_parallel
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (A : Fields I M) (X : Fin 4 → Fields I M) (x : M) :
    dir A ((roundTensor (I := I) (M := M)).eval X) x =
      ∑ i, (roundTensor (I := I) (M := M)).eval
        (Function.update X i (nabla cov A (X i))) x := by
  have hp (U V : Fields I M) :
      dir A (pairing U V) = pairing (nabla cov A U) V + pairing U (nabla cov A V) :=
    direction_pairing cov hmet A U V
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, roundTensor_eval, roundEvaluation,
    Function.update_apply]
  norm_num only [Fin.succ, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_ofNat,
    Fin.coe_ofNat_eq_mod, ite_true, ite_false]
  simp only [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 4) = 2 from rfl,
    show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
    map_sub, schur_dir_mul, hp, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_add, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, pairing_apply]
  ring

end Submission.Obl.SphereFlow__pic2_rounding
