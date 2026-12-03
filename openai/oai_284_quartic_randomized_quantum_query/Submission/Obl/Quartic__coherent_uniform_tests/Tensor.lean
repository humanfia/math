import Submission.Obl.Quartic__coherent_uniform_tests.Program

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section
namespace Submission.Obl.Quartic__coherent_uniform_tests
open Matrix

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def tensor (v : α → ℝ) (w : β → ℝ) : α × β → ℝ :=
  fun s => v s.1 * w s.2

@[simp] theorem tensor_apply (v : α → ℝ) (w : β → ℝ) (a : α) (b : β) :
    tensor v w (a, b) = v a * w b := rfl

theorem tensor_single (a : α) (b : β) :
    tensor (Pi.single a (1 : ℝ)) (Pi.single b 1) = Pi.single (a, b) 1 := by
  ext ⟨i, j⟩
  simp only [tensor, Pi.single_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem tensor_expand (v : α → ℝ) (w : β → ℝ) :
    tensor v w = ∑ a, v a • tensor (Pi.single a 1) w := by
  ext ⟨i, j⟩
  simp [tensor, Pi.single_apply, eq_comm]

theorem mass_tensor (v : α → ℝ) (w : β → ℝ) :
    mass (tensor v w) = mass v * mass w := by
  simp only [mass, tensor, Fintype.sum_prod_type, mul_pow, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

def acceptMass (v : α → ℝ) (acc : α → Bool) : ℝ :=
  ∑ a, if acc a then (v a) ^ 2 else 0

theorem acceptMass_nonneg (v : α → ℝ) (acc : α → Bool) : 0 ≤ acceptMass v acc := by
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> positivity

theorem acceptMass_tensor (v : α → ℝ) (w : β → ℝ) (a : α → Bool) (b : β → Bool) :
    acceptMass (tensor v w) (fun s => a s.1 && b s.2) = acceptMass v a * acceptMass w b := by
  simp only [acceptMass, tensor, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> cases b j <;> simp [mul_pow]

namespace Program
variable {n : ℕ}

theorem run_reindex_apply (P : Program n α) (e : α ≃ β) (x : Fin n → Bool)
    (v : β → ℝ) (a : α) :
    ((P.reindex e).run x).val.mulVec v (e a) = (P.run x).val.mulVec (v ∘ e) a := by
  induction P generalizing v a with
  | pure U => exact reindexGate_apply e U v a
  | query Q =>
    simp only [run, reindex, permGate_apply, Function.comp_apply,
      BitQuery.equiv_symm_apply]
    change v ((Q.reindex e).apply x (e a)) = v (e (Q.apply x a))
    simp only [BitQuery.apply, BitQuery.reindex, Equiv.symm_apply_apply,
      Equiv.trans_apply, Equiv.apply_symm_apply]
    split_ifs <;> simp_all [tensor]
  | seq P Q ihP ihQ =>
    simp only [reindex, run, gate_mul_apply]
    rw [ihQ]
    congr 1
    ext a
    exact ihP _ a

theorem run_right_tensor (P : Program n β) (x : Fin n → Bool) (v : α → ℝ) (w : β → ℝ) :
    ((P.right (α := α)).run x).val *ᵥ tensor v w = tensor v ((P.run x).val *ᵥ w) := by
  induction P generalizing w with
  | pure U =>
    ext ⟨a, b⟩
    rw [right, run, blockGate_apply]
    simp [tensor, run, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
  | query Q =>
    ext ⟨a, b⟩
    simp only [right, run, permGate_apply, Function.comp_apply,
      BitQuery.equiv_symm_apply]
    change tensor v w ((Q.right).apply x (a, b)) = v a * w (Q.apply x b)
    simp only [BitQuery.apply, BitQuery.right]
    split_ifs <;> simp_all [tensor]
  | seq P Q ihP ihQ =>
    simp only [right, run, gate_mul_apply]
    rw [ihP, ihQ]

theorem run_left_tensor (P : Program n α) (x : Fin n → Bool) (v : α → ℝ) (w : β → ℝ) :
    ((P.left (β := β)).run x).val *ᵥ tensor v w = tensor ((P.run x).val *ᵥ v) w := by
  have hswap : tensor v w ∘ Equiv.prodComm β α = tensor w v := by
    ext ⟨b, a⟩
    simp [tensor, mul_comm]
  ext ⟨a, b⟩
  change (((P.right (α := β)).reindex (Equiv.prodComm β α)).run x).val.mulVec
    (tensor v w) (Equiv.prodComm β α (b, a)) = _
  rw [run_reindex_apply, hswap, run_right_tensor]
  simp [tensor, mul_comm]

end Program
end Submission.Obl.Quartic__coherent_uniform_tests
