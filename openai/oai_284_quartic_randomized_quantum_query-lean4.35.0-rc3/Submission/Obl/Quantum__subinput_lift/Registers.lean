/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.Norms
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open Matrix
open scoped Kronecker

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The unitary that moves the amplitude at `a` to `e a`. -/
def permUnitary (e : Equiv.Perm α) : Matrix.unitaryGroup α ℂ :=
  ⟨Equiv.Perm.permMatrix ℂ e.symm, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul]
    simp⟩

theorem permUnitary_mulVec (e : Equiv.Perm α) (v : α → ℂ) :
    ((permUnitary e : Matrix α α ℂ) *ᵥ v) = v ∘ e.symm :=
  Matrix.permMatrix_mulVec e.symm

/-- Change the names of all basis states by a finite equivalence. -/
def relabelUnitary (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) :
    Matrix.unitaryGroup β ℂ :=
  ⟨(U : Matrix α α ℂ).submatrix e.symm e.symm, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
    change (star (U : Matrix α α ℂ) * (U : Matrix α α ℂ)).submatrix _ _ = _
    rw [U.prop.1, Matrix.submatrix_one_equiv]⟩

theorem relabelUnitary_mulVec (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ)
    (v : β → ℂ) :
    ((relabelUnitary e U : Matrix β β ℂ) *ᵥ v) =
      ((U : Matrix α α ℂ) *ᵥ (v ∘ e)) ∘ e.symm :=
  Matrix.submatrix_mulVec_equiv _ _ _ _

/-- Apply a unitary to the first register, controlled by the unchanged second register. -/
def controlledUnitary (U : β → Matrix.unitaryGroup α ℂ) :
    Matrix.unitaryGroup (α × β) ℂ :=
  ⟨Matrix.blockDiagonal (fun b => (U b : Matrix α α ℂ)), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul]
    have h : (fun b => (U b : Matrix α α ℂ).conjTranspose * (U b : Matrix α α ℂ)) =
        (1 : β → Matrix α α ℂ) := by
      funext b
      exact (U b).prop.1
    rw [h, Matrix.blockDiagonal_one]⟩

theorem controlledUnitary_mulVec (U : β → Matrix.unitaryGroup α ℂ)
    (v : α × β → ℂ) (a : α) (b : β) :
    ((controlledUnitary U : Matrix (α × β) (α × β) ℂ) *ᵥ v) (a, b) =
      ((U b : Matrix α α ℂ) *ᵥ fun a' => v (a', b)) a := by
  simp [controlledUnitary, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply]

/-- Independent unitaries on two registers. -/
def tensorUnitary (U : Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup β ℂ) :
    Matrix.unitaryGroup (α × β) ℂ :=
  ⟨(U : Matrix α α ℂ) ⊗ₖ (V : Matrix β β ℂ),
    Matrix.kronecker_mem_unitary U.prop V.prop⟩

theorem tensorUnitary_mulVec (U : Matrix.unitaryGroup α ℂ)
    (V : Matrix.unitaryGroup β ℂ) (u : α → ℂ) (v : β → ℂ) (a : α) (b : β) :
    ((tensorUnitary U V : Matrix (α × β) (α × β) ℂ) *ᵥ
      fun s => u s.1 * v s.2) (a, b) =
      ((U : Matrix α α ℂ) *ᵥ u) a * ((V : Matrix β β ℂ) *ᵥ v) b := by
  simp only [tensorUnitary, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Submission.Obl.Quantum__subinput_lift
