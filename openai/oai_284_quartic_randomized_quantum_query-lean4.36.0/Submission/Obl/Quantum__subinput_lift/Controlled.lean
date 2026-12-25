/- Original workspace helpers from o004, by x0013 and x0024. -/

import ChallengeDeps
import Mathlib.Data.Matrix.Block

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

variable {α β : Type*}

section FiniteUnitary

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Apply the unitary selected by the retained control register. -/
def blockUnitary (U : α → Matrix.unitaryGroup β ℂ) :
    Matrix.unitaryGroup (β × α) ℂ :=
  ⟨Matrix.blockDiagonal (fun a => (U a : Matrix β β ℂ)), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change Matrix.blockDiagonal _ * Matrix.conjTranspose (Matrix.blockDiagonal _) = 1
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    have h : (fun a => (U a : Matrix β β ℂ) *
        Matrix.conjTranspose (U a : Matrix β β ℂ)) = 1 := by
      funext a
      exact (U a).property.2
    rw [h]
    exact Matrix.blockDiagonal_one⟩

omit [DecidableEq β] in
theorem blockDiagonal_mulVec (M : α → Matrix β β ℂ)
    (v : β × α → ℂ) (b : β) (a : α) :
    Matrix.mulVec (Matrix.blockDiagonal M) v (b, a) =
      Matrix.mulVec (M a) (fun c => v (c, a)) b := by
  simp [Matrix.blockDiagonal, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, ite_mul]

theorem blockUnitary_mulVec (U : α → Matrix.unitaryGroup β ℂ)
    (v : β × α → ℂ) (b : β) (a : α) :
    Matrix.mulVec (blockUnitary U : Matrix (β × α) (β × α) ℂ) v (b, a) =
      Matrix.mulVec (U a : Matrix β β ℂ) (fun c => v (c, a)) b := by
  exact blockDiagonal_mulVec _ _ _ _

def signUnitary (active : β → Bool) : Matrix.unitaryGroup β ℂ :=
  ⟨Matrix.diagonal (fun b => if active b then -1 else 1), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    by_cases hij : i = j
    · subst j
      cases hb : active i <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
          hb]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        hij]⟩

end FiniteUnitary

def controlledEquiv (e : α → Equiv.Perm β) : Equiv.Perm (β × α) where
  toFun s := (e s.2 s.1, s.2)
  invFun s := ((e s.2).symm s.1, s.2)
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

theorem controlledEquiv_apply (e : α → Equiv.Perm β) (b : β) (a : α) :
    controlledEquiv e (b, a) = (e a b, a) := rfl

end Submission.Obl.Quantum__subinput_lift
