import ChallengeDeps
import Submission.Obl.Quartic__quantum_list_verification.Basic
import Mathlib.Data.Matrix.Block

set_option autoImplicit false

namespace Submission.Obl.Quartic__execute_samplers

open scoped BigOperators Matrix

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {S : J → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

/-- Unitaries of different finite dimensions can be selected in a direct sum. -/
noncomputable def sigmaUnitary (U : ∀ j, Matrix.unitaryGroup (S j) ℂ) :
    Matrix.unitaryGroup (Σ j, S j) ℂ := by
  refine ⟨Matrix.blockDiagonal' (fun j => (U j : Matrix (S j) (S j) ℂ)), ?_⟩
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (Matrix.blockDiagonal' (fun j => (U j : Matrix (S j) (S j) ℂ)))ᴴ * _ = _
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  have hu : (fun j => (U j : Matrix (S j) (S j) ℂ)ᴴ * (U j : Matrix (S j) (S j) ℂ)) =
      (fun j => (1 : Matrix (S j) (S j) ℂ)) := by
    funext j
    exact (U j).property.1
  rw [hu]
  exact Matrix.blockDiagonal'_one

lemma sigmaUnitary_mulVec (U : ∀ j, Matrix.unitaryGroup (S j) ℂ)
    (v : (Σ j, S j) → ℂ) (j : J) (s : S j) :
    Matrix.mulVec (sigmaUnitary U : Matrix (Σ j, S j) (Σ j, S j) ℂ) v ⟨j, s⟩ =
      Matrix.mulVec (U j : Matrix (S j) (S j) ℂ) (fun u => v ⟨j, u⟩) s := by
  classical
  simp only [Matrix.mulVec, dotProduct, sigmaUnitary,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro k hk
    apply Finset.sum_eq_zero
    intro u hu
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]

section Relabel

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Transport a finite unitary along a bijection of basis states. -/
noncomputable abbrev relabelUnitary (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ) :
    Matrix.unitaryGroup β ℂ := Submission.Obl.Quartic__quantum_list_verification.relabel e U

lemma relabelUnitary_mulVec (e : α ≃ β) (U : Matrix.unitaryGroup α ℂ)
    (v : β → ℂ) (s : α) :
    Matrix.mulVec (relabelUnitary e U : Matrix β β ℂ) v (e s) =
      Matrix.mulVec (U : Matrix α α ℂ) (fun u => v (e u)) s := by
  classical
  change (∑ u, U (e.symm (e s)) (e.symm u) * v u) = _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rfl

end Relabel

end Submission.Obl.Quartic__execute_samplers
