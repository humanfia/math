/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.BitPhase
import Submission.Obl.Quantum__subinput_lift.Controlled

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open QueryComplexity

variable {α : Type*} [Fintype α] [DecidableEq α]

def familyPhase {N w : ℕ} (f : α → Fin N → Bool) :
    Matrix (QBasis N w × α) (QBasis N w × α) ℂ :=
  Matrix.diagonal (fun s => if s.1.2.1 && f s.2 s.1.1 then -1 else 1)

def addressedPhase {n N w : ℕ} (addr : α → Fin N → Fin n) (x : Fin n → Bool) :
    Matrix (QBasis N w × α) (QBasis N w × α) ℂ :=
  familyPhase (fun a j => x (addr a j))

def controlledHadamard (α : Type*) [Fintype α] [DecidableEq α] (N w : ℕ) :
    Matrix.unitaryGroup (QBasis N w × α) ℂ :=
  blockUnitary (fun _ : α => queryHadamard N w)

/-- A retained classical control may select an arbitrary addressed subinput.
One masked phase query still implements its virtual bit oracle. -/
theorem controlledHadamard_familyPhase {N w : ℕ} (f : α → Fin N → Bool) :
    (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) *
      familyPhase f *
      (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) =
      Matrix.blockDiagonal (fun a => QueryComplexity.oracle (w := w) (f a)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨s, a⟩
  rw [blockDiagonal_mulVec]
  simp only [controlledHadamard]
  rw [blockUnitary_mulVec]
  simp_rw [familyPhase, Matrix.mulVec_diagonal, blockUnitary_mulVec]
  have h := queryHadamard_phase_mulVec (f a) (fun b => v (b, a))
  have hp (v' : QBasis N w → ℂ) :
      Matrix.mulVec (oraclePhase (f a)) v' =
        fun c => (if c.2.1 && f a c.1 then -1 else 1) * v' c := by
    funext c
    exact oraclePhase_mulVec _ _ _
  rw [hp] at h
  exact congrFun h s

theorem controlledHadamard_addressedPhase {n N w : ℕ}
    (addr : α → Fin N → Fin n) (x : Fin n → Bool) :
    (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) *
      addressedPhase addr x *
      (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) =
      Matrix.blockDiagonal (fun a => QueryComplexity.oracle (w := w) (fun j => x (addr a j))) :=
  controlledHadamard_familyPhase _

end Submission.Obl.Quantum__subinput_lift
