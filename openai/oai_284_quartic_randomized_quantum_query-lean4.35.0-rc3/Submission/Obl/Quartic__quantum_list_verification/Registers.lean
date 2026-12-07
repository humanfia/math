import Submission.Obl.Quartic__quantum_list_verification.Code

set_option autoImplicit false

namespace Submission.Obl.Quartic__quantum_list_verification

open Matrix QueryComplexity

variable {n w W : ℕ} {α : Type*}

/-- Splitting the workspace leaves the query index and answer bit in place. -/
def registerEquiv (e : Fin W ≃ Fin w × α) : QBasis n W ≃ QBasis n w × α where
  toFun s := ((s.1, s.2.1, (e s.2.2).1), (e s.2.2).2)
  invFun s := (s.1.1, s.1.2.1, e.symm (s.1.2.2, s.2))
  left_inv s := by simp
  right_inv s := by simp

@[simp] theorem registerEquiv_apply (e : Fin W ≃ Fin w × α) (i : Fin n)
    (b : Bool) (z : Fin W) : registerEquiv e (i, b, z) =
      ((i, b, (e z).1), (e z).2) := rfl

@[simp] theorem registerEquiv_symm_apply (e : Fin W ≃ Fin w × α) (s : QBasis n w)
    (a : α) : (registerEquiv e).symm (s, a) =
      (s.1, s.2.1, e.symm (s.2.2, a)) := rfl

theorem registerEquiv_flip (e : Fin W ≃ Fin w × α) (x : Fin n → Bool)
    (s : QBasis n w) (a : α) :
    flip x ((registerEquiv e).symm (s, a)) =
      (registerEquiv e).symm (flip x s, a) := rfl

theorem oracle_register (e : Fin W ≃ Fin w × α) (x : Fin n → Bool)
    (f : QBasis n W → ℂ) (s : QBasis n w) (a : α) :
    (oracle x *ᵥ f) ((registerEquiv e).symm (s, a)) =
      (oracle x *ᵥ (fun s' => f ((registerEquiv e).symm (s', a)))) s := by
  simp only [oracle_mulVec, registerEquiv_flip]

variable [Fintype α] [DecidableEq α]

def onRegister (e : Fin W ≃ Fin w × α) (U : α → Matrix.unitaryGroup (QBasis n w) ℂ) :
    Matrix.unitaryGroup (QBasis n W) ℂ :=
  relabel (registerEquiv e).symm (controlled U)

theorem onRegister_mulVec (e : Fin W ≃ Fin w × α)
    (U : α → Matrix.unitaryGroup (QBasis n w) ℂ) (f : QBasis n W → ℂ)
    (s : QBasis n w) (a : α) :
    ((onRegister e U : Matrix (QBasis n W) (QBasis n W) ℂ) *ᵥ f)
      ((registerEquiv e).symm (s, a)) =
    ((U a : Matrix (QBasis n w) (QBasis n w) ℂ) *ᵥ
      (fun s' => f ((registerEquiv e).symm (s', a)))) s := by
  change ((controlled U).val.submatrix (registerEquiv e) (registerEquiv e) *ᵥ f)
    ((registerEquiv e).symm (s, a)) = _
  rw [Matrix.submatrix_mulVec_equiv]
  simpa [Function.comp_def] using
    controlled_mulVec U (fun sa => f ((registerEquiv e).symm sa)) s a

/-- Run a common number of queries, with the gates controlled by a retained register. -/
def familyCode (e : Fin W ≃ Fin w × α)
    (U : α → ℕ → Matrix.unitaryGroup (QBasis n w) ℂ) : ℕ → Code n W
  | 0 => .gate (onRegister e (fun a => U a 0)) .nil
  | t + 1 => (familyCode e U t).append
      (.query (.gate (onRegister e (fun a => U a (t + 1))) .nil))

@[simp] theorem familyCode_cost (e : Fin W ≃ Fin w × α)
    (U : α → ℕ → Matrix.unitaryGroup (QBasis n w) ℂ) (t : ℕ) :
    (familyCode e U t).cost = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [familyCode, Code.cost, ih]

theorem familyCode_run (e : Fin W ≃ Fin w × α)
    (U : α → ℕ → Matrix.unitaryGroup (QBasis n w) ℂ) (t : ℕ)
    (x : Fin n → Bool) (f : QBasis n W → ℂ) (s : QBasis n w) (a : α) :
    (familyCode e U t).run x f ((registerEquiv e).symm (s, a)) =
      (evolution (oracle x) (U a) t *ᵥ
        (fun s' => f ((registerEquiv e).symm (s', a)))) s := by
  induction t generalizing s with
  | zero =>
    simp only [familyCode, Code.run_gate, Code.run_nil, evolution]
    exact onRegister_mulVec e (fun a => U a 0) f s a
  | succ t ih =>
    simp only [familyCode, Code.run_append, Code.run_query, Code.run_gate, Code.run_nil]
    rw [onRegister_mulVec]
    have hf : (fun s' => (oracle x *ᵥ (familyCode e U t).run x f)
        ((registerEquiv e).symm (s', a))) =
        oracle x *ᵥ (evolution (oracle x) (U a) t *ᵥ
          (fun s' => f ((registerEquiv e).symm (s', a)))) := by
      funext s'
      rw [oracle_register]
      apply congrArg (fun v => (oracle x *ᵥ v) s')
      funext u
      exact ih u
    rw [hf]
    simp only [evolution, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Submission.Obl.Quartic__quantum_list_verification
