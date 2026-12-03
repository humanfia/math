import Submission.Obl.Quartic__coherent_uniform_tests.Word

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Submission.Obl.Quartic__coherent_uniform_tests

open Matrix

/-- A reversible addressed bit query. The address is unchanged by the target flip. -/
structure BitQuery (n : ℕ) (α : Type*) where
  address : α → Fin n
  flip : Equiv.Perm α
  twice : Function.Involutive flip
  address_flip : ∀ s, address (flip s) = address s

namespace BitQuery
variable {n : ℕ} {α β : Type*}

def apply (Q : BitQuery n α) (x : Fin n → Bool) (s : α) : α :=
  if x (Q.address s) then Q.flip s else s

theorem apply_twice (Q : BitQuery n α) (x : Fin n → Bool) :
    Function.Involutive (Q.apply x) := by
  intro s
  simp only [apply]
  by_cases h : x (Q.address s) = true
  · simp [h, Q.address_flip, Q.twice s]
  · simp [h]

def equiv (Q : BitQuery n α) (x : Fin n → Bool) : Equiv.Perm α :=
  ⟨Q.apply x, Q.apply x, Q.apply_twice x, Q.apply_twice x⟩

@[simp] theorem equiv_apply (Q : BitQuery n α) (x : Fin n → Bool) (s : α) :
    Q.equiv x s = Q.apply x s := rfl

@[simp] theorem equiv_symm_apply (Q : BitQuery n α) (x : Fin n → Bool) (s : α) :
    (Q.equiv x).symm s = Q.apply x s := rfl

def reindex (e : α ≃ β) (Q : BitQuery n α) : BitQuery n β where
  address s := Q.address (e.symm s)
  flip := e.symm.trans (Q.flip.trans e)
  twice s := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [Q.twice]
    exact e.apply_symm_apply s
  address_flip s := by simp [Q.address_flip]

def right (Q : BitQuery n β) : BitQuery n (α × β) where
  address s := Q.address s.2
  flip := Equiv.prodCongr (Equiv.refl α) Q.flip
  twice s := by
    apply Prod.ext
    · rfl
    · exact Q.twice s.2
  address_flip s := Q.address_flip s.2

end BitQuery

/-- A finite reversible query circuit. Each addressed bit query compiles to two standard queries. -/
inductive Program (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] where
  | pure : Gate α → Program n α
  | query : BitQuery n α → Program n α
  | seq : Program n α → Program n α → Program n α

namespace Program
variable {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

def cost : Program n α → ℕ
  | .pure _ => 0
  | .query _ => 2
  | .seq P Q => P.cost + Q.cost

def run (x : Fin n → Bool) : Program n α → Gate α
  | .pure U => U
  | .query Q => permGate (Q.equiv x)
  | .seq P Q => Q.run x * P.run x

def inverse : Program n α → Program n α
  | .pure U => .pure U⁻¹
  | .query Q => .query Q
  | .seq P Q => .seq Q.inverse P.inverse

@[simp] theorem cost_inverse (P : Program n α) : P.inverse.cost = P.cost := by
  induction P <;> simp_all [inverse, cost, Nat.add_comm]

theorem inverse_run (P : Program n α) (x : Fin n → Bool) :
    P.inverse.run x = (P.run x)⁻¹ := by
  induction P with
  | pure U => rfl
  | query Q =>
    apply Subtype.ext
    change (permGate (Q.equiv x)).val = star (permGate (Q.equiv x)).val
    have he : (Q.equiv x).symm = Q.equiv x := by ext; rfl
    simp [permGate, Matrix.star_eq_conjTranspose, Equiv.Perm.inv_def, he]
  | seq P Q ihP ihQ => simp [inverse, run, ihP, ihQ]

def reindex (e : α ≃ β) : Program n α → Program n β
  | .pure U => .pure (reindexGate e U)
  | .query Q => .query (Q.reindex e)
  | .seq P Q => .seq (P.reindex e) (Q.reindex e)

@[simp] theorem cost_reindex (P : Program n α) (e : α ≃ β) :
    (P.reindex e).cost = P.cost := by
  induction P <;> simp_all [reindex, cost]

def right : Program n β → Program n (α × β)
  | .pure U => .pure (blockGate fun _ : α => U)
  | .query Q => .query Q.right
  | .seq P Q => .seq P.right Q.right

@[simp] theorem cost_right (P : Program n β) :
    (P.right (α := α)).cost = P.cost := by
  induction P <;> simp_all [right, cost]

def left (P : Program n α) : Program n (α × β) :=
  (P.right (α := β)).reindex (Equiv.prodComm β α)

@[simp] theorem cost_left (P : Program n α) :
    (P.left (β := β)).cost = P.cost := by
  simp [left]

end Program
end Submission.Obl.Quartic__coherent_uniform_tests
