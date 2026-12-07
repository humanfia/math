import Submission.Obl.Quartic__quantum_list_verification.Basic

set_option autoImplicit false

namespace Submission.Obl.Quartic__quantum_list_verification

open Matrix QueryComplexity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The matrix of an alternating gate/oracle computation. -/
def evolution (O : Matrix α α ℂ) (U : ℕ → Matrix.unitaryGroup α ℂ) :
    ℕ → Matrix α α ℂ
  | 0 => U 0
  | t + 1 => (U (t + 1) : Matrix α α ℂ) * O * evolution O U t

def preGate (U : ℕ → Matrix.unitaryGroup α ℂ) (V : Matrix.unitaryGroup α ℂ) :
    ℕ → Matrix.unitaryGroup α ℂ
  | 0 => U 0 * V
  | t + 1 => U (t + 1)

def preQuery (U : ℕ → Matrix.unitaryGroup α ℂ) : ℕ → Matrix.unitaryGroup α ℂ
  | 0 => 1
  | t + 1 => U t

theorem evolution_preGate (O : Matrix α α ℂ) (U : ℕ → Matrix.unitaryGroup α ℂ)
    (V : Matrix.unitaryGroup α ℂ) (t : ℕ) :
    evolution O (preGate U V) t = evolution O U t * (V : Matrix α α ℂ) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evolution, preGate, ih, Matrix.mul_assoc]

theorem evolution_preQuery (O : Matrix α α ℂ) (U : ℕ → Matrix.unitaryGroup α ℂ)
    (t : ℕ) : evolution O (preQuery U) (t + 1) = evolution O U t * O := by
  induction t with
  | zero => simp [evolution, preQuery]
  | succ t ih =>
    change (U (t + 1) : Matrix α α ℂ) * O * evolution O (preQuery U) (t + 1) =
      ((U (t + 1) : Matrix α α ℂ) * O * evolution O U t) * O
    rw [ih]
    simp only [Matrix.mul_assoc]

theorem stateAfter_evolution {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (x : Fin n → Bool) (t : ℕ) : A.stateAfter x t =
      evolution (oracle x) A.U t *ᵥ Pi.single A.init 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [QuantumAlgorithm.stateAfter, ih, evolution, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]

theorem stateAfter_entry {n w T : ℕ} (A : QuantumAlgorithm n w T)
    (x : Fin n → Bool) (t : ℕ) (s : QBasis n w) :
    A.stateAfter x t s = evolution (oracle x) A.U t s A.init := by
  rw [stateAfter_evolution, Matrix.mulVec_single_one]
  rfl

/-- A finite sequence of unitary gates and standard bit queries, in execution order. -/
inductive Code (n w : ℕ) where
  | nil : Code n w
  | gate : Matrix.unitaryGroup (QBasis n w) ℂ → Code n w → Code n w
  | query : Code n w → Code n w

namespace Code

variable {n w : ℕ}

def cost : Code n w → ℕ
  | .nil => 0
  | .gate _ c => c.cost
  | .query c => c.cost + 1

def gates : Code n w → ℕ → Matrix.unitaryGroup (QBasis n w) ℂ
  | .nil => fun _ => 1
  | .gate U c => preGate c.gates U
  | .query c => preQuery c.gates

def matrix (x : Fin n → Bool) : Code n w → Matrix (QBasis n w) (QBasis n w) ℂ
  | .nil => 1
  | .gate U c => c.matrix x * (U : Matrix (QBasis n w) (QBasis n w) ℂ)
  | .query c => c.matrix x * oracle x

def run (c : Code n w) (x : Fin n → Bool) (f : QBasis n w → ℂ) : QBasis n w → ℂ :=
  c.matrix x *ᵥ f

@[simp] theorem run_nil (x : Fin n → Bool) (f : QBasis n w → ℂ) :
    (.nil : Code n w).run x f = f := by simp [run, matrix]

@[simp] theorem run_gate (U : Matrix.unitaryGroup (QBasis n w) ℂ) (c : Code n w)
    (x : Fin n → Bool) (f : QBasis n w → ℂ) :
    (Code.gate U c).run x f = c.run x ((U : Matrix (QBasis n w) (QBasis n w) ℂ) *ᵥ f) := by
  simp [run, matrix, Matrix.mulVec_mulVec]

@[simp] theorem run_query (c : Code n w) (x : Fin n → Bool) (f : QBasis n w → ℂ) :
    (Code.query c).run x f = c.run x (oracle x *ᵥ f) := by
  simp [run, matrix, Matrix.mulVec_mulVec]

def append : Code n w → Code n w → Code n w
  | .nil, d => d
  | .gate U c, d => .gate U (c.append d)
  | .query c, d => .query (c.append d)

@[simp] theorem cost_append (c d : Code n w) : (c.append d).cost = c.cost + d.cost := by
  induction c with
  | nil => simp [append, cost]
  | gate U c ih => exact ih
  | query c ih => simp [append, cost, ih, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem run_append (c d : Code n w) (x : Fin n → Bool)
    (f : QBasis n w → ℂ) : (c.append d).run x f = d.run x (c.run x f) := by
  induction c generalizing f with
  | nil => simp [append]
  | gate U c ih => simp [append, ih]
  | query c ih => simp [append, ih]

theorem evolution_gates (c : Code n w) (x : Fin n → Bool) :
    evolution (oracle x) c.gates c.cost = c.matrix x := by
  induction c with
  | nil => rfl
  | gate U c ih =>
    simpa only [gates, cost, matrix, evolution_preGate] using
      congrArg (fun M => M * (U : Matrix (QBasis n w) (QBasis n w) ℂ)) ih
  | query c ih =>
    simpa only [gates, cost, matrix, evolution_preQuery] using
      congrArg (fun M => M * oracle x) ih

def algorithm (c : Code n w) (init : QBasis n w) (accept : QBasis n w → Bool) :
    QuantumAlgorithm n w c.cost := ⟨c.gates, init, accept⟩

theorem algorithm_finalState (c : Code n w) (init : QBasis n w)
    (accept : QBasis n w → Bool) (x : Fin n → Bool) :
    (c.algorithm init accept).finalState x = c.run x (Pi.single init 1) := by
  rw [QuantumAlgorithm.finalState, stateAfter_evolution]
  change evolution (oracle x) c.gates c.cost *ᵥ Pi.single init 1 = _
  rw [evolution_gates]
  rfl

end Code

end Submission.Obl.Quartic__quantum_list_verification
