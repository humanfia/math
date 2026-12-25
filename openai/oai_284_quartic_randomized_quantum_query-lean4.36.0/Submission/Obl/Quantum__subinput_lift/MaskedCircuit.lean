/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.AddressedPhase

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open QueryComplexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite sequence of input-independent gates and masked phase queries.
Compilation to the supplied bit-oracle model is a separate interface. -/
inductive MaskedCircuit (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  | done : MaskedCircuit n ι
  | gate : Matrix.unitaryGroup ι ℂ → MaskedCircuit n ι → MaskedCircuit n ι
  | query : (ι → Bool) → (ι → Fin n) → MaskedCircuit n ι → MaskedCircuit n ι

namespace MaskedCircuit

variable {n : ℕ}

def cost : MaskedCircuit n ι → ℕ
  | .done => 0
  | .gate _ p => p.cost
  | .query _ _ p => p.cost + 1

def run : MaskedCircuit n ι → (Fin n → Bool) → (ι → ℂ) → (ι → ℂ)
  | .done, _, v => v
  | .gate U p, x, v => p.run x (Matrix.mulVec (U : Matrix ι ι ℂ) v)
  | .query active addr p, x, v =>
    p.run x (Matrix.mulVec
      (Matrix.diagonal (fun i => if active i && x (addr i) then -1 else 1)) v)

def append : MaskedCircuit n ι → MaskedCircuit n ι → MaskedCircuit n ι
  | .done, q => q
  | .gate U p, q => .gate U (p.append q)
  | .query active addr p, q => .query active addr (p.append q)

theorem cost_append (p q : MaskedCircuit n ι) : (p.append q).cost = p.cost + q.cost := by
  induction p with
  | done => simp [append, cost]
  | gate U p ih => exact ih
  | query active addr p ih => simp [append, cost, ih, Nat.add_right_comm]

theorem run_append (p q : MaskedCircuit n ι) (x : Fin n → Bool) (v : ι → ℂ) :
    (p.append q).run x v = q.run x (p.run x v) := by
  induction p generalizing v with
  | done => rfl
  | gate U p ih => exact ih _
  | query active addr p ih => exact ih _

end MaskedCircuit

def algorithmEvolution {N w q : ℕ} (A : QuantumAlgorithm N w q)
    (x : Fin N → Bool) : ℕ → (QBasis N w → ℂ) → (QBasis N w → ℂ)
  | 0, v => Matrix.mulVec (A.U 0 : Matrix _ _ ℂ) v
  | t + 1, v => Matrix.mulVec (A.U (t + 1) : Matrix _ _ ℂ)
    (Matrix.mulVec (oracle x) (algorithmEvolution A x t v))

theorem algorithmEvolution_init {N w q : ℕ} (A : QuantumAlgorithm N w q)
    (x : Fin N → Bool) (t : ℕ) :
    algorithmEvolution A x t (Pi.single A.init 1) = A.stateAfter x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [algorithmEvolution, QuantumAlgorithm.stateAfter, ih]

theorem algorithmEvolution_smul {N w q : ℕ} (A : QuantumAlgorithm N w q)
    (x : Fin N → Bool) (t : ℕ) (v : QBasis N w → ℂ) (c : ℂ) :
    algorithmEvolution A x t (c • v) = c • algorithmEvolution A x t v := by
  induction t with
  | zero => exact Matrix.mulVec_smul _ _ _
  | succ t ih => simp only [algorithmEvolution, ih, Matrix.mulVec_smul]

/-- The supplied algorithm, with its bit queries expressed as masked phases. -/
def algorithmCircuit {N w q : ℕ} (A : QuantumAlgorithm N w q) :
    ℕ → MaskedCircuit N (QBasis N w)
  | 0 => .gate (A.U 0) .done
  | t + 1 => (algorithmCircuit A t).append
    (.gate (queryHadamard N w)
      (.query (fun s => s.2.1) (fun s => s.1)
        (.gate (A.U (t + 1) * queryHadamard N w) .done)))

theorem algorithmCircuit_cost {N w q : ℕ} (A : QuantumAlgorithm N w q) (t : ℕ) :
    (algorithmCircuit A t).cost = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [algorithmCircuit, MaskedCircuit.cost_append, MaskedCircuit.cost, ih]

theorem algorithmCircuit_run {N w q : ℕ} (A : QuantumAlgorithm N w q)
    (x : Fin N → Bool) (t : ℕ) (v : QBasis N w → ℂ) :
    (algorithmCircuit A t).run x v = algorithmEvolution A x t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [algorithmCircuit, MaskedCircuit.run_append, MaskedCircuit.run, ih,
      Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
    change Matrix.mulVec (A.U (t + 1) : Matrix (QBasis N w) (QBasis N w) ℂ)
      (Matrix.mulVec (queryHadamard N w : Matrix (QBasis N w) (QBasis N w) ℂ)
        (Matrix.mulVec (oraclePhase (w := w) x)
          (Matrix.mulVec (queryHadamard N w : Matrix (QBasis N w) (QBasis N w) ℂ)
            (algorithmEvolution A x t v)))) = _
    rw [queryHadamard_phase_mulVec]
    rfl

theorem algorithmCircuit_final {N w q : ℕ} (A : QuantumAlgorithm N w q)
    (x : Fin N → Bool) :
    (algorithmCircuit A q).run x (Pi.single A.init 1) = A.finalState x := by
  rw [algorithmCircuit_run, algorithmEvolution_init]
  rfl

variable {α : Type*} [Fintype α] [DecidableEq α]

def controlledAlgorithmCircuit {n N w q : ℕ} (A : α → QuantumAlgorithm N w q)
    (addr : α → Fin N → Fin n) : ℕ → MaskedCircuit n (QBasis N w × α)
  | 0 => .gate (blockUnitary (fun a => (A a).U 0)) .done
  | t + 1 => (controlledAlgorithmCircuit A addr t).append
    (.gate (controlledHadamard α N w)
      (.query (fun s => s.1.2.1) (fun s => addr s.2 s.1.1)
        (.gate (blockUnitary (fun a => (A a).U (t + 1)) * controlledHadamard α N w)
          .done)))

theorem controlledAlgorithmCircuit_cost {n N w q : ℕ}
    (A : α → QuantumAlgorithm N w q) (addr : α → Fin N → Fin n) (t : ℕ) :
    (controlledAlgorithmCircuit A addr t).cost = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [controlledAlgorithmCircuit, MaskedCircuit.cost_append, MaskedCircuit.cost, ih]

theorem controlledAlgorithmCircuit_run {n N w q : ℕ}
    (A : α → QuantumAlgorithm N w q) (addr : α → Fin N → Fin n)
    (x : Fin n → Bool) (t : ℕ) (v : QBasis N w × α → ℂ)
    (s : QBasis N w) (a : α) :
    (controlledAlgorithmCircuit A addr t).run x v (s, a) =
      algorithmEvolution (A a) (fun j => x (addr a j)) t (fun b => v (b, a)) s := by
  induction t generalizing s a with
  | zero => exact blockUnitary_mulVec _ _ _ _
  | succ t ih =>
    simp only [controlledAlgorithmCircuit, MaskedCircuit.run_append, MaskedCircuit.run,
      Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
    have hstep (v' : QBasis N w × α → ℂ) :
        Matrix.mulVec
          (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
          (Matrix.mulVec (addressedPhase addr x)
            (Matrix.mulVec
              (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) v')) =
          Matrix.mulVec
            (Matrix.blockDiagonal (fun a => oracle (w := w) (fun j => x (addr a j)))) v' := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, controlledHadamard_addressedPhase]
    change Matrix.mulVec
      (blockUnitary (fun a => (A a).U (t + 1)) : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
      (Matrix.mulVec
        (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
        (Matrix.mulVec (addressedPhase addr x)
          (Matrix.mulVec
            (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
            ((controlledAlgorithmCircuit A addr t).run x v)))) (s, a) = _
    rw [hstep, blockUnitary_mulVec]
    simp_rw [blockDiagonal_mulVec, ih]
    rfl

theorem controlledAlgorithmCircuit_final {n N w q : ℕ}
    (A : α → QuantumAlgorithm N w q) (addr : α → Fin N → Fin n)
    (x : Fin n → Bool) (weight : α → ℂ) (s : QBasis N w) (a : α) :
    (controlledAlgorithmCircuit A addr q).run x
      (fun sa => weight sa.2 * (Pi.single (A sa.2).init 1 : QBasis N w → ℂ) sa.1) (s, a) =
        weight a * (A a).finalState (fun j => x (addr a j)) s := by
  rw [controlledAlgorithmCircuit_run]
  change algorithmEvolution (A a) (fun j => x (addr a j)) q
    (weight a • (Pi.single (A a).init 1 : QBasis N w → ℂ)) s = _
  rw [algorithmEvolution_smul, algorithmEvolution_init]
  rfl

end Submission.Obl.Quantum__subinput_lift
