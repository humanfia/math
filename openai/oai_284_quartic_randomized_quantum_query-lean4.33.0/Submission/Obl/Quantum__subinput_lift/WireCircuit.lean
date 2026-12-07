/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.MaskedCircuit

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open QueryComplexity

variable {α : Type*} [Fintype α] [DecidableEq α]

def wireValue {n N : ℕ} (wire : α → Fin N → Fin n ⊕ Bool)
    (x : Fin n → Bool) (a : α) (j : Fin N) : Bool :=
  (wire a j).elim x id

def wireAddress {n N w : ℕ} (wire : α → Fin N → Fin n ⊕ Bool) (fallback : Fin n)
    (s : QBasis N w × α) : Fin n :=
  (wire s.2 s.1.1).elim id (fun _ => fallback)

def wireActive {n N w : ℕ} (wire : α → Fin N → Fin n ⊕ Bool)
    (s : QBasis N w × α) : Bool :=
  s.1.2.1 && (wire s.2 s.1.1).isLeft

def wireConstant {n N w : ℕ} (wire : α → Fin N → Fin n ⊕ Bool)
    (s : QBasis N w × α) : Bool :=
  s.1.2.1 && (wire s.2 s.1.1).elim (fun _ => false) id

def wireConstantUnitary {n N w : ℕ} (wire : α → Fin N → Fin n ⊕ Bool) :
    Matrix.unitaryGroup (QBasis N w × α) ℂ :=
  signUnitary (wireConstant wire)

def wireQueryPhase {n N w : ℕ} (wire : α → Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) (x : Fin n → Bool) :
    Matrix (QBasis N w × α) (QBasis N w × α) ℂ :=
  Matrix.diagonal (fun s => if wireActive wire s && x (wireAddress wire fallback s) then -1 else 1)

theorem wirePhase_split {n N w : ℕ} (wire : α → Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) (x : Fin n → Bool) :
    (wireConstantUnitary (w := w) wire : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) *
      wireQueryPhase wire fallback x = familyPhase (wireValue wire x) := by
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext ⟨⟨j, b, z⟩, a⟩
  cases h : wire a j with
  | inl i =>
    cases b <;> cases x i <;>
      simp [wireConstant, wireActive, wireAddress, wireValue, h]
  | inr c =>
    cases b <;> cases c <;>
      simp [wireConstant, wireActive, wireAddress, wireValue, h]

/-- Known Boolean wires add only a free diagonal gate. -/
theorem controlledHadamard_wirePhase {n N w : ℕ}
    (wire : α → Fin N → Fin n ⊕ Bool) (fallback : Fin n) (x : Fin n → Bool) :
    (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) *
      (wireConstantUnitary (w := w) wire : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) *
      wireQueryPhase wire fallback x *
      (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) =
      Matrix.blockDiagonal (fun a => oracle (w := w) (wireValue wire x a)) := by
  rw [Matrix.mul_assoc _ _ (wireQueryPhase wire fallback x), wirePhase_split,
    controlledHadamard_familyPhase]

def wiredAlgorithmCircuit {n N w q : ℕ} (A : α → QuantumAlgorithm N w q)
    (wire : α → Fin N → Fin n ⊕ Bool) (fallback : Fin n) :
    ℕ → MaskedCircuit n (QBasis N w × α)
  | 0 => .gate (blockUnitary (fun a => (A a).U 0)) .done
  | t + 1 => (wiredAlgorithmCircuit A wire fallback t).append
    (.gate (controlledHadamard α N w)
      (.query (wireActive wire) (wireAddress wire fallback)
        (.gate (blockUnitary (fun a => (A a).U (t + 1)) * controlledHadamard α N w *
          wireConstantUnitary wire) .done)))

theorem wiredAlgorithmCircuit_cost {n N w q : ℕ}
    (A : α → QuantumAlgorithm N w q) (wire : α → Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) (t : ℕ) :
    (wiredAlgorithmCircuit A wire fallback t).cost = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [wiredAlgorithmCircuit, MaskedCircuit.cost_append, MaskedCircuit.cost, ih]

theorem wiredAlgorithmCircuit_run {n N w q : ℕ}
    (A : α → QuantumAlgorithm N w q) (wire : α → Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) (x : Fin n → Bool) (t : ℕ) (v : QBasis N w × α → ℂ)
    (s : QBasis N w) (a : α) :
    (wiredAlgorithmCircuit A wire fallback t).run x v (s, a) =
      algorithmEvolution (A a) (wireValue wire x a) t (fun b => v (b, a)) s := by
  induction t generalizing s a with
  | zero => exact blockUnitary_mulVec _ _ _ _
  | succ t ih =>
    simp only [wiredAlgorithmCircuit, MaskedCircuit.run_append, MaskedCircuit.run,
      Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
    have hstep (v' : QBasis N w × α → ℂ) :
        Matrix.mulVec
          (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
          (Matrix.mulVec
            (wireConstantUnitary (w := w) wire : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
            (Matrix.mulVec (wireQueryPhase wire fallback x)
              (Matrix.mulVec
                (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ) v'))) =
          Matrix.mulVec (Matrix.blockDiagonal
            (fun a => oracle (w := w) (wireValue wire x a))) v' := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        controlledHadamard_wirePhase]
    change Matrix.mulVec
      (blockUnitary (fun a => (A a).U (t + 1)) : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
      (Matrix.mulVec
        (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
        (Matrix.mulVec
          (wireConstantUnitary (w := w) wire : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
          (Matrix.mulVec (wireQueryPhase wire fallback x)
            (Matrix.mulVec
              (controlledHadamard α N w : Matrix (QBasis N w × α) (QBasis N w × α) ℂ)
              ((wiredAlgorithmCircuit A wire fallback t).run x v))))) (s, a) = _
    rw [hstep, blockUnitary_mulVec]
    simp_rw [blockDiagonal_mulVec, ih]
    rfl

theorem wiredAlgorithmCircuit_final {n N w q : ℕ}
    (A : α → QuantumAlgorithm N w q) (wire : α → Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) (x : Fin n → Bool) (weight : α → ℂ)
    (s : QBasis N w) (a : α) :
    (wiredAlgorithmCircuit A wire fallback q).run x
      (fun sa => weight sa.2 * (Pi.single (A sa.2).init 1 : QBasis N w → ℂ) sa.1) (s, a) =
        weight a * (A a).finalState (wireValue wire x a) s := by
  rw [wiredAlgorithmCircuit_run]
  change algorithmEvolution (A a) (wireValue wire x a) q
    (weight a • (Pi.single (A a).init 1 : QBasis N w → ℂ)) s = _
  rw [algorithmEvolution_smul, algorithmEvolution_init]
  rfl

end Submission.Obl.Quantum__subinput_lift
