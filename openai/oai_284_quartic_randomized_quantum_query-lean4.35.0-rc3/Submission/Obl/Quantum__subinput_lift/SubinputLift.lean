/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.CircuitOps
import Submission.Obl.Quantum__subinput_lift.PhaseCompilerOne

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

open QueryComplexity

def subinputLiftAlgorithm {n N w q : ℕ} (A : QuantumAlgorithm N w q)
    (addr : Fin N → Fin n) (fallback : Fin n) :
    QuantumAlgorithm n (Fintype.card (QBasis N w)) q :=
  MaskedCircuit.retagAlgorithm (by
    rw [MaskedCircuit.mapInputs_cost, algorithmCircuit_cost])
    (((algorithmCircuit A q).mapInputs addr).compileOne fallback A.init A.accept)

theorem subinputLiftAlgorithm_acceptProb {n N w q : ℕ} (A : QuantumAlgorithm N w q)
    (addr : Fin N → Fin n) (fallback : Fin n) (x : Fin n → Bool) :
    (subinputLiftAlgorithm A addr fallback).acceptProb x = A.acceptProb (x ∘ addr) := by
  rw [subinputLiftAlgorithm, MaskedCircuit.retagAlgorithm_acceptProb,
    MaskedCircuit.compileOne_acceptProb, MaskedCircuit.mapInputs_run, algorithmCircuit_final]
  rfl

/-- Input routing preserves the original query count, uniformly for any family
of routings, with a common finite workspace. -/
theorem sameCostSubinput :
    ∀ (n N w q : ℕ) (J : Type) [Fintype J]
      (A : QueryComplexity.QuantumAlgorithm N w q) (addr : J → Fin N → Fin n),
      1 ≤ n → 1 ≤ N →
      ∃ (W : ℕ) (B : J → QueryComplexity.QuantumAlgorithm n W q),
        (∀ (j : J) (x : Fin n → Bool),
          (B j).acceptProb x = A.acceptProb (fun i => x (addr j i))) ∧
        (∀ (j : J) (x : Fin n → Bool),
          (∑ z, Complex.normSq ((B j).finalState x z)) = 1) := by
  intro n N w q J _ A addr hn _
  let fallback : Fin n := ⟨0, by omega⟩
  refine ⟨Fintype.card (QBasis N w), fun j => subinputLiftAlgorithm A (addr j) fallback, ?_, ?_⟩
  · intro j x
    exact subinputLiftAlgorithm_acceptProb A (addr j) fallback x
  · intro j x
    exact finalState_mass (subinputLiftAlgorithm A (addr j) fallback) x

end Submission.Obl.Quantum__subinput_lift
