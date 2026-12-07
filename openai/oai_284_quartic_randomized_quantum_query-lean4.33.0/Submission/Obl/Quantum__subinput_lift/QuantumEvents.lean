/- Original workspace helpers from o004, by x0013 and x0024. -/

import Submission.Obl.Quantum__subinput_lift.WireCircuit

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quantum__subinput_lift

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Measuring a retained control and its private quantum state gives the
corresponding weighted finite mixture, with no interference between controls. -/
theorem retained_event_factor (weight : α → ℂ) (state : α → β → ℂ)
    (event : α → β → Bool) :
    (∑ sa : β × α, if event sa.2 sa.1 then
      Complex.normSq (weight sa.2 * state sa.2 sa.1) else 0) =
      ∑ a, Complex.normSq (weight a) *
        ∑ b, if event a b then Complex.normSq (state a b) else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Complex.normSq_mul, Finset.mul_sum, mul_ite]

open QueryComplexity

variable [DecidableEq α]

theorem wiredAlgorithmCircuit_event {n N w q : ℕ}
    (A : α → QuantumAlgorithm N w q) (wire : α → Fin N → Fin n ⊕ Bool)
    (fallback : Fin n) (x : Fin n → Bool) (weight : α → ℂ)
    (event : α → QBasis N w → Bool) :
    (∑ sa : QBasis N w × α, if event sa.2 sa.1 then Complex.normSq
      ((wiredAlgorithmCircuit A wire fallback q).run x
        (fun sb => weight sb.2 * (Pi.single (A sb.2).init 1 : QBasis N w → ℂ) sb.1) sa)
      else 0) =
      ∑ a, Complex.normSq (weight a) *
        ∑ b, if event a b then Complex.normSq ((A a).finalState (wireValue wire x a) b) else 0 := by
  calc
    _ = ∑ sa : QBasis N w × α, if event sa.2 sa.1 then
        Complex.normSq (weight sa.2 * (A sa.2).finalState (wireValue wire x sa.2) sa.1)
        else 0 := by
      apply Finset.sum_congr rfl
      rintro ⟨s, a⟩ _
      rw [wiredAlgorithmCircuit_final]
    _ = _ := retained_event_factor weight
      (fun a => (A a).finalState (wireValue wire x a)) event

end Submission.Obl.Quantum__subinput_lift
