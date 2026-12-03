import Submission.Obl.Quartic__quantum_list_verification.Basic
import Submission.Obl.Quartic__amplify_subsampling.Readout

namespace Submission.Obl.Quartic__amplify_subsampling

open QueryComplexity

/-- Total computational-basis mass of a standard-oracle algorithm. -/
theorem finalState_mass {n w c : ℕ} (A : QuantumAlgorithm n w c)
    (x : Fin n → Bool) : (∑ s, Complex.normSq (A.finalState x s)) = 1 :=
  Submission.Obl.Quartic__quantum_list_verification.finalState_normSq A x

/-- Every measurement event has mass in the unit interval. -/
theorem event_mass_bounds {n w c : ℕ} (A : QuantumAlgorithm n w c)
    (x : Fin n → Bool) (P : QBasis n w → Prop) [DecidablePred P] :
    0 ≤ (∑ s, if P s then Complex.normSq (A.finalState x s) else 0) ∧
      (∑ s, if P s then Complex.normSq (A.finalState x s) else 0) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun s _ => by split_ifs <;> first | exact Complex.normSq_nonneg _ | exact le_refl 0)
  · rw [← finalState_mass A x]
    exact Finset.sum_le_sum (fun s _ => by split_ifs <;> simp [Complex.normSq_nonneg])


end Submission.Obl.Quartic__amplify_subsampling
