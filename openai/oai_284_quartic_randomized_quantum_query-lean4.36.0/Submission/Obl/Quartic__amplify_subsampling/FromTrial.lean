import Submission.Obl.Quartic__amplify_subsampling.Repetition

namespace Submission.Obl.Quartic__amplify_subsampling

open QueryComplexity

/-- Constant-success distribution-preserving trials give the full requested sampler. -/
theorem amplify_from_trial {n w c v q m T : ℕ}
    (A : QuantumAlgorithm n w c) (label : QBasis n w → Fin m)
    (B : QuantumAlgorithm n v q) (sample : QBasis n v → Option (Fin m))
    (factor : (Fin n → Bool) → ℝ)
    (hlabel : ∀ (x : Fin n → Bool) (i : Fin m),
      (∑ s, if sample s = some i then Complex.normSq (B.finalState x s) else 0) =
        factor x * (∑ s, if A.accept s = true ∧ label s = i then
          Complex.normSq (A.finalState x s) else 0))
    (hsuccess : ∀ x : Fin n → Bool,
      1 / (2 * (m : ℝ)) ≤ A.acceptProb x →
        1 / 8 ≤ ∑ i : Fin m, ∑ s,
          if sample s = some i then Complex.normSq (B.finalState x s) else 0)
    (hT : 1 ≤ T) :
    ∃ (W : ℕ) (C : QuantumAlgorithm n W ((10000 * T) * q))
      (out : QBasis n W → Option (Fin m)),
      ∀ x : Fin n → Bool,
        (∀ i : Fin m,
          (∑ s, if out s = some i then Complex.normSq (C.finalState x s) else 0) ≤
            (∑ s, if A.accept s = true ∧ label s = i then
              Complex.normSq (A.finalState x s) else 0) / A.acceptProb x) ∧
        (1 / (2 * (m : ℝ)) ≤ A.acceptProb x →
          (∑ s, if out s = none then Complex.normSq (C.finalState x s) else 0) ≤
            1 / (1000 * (T : ℝ))) := by
  classical
  obtain ⟨W, C, out, hout⟩ := exists_first_success_repetition B sample (10000 * T)
  refine ⟨W, C, out, ?_⟩
  intro x
  have htotal := Submission.Obl.Quartic__quantum_list_verification.finalState_normSq B x
  have hp : (∑ i : Fin m, ∑ s, if A.accept s = true ∧ label s = i then
      Complex.normSq (A.finalState x s) else 0) = A.acceptProb x := by
    simpa [QuantumAlgorithm.acceptProb] using
      sum_joint_mass (fun s => Complex.normSq (A.finalState x s)) A.accept label
  constructor
  · intro i
    rw [hout]
    have h := firstSuccess_subsampling (fun s => Complex.normSq (B.finalState x s))
      (fun _ => Complex.normSq_nonneg _) htotal sample
      (fun i => ∑ s, if A.accept s = true ∧ label s = i then
        Complex.normSq (A.finalState x s) else 0)
      (fun i => (joint_mass_le_total (fun s => Complex.normSq (A.finalState x s))
        (fun _ => Complex.normSq_nonneg _) A.accept label i).1)
      (factor x) (hlabel x) (10000 * T) i
    simpa [hp] using h
  · intro hthreshold
    rw [hout]
    exact firstSuccess_failure_bound (fun s => Complex.normSq (B.finalState x s))
      (fun _ => Complex.normSq_nonneg _) htotal sample (hsuccess x hthreshold) T hT

end Submission.Obl.Quartic__amplify_subsampling
