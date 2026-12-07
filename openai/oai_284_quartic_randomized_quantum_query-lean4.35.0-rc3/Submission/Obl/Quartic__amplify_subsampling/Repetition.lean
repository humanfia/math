import Submission.Obl.Quartic__quantum_list_verification.Tensor
import Submission.Obl.Quartic__amplify_subsampling.RepeatedSubsampling

namespace Submission.Obl.Quartic__amplify_subsampling

open QueryComplexity

/-- Independently repeat an algorithm in fresh registers, retaining every raw outcome. -/
theorem exists_independent_repetitions {n w c : ℕ} (A : QuantumAlgorithm n w c) (R : ℕ) :
    ∃ (W : ℕ) (B : QuantumAlgorithm n W (R * c))
      (read : QBasis n W → (Fin R → QBasis n w)),
      ∀ (x : Fin n → Bool) (u : Fin R → QBasis n w),
        (∑ s, if read s = u then Complex.normSq (B.finalState x s) else 0) =
          ∏ j, Complex.normSq (A.finalState x (u j)) := by
  classical
  let seed : QuantumAlgorithm n w 0 := ⟨fun _ => 1, A.init, fun _ => false⟩
  have ht := Submission.Obl.Quartic__quantum_list_verification.tensor seed R (fun _ _ => A)
  rw [Nat.zero_add] at ht
  obtain ⟨W, B, e, he⟩ := ht
  refine ⟨W, B, fun s => (e s).2, ?_⟩
  intro x u
  calc
    _ = ∑ p : QBasis n w × (Fin R → QBasis n w),
        if p.2 = u then Complex.normSq (B.finalState x (e.symm p)) else 0 :=
      Fintype.sum_equiv e _ _ (fun s => by simp)
    _ = ∑ p : QBasis n w × (Fin R → QBasis n w),
        if p.2 = u then Complex.normSq (seed.finalState x p.1) *
          ∏ j, Complex.normSq (A.finalState x (p.2 j)) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rcases p with ⟨s, u'⟩
      rw [he]
      simp only [Complex.normSq_mul, map_prod]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← Finset.sum_mul,
        Submission.Obl.Quartic__quantum_list_verification.finalState_normSq seed x, one_mul]

/-- Independent repetition plus a first-success readout implements the finite product law. -/
theorem exists_first_success_repetition {n w c m : ℕ}
    (A : QuantumAlgorithm n w c) (sample : QBasis n w → Option (Fin m)) (R : ℕ) :
    ∃ (W : ℕ) (B : QuantumAlgorithm n W (R * c))
      (out : QBasis n W → Option (Fin m)),
      ∀ (x : Fin n → Bool) (i : Option (Fin m)),
        (∑ s, if out s = i then Complex.normSq (B.finalState x s) else 0) =
          ∑ u : Fin R → QBasis n w,
            if firstSuccess sample R u = i then
              ∏ j, Complex.normSq (A.finalState x (u j)) else 0 := by
  classical
  obtain ⟨W, B, read, hread⟩ := exists_independent_repetitions A R
  refine ⟨W, B, fun s => firstSuccess sample R (read s), ?_⟩
  intro x i
  exact readout_event_mass read _ _ (hread x) (fun u => firstSuccess sample R u = i)

end Submission.Obl.Quartic__amplify_subsampling
