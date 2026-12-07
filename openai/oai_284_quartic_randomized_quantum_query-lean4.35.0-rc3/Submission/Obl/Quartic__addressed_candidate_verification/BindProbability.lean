import Submission.Obl.Quartic__addressed_candidate_verification.Dimensions

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity

/-- Acceptance after one fresh controlled continuation is the branch average. -/
theorem bind_probability {n w q v p : ℕ} (hn : 1 ≤ n) (A : QuantumAlgorithm n w q)
    (B : QBasis n w → QuantumAlgorithm n v p) :
    ∃ (C : QuantumAlgorithm n (w * (n * 2 * v)) (q + p)),
      ∀ x, C.acceptProb x =
        ∑ s, Complex.normSq (A.finalState x s) * (B s).acceptProb x := by
  classical
  obtain ⟨W, D, e, hD⟩ := Submission.Obl.Quartic__quantum_list_verification.bind A B
  have hW : W = w * (n * 2 * v) := by
    simpa only [QBasis, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.mul_assoc] using workspace_eq_of_basis_equiv hn e
  subst W
  let C : QuantumAlgorithm n (w * (n * 2 * v)) (q + p) :=
    ⟨D.U, D.init, fun z => (B (e z).1).accept (e z).2⟩
  have hC : ∀ x, C.finalState x = D.finalState x := by
    intro x
    simp only [QuantumAlgorithm.finalState,
      Submission.Obl.Quartic__quantum_list_verification.stateAfter_evolution]
    rfl
  refine ⟨C, ?_⟩
  intro x
  unfold QuantumAlgorithm.acceptProb
  calc
    _ = ∑ z : QBasis n w × QBasis n v,
        if (B z.1).accept z.2 then
          Complex.normSq (A.finalState x z.1 * (B z.1).finalState x z.2) else 0 := by
      apply Fintype.sum_equiv e
      intro z
      change (if (B (e z).1).accept (e z).2 then Complex.normSq (C.finalState x z) else 0) = _
      rw [hC]
      have h := hD x (e z).1 (e z).2
      simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h
      rw [h]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [QuantumAlgorithm.acceptProb, Complex.normSq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      cases ht : (B s).accept t <;> simp [ht]

end Submission.Obl.Quartic__addressed_candidate_verification
