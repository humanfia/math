import Submission.Obl.Quartic__quantum_list_verification.Probability

set_option autoImplicit false

namespace Submission.Obl.Quartic__coherent_gap_amplification

open QueryComplexity
open Submission.Obl.Quartic__randomized_totalization
open Submission.Obl.Quartic__quantum_list_verification

/-- Coherent repetitions followed by an arbitrary classical decision on their outcomes. -/
theorem realize_repetitions {n w q : ℕ} (A : QuantumAlgorithm n w q) (r : ℕ)
    (test : (Fin r → QBasis n w) → Bool) :
    ∃ (W : ℕ) (B : QuantumAlgorithm n W (r * q)),
      ∀ x, B.acceptProb x = (Law.pi (fun _ : Fin r => measurement A x)).expect
        (fun u => indicator (test u = true)) := by
  classical
  let D : QuantumAlgorithm n w 0 := ⟨fun _ => 1, A.init, fun _ => false⟩
  have hcomp : ∃ (W : ℕ) (C : QuantumAlgorithm n W (r * q))
      (e : QBasis n W ≃ QBasis n w × (Fin r → QBasis n w)),
      ∀ (x : Fin n → Bool) (s : QBasis n w) (u : Fin r → QBasis n w),
        C.finalState x (e.symm (s, u)) =
          D.finalState x s * ∏ j, A.finalState x (u j) := by
    have h := tensor D r (fun _ _ => A)
    rw [Nat.zero_add] at h
    exact h
  obtain ⟨W, C, e, hc⟩ := hcomp
  let B : QuantumAlgorithm n W (r * q) :=
    ⟨C.U, C.init, fun z => test (e z).2⟩
  have hB (x : Fin n → Bool) : B.finalState x = C.finalState x := by
    simp only [QuantumAlgorithm.finalState, stateAfter_evolution]
    rfl
  refine ⟨W, B, ?_⟩
  intro x
  change (∑ z, if B.accept z then Complex.normSq (B.finalState x z) else 0) = _
  calc
    _ = ∑ z : QBasis n w × (Fin r → QBasis n w),
        Complex.normSq (D.finalState x z.1) *
          ((∏ j, Complex.normSq (A.finalState x (z.2 j))) *
            indicator (test z.2 = true)) := by
      apply Fintype.sum_equiv e
      intro z
      have hz := hc x (e z).1 (e z).2
      rw [e.symm_apply_apply] at hz
      rw [hB, hz]
      simp [B, indicator, Complex.normSq_mul, map_prod, mul_ite]
    _ = (∑ s, Complex.normSq (D.finalState x s)) *
        (Law.pi (fun _ : Fin r => measurement A x)).expect
          (fun u => indicator (test u = true)) := by
      rw [Fintype.sum_prod_type]
      simp only [Law.expect, Law.pi, measurement]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
    _ = _ := by rw [finalState_normSq, one_mul]

end Submission.Obl.Quartic__coherent_gap_amplification
