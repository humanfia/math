import Submission.Obl.Quartic__execute_samplers.Normalization
import Submission.Obl.Quartic__quantum_list_verification.Bind

set_option autoImplicit false

namespace Submission.Obl.Quartic__execute_samplers

open QueryComplexity
open scoped BigOperators

/-- Extra queries can be made on a fresh register whose outcome is discarded. -/
lemma padding : Padding := by
  classical
  intro n w q C A hq
  let r := 2 * (C + 1) - q
  let dummy : QuantumAlgorithm n 1 r :=
    ⟨fun _ => 1, (A.init.1, false, ⟨0, by decide⟩), fun _ => false⟩
  obtain ⟨W, D, e, hD⟩ :=
    Submission.Obl.Quartic__quantum_list_verification.bind A (fun _ => dummy)
  have hcost : q + r = 2 * (C + 1) := by dsimp [r]; omega
  have result : ∃ (W : ℕ) (B : QuantumAlgorithm n W (q + r))
      (decode : QBasis n W → QBasis n w),
      ∀ x f, massExpect B x (fun s => f (decode s)) = massExpect A x f := by
    refine ⟨W, D, fun s => (e s).1, ?_⟩
    intro x f
    unfold massExpect
    calc
      (∑ s, f (e s).1 * Complex.normSq (D.finalState x s)) =
          ∑ s : QBasis n w × QBasis n 1,
            f s.1 * (Complex.normSq (A.finalState x s.1) *
              Complex.normSq (dummy.finalState x s.2)) := by
        apply Fintype.sum_equiv e
        intro s
        have he := hD x (e s).1 (e s).2
        rw [e.symm_apply_apply] at he
        rw [he, Complex.normSq_mul]
      _ = ∑ s, f s * Complex.normSq (A.finalState x s) := by
        rw [Fintype.sum_prod_type]
        simp_rw [← mul_assoc, ← Finset.mul_sum, normalized dummy x, mul_one]
  rw [hcost] at result
  exact result

end Submission.Obl.Quartic__execute_samplers
