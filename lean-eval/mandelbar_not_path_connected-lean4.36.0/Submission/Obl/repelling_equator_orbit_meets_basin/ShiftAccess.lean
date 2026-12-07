import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Repelling

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- Translate an access on the entire continuation back into the supplied left
chart, adding a multiple of ten to its even return time. -/
lemma shift_even_access_to_left {c z : ℂ} {Ψ : ℂ → ℂ} {R a b : ℝ} {m : ℕ} {D : Set ℂ}
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (ha : (Tantibar c)^[2 * m] (repellingContinuation c Ψ R a) = z)
    (hba : b < a)
    (hbefore : ∀ s < a, (Tantibar c)^[2 * m] (repellingContinuation c Ψ R s) ≠ z)
    (hbD : (Tantibar c)^[2 * m] (repellingContinuation c Ψ R b) ∈ D) :
    ∃ n : ℕ, ∃ A B : ℝ, A < -R - 2 ∧ B < -R - 2 ∧
      (Tantibar c)^[2 * n] (Ψ (A : ℂ)) = z ∧
      (∀ s ∈ uIcc A B, s ≠ A → (Tantibar c)^[2 * n] (Ψ (s : ℂ)) ≠ z) ∧
      (Tantibar c)^[2 * n] (Ψ (B : ℂ)) ∈ D := by
  obtain ⟨N, hN⟩ := exists_nat_gt (a + R + 2)
  let A : ℝ := a - N
  let B : ℝ := b - N
  have hA : A < -R - 2 := by dsimp [A]; linarith
  have hBA : B < A := by dsimp [A, B]; linarith
  have hB : B < -R - 2 := hBA.trans hA
  have heq (s : ℝ) (hs : s ≤ A) :
      (Tantibar c)^[2 * (m + 5 * N)] (Ψ (s : ℂ)) =
        (Tantibar c)^[2 * m] (repellingContinuation c Ψ R ((s + N : ℝ) : ℂ)) := by
    rw [show 2 * (m + 5 * N) = 2 * m + 10 * N by omega, iterate_add_apply,
      ofReal_add, ofReal_natCast, repellingContinuation_add_nat he,
      repellingContinuation_of_left he (show (s : ℂ).re < -R - 2 from hs.trans_lt hA)]
  refine ⟨m + 5 * N, A, B, hA, hB, ?_, ?_, ?_⟩
  · rw [heq A le_rfl]
    simpa only [A, sub_add_cancel] using ha
  · intro s hs hsA
    have hsle : s ≤ A := by simpa only [max_eq_left hBA.le] using hs.2
    have hslt : s < A := lt_of_le_of_ne hsle hsA
    rw [heq s hsle]
    apply hbefore
    dsimp [A] at hslt
    linarith
  · rw [heq B hBA.le]
    simpa only [B, sub_add_cancel] using hbD

end Submission.Obl.repelling_equator_orbit_meets_basin
