import Submission.Obl.Quartic__bounded_conjunction_search.Probability
import Submission.Obl.Quartic__execute_samplers

set_option autoImplicit false

namespace Submission.Obl.Quartic__bounded_conjunction_search

open QueryComplexity

/-- Specialize the existing finite sampler recurrence to fresh repeated trials. -/
theorem independent_repetition : ∃ L : ℕ, 1 ≤ L ∧
    ∀ (n w q a : ℕ) (A : QuantumAlgorithm n w q), 1 ≤ n →
      ∃ (W Q : ℕ) (B : QuantumAlgorithm n W Q),
        Q ≤ L * a * (q + 1) ∧ ∀ x, B.acceptProb x = A.acceptProb x ^ a := by
  classical
  obtain ⟨L, hL, execute⟩ := Submission.Quartic.execute_samplers
  refine ⟨L, hL, ?_⟩
  intro n w q a A hn
  let read : List (Fin 2) → QBasis n w → Option (Fin 2) :=
    fun _ s => some (if A.accept s then 1 else 0)
  obtain ⟨W, Q, B, output, hQ, hlen, law⟩ :=
    execute n 2 a q hn (by decide) (fun _ => w) (fun _ => q)
      (fun _ => A) read (fun _ _ => le_rfl)
  let C := retag B (fun s => decide ((0 : Fin 2) ∉ output s))
  refine ⟨W, Q, C, hQ, ?_⟩
  intro x
  let p : ℝ := A.acceptProb x
  let miss : ℕ → List (Fin 2) → ℝ := fun t h => if (0 : Fin 2) ∈ h then 0 else p ^ t
  have initial : ∀ h, miss 0 h = if (0 : Fin 2) ∈ h then 0 else 1 := by
    intro h
    simp [miss]
  have step : ∀ t h, miss (t + 1) h = if (0 : Fin 2) ∈ h then 0 else
      (∑ s, if read h s = none then Complex.normSq (A.finalState x s) else 0) +
      ∑ j : Fin 2,
        (∑ s, if read h s = some j then Complex.normSq (A.finalState x s) else 0) *
        miss t (j :: h) := by
    intro t h
    by_cases hz : (0 : Fin 2) ∈ h
    · simp [miss, hz]
    · have hp : (∑ s, if read h s = some (1 : Fin 2) then
          Complex.normSq (A.finalState x s) else 0) = p := by
        change _ = A.acceptProb x
        apply Finset.sum_congr rfl
        intro s hs
        cases ha : A.accept s <;> simp [read, ha]
      simp [miss, hz, read, Fin.sum_univ_two, pow_succ, ← hp, mul_comm]
  have inclusion := law x 0 miss initial step
  have hc : C.acceptProb x = ∑ s, if (0 : Fin 2) ∉ output s then
      Complex.normSq (B.finalState x s) else 0 := by
    simp [C, QuantumAlgorithm.acceptProb]
  rw [hc, complement_mass _ (fun s => (0 : Fin 2) ∈ output s) (finalState_normalized B x),
    inclusion]
  simp [miss, p]

end Submission.Obl.Quartic__bounded_conjunction_search
