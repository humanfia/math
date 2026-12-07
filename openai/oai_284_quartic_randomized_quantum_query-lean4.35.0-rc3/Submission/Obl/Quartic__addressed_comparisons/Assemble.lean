import Submission.Obl.Quartic__addressed_comparisons.Pipeline
import Submission.Obl.Quartic__addressed_comparisons.Bernoulli
import Submission.Obl.Quartic__addressed_comparisons.Cost

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_comparisons

open Submission.Lib.QuarticCertificate QueryComplexity

/-- The addressed comparison theorem follows from the three exact quantum constructions. -/
theorem assemble
    (hlift : LiftStatement) (hprod : ProductStatement) (hcont : ContinuationStatement)
    (c : ℕ) (_hc : 1 ≤ c) :
    ∃ C b : ℕ, 1 ≤ C ∧
      ∀ (t N S : ℕ) (P : (Fin N → Bool) → Option Bool)
        (E : (Fin N → Bool) → Fin S → Bool)
        (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)),
        1 ≤ N →
        (∀ d : ℕ, ∃ (w q : ℕ) (A : QuantumAlgorithm N w q),
          q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b →
            (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) →
        ∃ (w q : ℕ)
          (comp : Fin (4 ^ t) → Fin (4 ^ t) → QuantumAlgorithm
            (Fintype.card (BitIndex (4 ^ t) (40 * (t + 1)) (2 * t) N S)) w q),
          1 ≤ q ∧ (q : ℝ) ≤ (C : ℝ) * (t + 1 : ℝ) ^ b ∧
          (∀ x i, (comp i i).acceptProb x = 0) ∧
          (∀ x i j, i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) ∧
          (∀ x i, (∃ s, WinsAt P E decode (readInput x) i s) → ∀ j, j ≠ i →
            1 - 1 / (1000 * (rounds t : ℝ)) ≤ (comp i j).acceptProb x) := by
  refine ⟨2000 * (c + 1), 2, by omega, ?_⟩
  intro t N S P E decode hN hAlg
  obtain ⟨w₀, q₀, A, hcost, herror⟩ := hAlg (20 * (t + 1))
  obtain ⟨W, comp, hbounds, hcomp⟩ := comparison_pipeline hlift hprod hcont
    (4 ^ t) (40 * (t + 1)) (2 * t) N S w₀ q₀ A decode
    (Nat.one_le_pow t 4 (by norm_num)) hN
  refine ⟨W, 2 * (40 * (t + 1) * q₀) + 2 * (2 * (2 * t) + 2) + 1,
    comp, by omega, comparison_cost c t q₀ hcost, ?_, ?_, ?_⟩
  · intro x i
    rw [hcomp]
    exact comparisonProbability_self _ _ _ _
  · intro x i j hij
    rw [hcomp, hcomp]
    exact (bernoulli_comparison_guarantees P E decode x
      (fun i h => A.acceptProb (columnInput (readInput x) i h))
      (fun i h => (hbounds x i h).1) (fun i h => (hbounds x i h).2)
      (fun i h b hb => herror _ b hb)).2.1 i j hij
  · intro x i hi j hji
    obtain ⟨s, hs⟩ := hi
    rw [hcomp]
    exact (bernoulli_comparison_guarantees P E decode x
      (fun i h => A.acceptProb (columnInput (readInput x) i h))
      (fun i h => (hbounds x i h).1) (fun i h => (hbounds x i h).2)
      (fun i h b hb => herror _ b hb)).2.2 i s hs j hji

end Submission.Obl.Quartic__addressed_comparisons
