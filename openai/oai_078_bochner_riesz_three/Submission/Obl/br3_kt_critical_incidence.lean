import Submission.Obl.br3_kt_critical_incidence.CriticalIncidence

open scoped BigOperators

theorem Submission.br3_kt_critical_incidence : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ ρ C d e : ℝ, 0 < ρ → ρ ≤ 1 → 1 ≤ C → 0 ≤ d → 0 ≤ e → d + e = 3 → ∀ P L : Finset (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ l ∈ L, |l 0| ≤ 1 ∧ |l 1| ≤ 1) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * (r / ρ) ^ d) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → ((L.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ C * (r / ρ) ^ e) → (∑ x ∈ P, ((L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ ρ)).card : ℝ)) ≤ B * C * ρ ^ (-ε) * Real.sqrt ((P.card : ℝ) * L.card / ρ) := by
  exact Submission.Obl.br3_kt_critical_incidence.critical_katzTao_incidence
