import Mathlib
import ChallengeDeps
import Submission.Obl.br3_rw_critical_endpoint.Conclusion
set_option linter.unusedVariables false

/-!
# `Submission.br3_rw_critical_endpoint`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_critical_endpoint`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_critical_endpoint/`
belong to this obligation.
-/

theorem Submission.br3_rw_critical_endpoint : ∀ s α : ℝ, 0 < s → s < 1 → 0 < α → ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (2 - s) * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-1 + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  intro s α hs hs1 hα
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.bound_all hs hs1 α hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P hP hbox hsep hnc m T hm hT
  exact hbound ρ hρ hρD P m T ⟨hP, hbox, hsep, hnc, hm, hT⟩
