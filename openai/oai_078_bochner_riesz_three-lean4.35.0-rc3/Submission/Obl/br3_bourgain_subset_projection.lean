import Mathlib
import ChallengeDeps
import Submission.Obl.br3_bourgain_subset_projection.BalancedExpansion
import Submission.Obl.br3_bourgain_subset_projection.Glue
set_option linter.unusedVariables false

/-!
# `Submission.br3_bourgain_subset_projection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_bourgain_subset_projection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_bourgain_subset_projection/`
belong to this obligation.
-/

namespace Submission.Obl.br3_bourgain_subset_projection

/-- Specialize the proved Cartesian expansion to the dimensions used by extraction. -/
theorem balanced_expansion : BalancedExpansion := by
  classical
  intro t k ht ht2 hk
  obtain ⟨η, D, hη, hD, hD1, hexp⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.balanced_graph_expansion
      (1-t/2) (k/64) (k/64) (by linarith) (by positivity) (by positivity)
  refine ⟨η, D, hη, hD, ?_⟩
  intro ρ hρ hρD A B C hC hCbox hAB hABC
  have hρ1 : ρ ≤ 1 := hρD.le.trans hD1
  have hA := hAB A (by simp)
  have hB := hAB B (by simp)
  have hNC : ∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), ∀ y r : ℝ, ρ ≤ r →
      ((U.filter (fun x => dist x y ≤ r)).card : ℝ) ≤
        ρ ^ (-η) * r ^ (k/64) * U.card := by
    intro U hU
    exact all_radius_bound hρ hρ1 hη.le (by positivity) U (hABC U hU)
  apply hexp ρ (t/2) (ρ ^ (-η)) hρ hρD.le (by linarith) (by linarith)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith))
    le_rfl A B C hA.1 hB.1 hC hCbox
  · intro U hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with hUA | hUB
    · exact hNC U (by simp [hUA])
    · exact hNC U (by simp [hUB])
  · exact hNC C (by simp)
  · intro U hU
    simpa only [Real.dist_eq] using (hAB U hU).2.1
  · simpa only [neg_div] using hA.2.2.2
  · simpa only [neg_div] using hB.2.2.2
  · exact hA.2.2.1
  · exact hB.2.2.1

end Submission.Obl.br3_bourgain_subset_projection

theorem Submission.br3_bourgain_subset_projection : ∀ t k : ℝ, 0 < t → t < 2 → 0 < k → k ≤ min 1 t → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) → δ ^ (-t) ≤ (P.card : ℝ) → (P.card : ℝ) ≤ δ ^ (-t-h) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), δ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * P.card) → ∀ S : Finset ℝ, S.Nonempty → (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y|) → (∀ x r : ℝ, δ ≤ r → r ≤ 1 → ((S.filter (fun y => |y-x| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ k * S.card) → ∃ a ∈ S, ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ P → δ ^ e * P.card ≤ (Q.card : ℝ) → δ ^ (-t/2-e) ≤ ((Q.image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ) := by
  exact Submission.Obl.br3_bourgain_subset_projection.of_balanced_expansion
    Submission.Obl.br3_bourgain_subset_projection.balanced_expansion
