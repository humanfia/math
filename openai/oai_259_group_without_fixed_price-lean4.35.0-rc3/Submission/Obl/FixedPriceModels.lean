import Submission.Obl.FixedPriceModels.Existence
import Submission.Obl.FixedPriceModels.Freeness
set_option linter.unusedVariables false

/-!
# `Submission.FixedPriceModels`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FixedPriceModels`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FixedPriceModels/`
belong to this obligation.
-/

theorem Submission.FixedPriceModels : ∀ (u : Fin 100 → FreeGroup (Fin 100)), u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i) → ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧ ∃ (n : ℕ → ℕ) (σ : (k : ℕ) → (FreeGroup (Fin 100)) →* Equiv.Perm (Fin (n k))), (∀ k : ℕ, 0 < n k) ∧ Filter.Tendsto n Filter.atTop Filter.atTop ∧ (∀ g : FreeGroup (Fin 100), g ≠ 1 → Filter.Tendsto (fun k : ℕ => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ)) Filter.atTop (nhds (0 : ℝ))) ∧ ∀ k : ℕ, 1 ≤ α * (n k : ℝ) ∧ 100 * (Set.ncard {v : Fin (n k) | ¬ Function.Injective (fun i : Fin 100 => σ k ((u i)⁻¹) v) ∨ ∃ y : Fin (n k), y ≠ v ∧ 2 ≤ Set.ncard (Set.range (fun i : Fin 100 => σ k ((u i)⁻¹) v) ∩ Set.range (fun i : Fin 100 => σ k ((u i)⁻¹) y))} : ℝ) ≤ α * (n k : ℝ) ∧ (∀ T : Finset (Fin (n k)), 1 ≤ T.card → (T.card : ℝ) ≤ α * (n k : ℝ) → 96 * T.card < Set.ncard {v : Fin (n k) | ∃ z ∈ T, ∃ i : Fin 100, σ k ((u i)⁻¹) z = v}) := by
  exact Submission.Obl.FixedPriceModels.models_of_finite_models
    (Submission.Obl.FixedPriceModels.finite_models_of_fixed_expectation
      Submission.Obl.FixedPriceModels.expected_fixedFraction_tendsto_zero)
