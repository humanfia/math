import Submission.Obl.FixedPriceModels.Diagonal
import Submission.Obl.FixedPriceModels.Truncation

/-! # The finite-model existence statement implies the frozen model theorem -/

namespace Submission.Obl.FixedPriceModels

theorem models_of_finite_models
    (hmodels : ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧
      ∀ F : Finset (FreeGroup (Fin 100)), 1 ∉ F →
        ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
          ∃ σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n),
            Expands α σ ∧ ∀ g ∈ F, fixedFraction σ g < ε) :
    ∀ (u : Fin 100 → FreeGroup (Fin 100)), u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i) → ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧ ∃ (n : ℕ → ℕ) (σ : (k : ℕ) → (FreeGroup (Fin 100)) →* Equiv.Perm (Fin (n k))), (∀ k : ℕ, 0 < n k) ∧ Filter.Tendsto n Filter.atTop Filter.atTop ∧ (∀ g : FreeGroup (Fin 100), g ≠ 1 → Filter.Tendsto (fun k : ℕ => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ)) Filter.atTop (nhds (0 : ℝ))) ∧ ∀ k : ℕ, 1 ≤ α * (n k : ℝ) ∧ 100 * (Set.ncard {v : Fin (n k) | ¬ Function.Injective (fun i : Fin 100 => σ k ((u i)⁻¹) v) ∨ ∃ y : Fin (n k), y ≠ v ∧ 2 ≤ Set.ncard (Set.range (fun i : Fin 100 => σ k ((u i)⁻¹) v) ∩ Set.range (fun i : Fin 100 => σ k ((u i)⁻¹) y))} : ℝ) ≤ α * (n k : ℝ) ∧ (∀ T : Finset (Fin (n k)), 1 ≤ T.card → (T.card : ℝ) ≤ α * (n k : ℝ) → 96 * T.card < Set.ncard {v : Fin (n k) | ∃ z ∈ T, ∃ i : Fin 100, σ k ((u i)⁻¹) z = v}) := by
  intro u hu
  subst u
  obtain ⟨α, hα, hαsmall, hmodels⟩ := hmodels
  obtain ⟨n, σ, hnpos, hn, hfree, hexp⟩ := sequence_of_finite_models α hmodels
  obtain ⟨m, τ, hmpos, hm, hτ, hbounds⟩ :=
    truncate_models α hα n σ hnpos hn hfree hexp
  refine ⟨α, hα, hαsmall, m, τ, hmpos, hm, ?_, ?_⟩
  · simpa only [fixedFraction] using hτ
  · simpa only [badRows, Expands, rowLetter] using hbounds

end Submission.Obl.FixedPriceModels
