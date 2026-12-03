import Mathlib
import ChallengeDeps
import Submission.Obl.br3_isotropic_grid_projections.D1
import Submission.Obl.br3_isotropic_grid_projections.D2
set_option linter.unusedVariables false

/-!
# `Submission.br3_isotropic_grid_projections`

The two-slope bound and the three-slope adjugate/Loomis–Whitney bound give a
common constant for dimensions one and two.
-/

theorem Submission.br3_isotropic_grid_projections : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (d = 1 ∨ d = 2) → ∀ v : Fin (d + 1) → Fin d → ℝ, (∀ j k, |v j k| ≤ 2) → ∀ D : ℝ, 0 < D → D ≤ |Matrix.det (fun i j : Fin (d + 1) => Fin.cases (1 : ℝ) (fun k => v j k) i)| → ∀ E : Finset (Fin (d + 1) → ℤ), (E.card : ℝ) ^ d ≤ C / D ^ 6 * ∏ j : Fin (d + 1), ((E.image (fun x => fun k : Fin d => ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ) := by
  classical
  let C₁ : ℝ := 102400
  have hC₁ : 0 < C₁ := by norm_num [C₁]
  have h₁ := Submission.Obl.br3_isotropic_grid_projections.d1_bound
  obtain ⟨C₂, hC₂, h₂⟩ := Submission.Obl.br3_isotropic_grid_projections.d2_bound
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro d hd
  rcases hd with rfl | rfl
  · intro v hv D hD hdet E
    refine (h₁ v hv D hD hdet E).trans ?_
    apply mul_le_mul_of_nonneg_right
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₂.le)
        (pow_nonneg hD.le 6)
    · exact Finset.prod_nonneg (fun j hj => Nat.cast_nonneg _)
  · intro v hv D hD hdet E
    refine (h₂ v hv D hD hdet E).trans ?_
    apply mul_le_mul_of_nonneg_right
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₁.le)
        (pow_nonneg hD.le 6)
    · exact Finset.prod_nonneg (fun j hj => Nat.cast_nonneg _)
