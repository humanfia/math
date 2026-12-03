import Mathlib
import ChallengeDeps
import Submission.Obl.br3_cutoff_endpoint_decay.PowerCutoff
set_option linter.unusedVariables false

/-!
# `Submission.br3_cutoff_endpoint_decay`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_cutoff_endpoint_decay`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_cutoff_endpoint_decay/`
belong to this obligation.
-/

theorem Submission.br3_cutoff_endpoint_decay : ∀ β : ℝ, 0 < β → ∀ ψ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → (∀ t : ℝ, (3 / 2 : ℝ) ≤ t → ψ t = 0) → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ‖(∫ t in (0 : ℝ)..2, ((t ^ (β) : ℝ) : ℂ) * ψ t * Complex.exp ((-(2 * Real.pi * Complex.I * (R : ℂ))) * (t : ℂ)))‖ ≤ C * R ^ (-β - 1) ∧ ‖(∫ t in (0 : ℝ)..2, ((t ^ (β) : ℝ) : ℂ) * ψ t * Complex.exp ((2 * Real.pi * Complex.I * (R : ℂ)) * (t : ℂ)))‖ ≤ C * R ^ (-β - 1) := by
  intro β hβ ψ hψ hvan
  obtain ⟨C, hC, hbound⟩ :=
    Submission.Obl.br3_cutoff_endpoint_decay.power_cutoff_integral_bound β hβ.le hψ
      (fun t ht => hvan t ht.le)
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hq : (2 * Real.pi * Complex.I * (R : ℂ)).re = 0 := by simp
  have hqn : ‖2 * Real.pi * Complex.I * (R : ℂ)‖ = 2 * Real.pi * R := by
    simp [abs_of_nonneg Real.pi_pos.le, abs_of_nonneg hR0]
  have hRq : R ≤ ‖2 * Real.pi * Complex.I * (R : ℂ)‖ := by
    rw [hqn]
    nlinarith [Real.pi_gt_three]
  constructor
  · apply hbound R hR (-(2 * Real.pi * Complex.I * (R : ℂ)))
    · simp
    · simpa using hRq
  · exact hbound R hR (2 * Real.pi * Complex.I * (R : ℂ)) hq hRq
