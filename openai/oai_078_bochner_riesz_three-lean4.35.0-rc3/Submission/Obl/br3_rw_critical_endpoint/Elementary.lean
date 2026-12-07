import Submission.Lib.BR3Incidence
import Submission.Lib.BR3Wolff

namespace Submission.Obl.br3_rw_critical_endpoint

open Submission.Lib.BR3Incidence

lemma sharpExponent_critical {s : ℝ} (hs : s ≤ 1) :
    sharpExponent s (2 - s) = 1 := by
  unfold sharpExponent
  rw [show (2 - s + s) / 2 = 1 by ring]
  exact min_eq_left ((le_min_iff).mpr ⟨by linarith, le_rfl⟩)

/-- The classical collision estimate covers losses greater than `1-s`. -/
theorem estimate_of_classical_loss {s α : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hα : 1 - s < α) : Estimate s (2 - s) α := by
  classical
  let η : ℝ := (α - (1 - s)) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hsd : s < 2 - s := by linarith
  have hconst := energyConstant_pos hsd
  refine ⟨η, 1, 1 / (64 * energyConstant (2 - s) s), hη, zero_lt_one,
    by positivity, ?_⟩
  intro ρ hρ hρ1 P M T hcfg
  rw [sharpExponent_critical hs1.le]
  have hpow : ρ ^ (-1 + α) ≤ ρ ^ (-s + 2 * η) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [η]; linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity)) hcfg.mass_nonneg).trans
    (hcfg.energy_lower_bound hρ hρ1.le hη.le hs.le hsd le_rfl hs1.le)

/-- The two-lines estimate covers losses greater than `s/2`. -/
theorem estimate_of_wolff_loss {s α : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hα : s / 2 < α) : Estimate s (2 - s) α := by
  classical
  obtain ⟨η, D, c, hη, hD, hc, h⟩ :=
    Submission.Lib.BR3Wolff.wolff_estimate s (2 - s) (α - s / 2)
      hs (by linarith) (by linarith)
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P M T hcfg
  rw [sharpExponent_critical hs1.le]
  have heq : -(2 - s) / 2 + (α - s / 2) = -1 + α := by ring
  simpa only [heq] using h ρ hρ hρD P M T hcfg

/-- Only the small positive losses require the critical endpoint argument. -/
theorem estimates_of_small_losses
    (hsmall : ∀ s α : ℝ, 0 < s → s < 1 → 0 < α →
      α ≤ min (1 - s) (s / 2) → Estimate s (2 - s) α) :
    ∀ s α : ℝ, 0 < s → s < 1 → 0 < α → Estimate s (2 - s) α := by
  intro s α hs hs1 hα
  by_cases h : α ≤ min (1 - s) (s / 2)
  · exact hsmall s α hs hs1 hα h
  · rcases min_lt_iff.mp (not_le.mp h) with hclass | hwolff
    · exact estimate_of_classical_loss hs hs1 hclass
    · exact estimate_of_wolff_loss hs hs1 hwolff

end Submission.Obl.br3_rw_critical_endpoint
