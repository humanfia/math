import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Attainable

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

/-- Choose every small step error before the analytic class and its
precision thresholds. -/
theorem exists_step_error {γ α h ε outTol ρ depthDelta : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hh : 0 < h) (hε : 0 < ε)
    (hout : 0 < outTol) (hρ : 0 < ρ) (hdepth : 0 < depthDelta) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 100 * ν ≤ h ∧ 1000 * ν ≤ ε ∧
      100 * ν ≤ outTol * ρ ∧ 10000 * ν ≤ depthDelta ∧ 100000 * ν ≤ γ * α := by
  let ν := min 1 (min (h / 100) (min (ε / 1000)
    (min (outTol * ρ / 100) (min (depthDelta / 10000) (γ * α / 100000)))))
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have H : ν ≤ min 1 (min (h / 100) (min (ε / 1000)
      (min (outTol * ρ / 100) (min (depthDelta / 10000) (γ * α / 100000))))) := le_rfl
  simp only [le_min_iff] at H
  rcases H with ⟨h1, hh', hε', hout', hd', hγα⟩
  refine ⟨ν, hν, h1, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Incoming accuracy precedes the analytic class. It pays for the
physical floor and the prepared start with room in the current deficit. -/
theorem exists_step_incoming_tolerance {ν h β δ₀ : ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hβ : 0 < β) (hδ₀ : 0 < δ₀) :
    ∃ inTol : ℝ, 0 < inTol ∧ inTol ≤ ν ∧ inTol / h ≤ β / 6 ∧
      12 * inTol / h ≤ δ₀ ∧ 1200 * (12 * inTol / h) / h ≤ ν / 10 := by
  let inTol := min (ν / 100) (min (β * h / 12)
    (min (δ₀ * h / 24) (ν * h ^ 2 / 1000000)))
  have hin : 0 < inTol := by dsimp only [inTol]; positivity
  have H : inTol ≤ min (ν / 100) (min (β * h / 12)
      (min (δ₀ * h / 24) (ν * h ^ 2 / 1000000))) := le_rfl
  simp only [le_min_iff] at H
  rcases H with ⟨h1, h2, h3, h4⟩
  refine ⟨inTol, hin, by linarith, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hh).mpr
    nlinarith only [h2, hβ, hh]
  · apply (div_le_iff₀ hh).mpr
    nlinarith only [h3, hδ₀, hh]
  · apply (div_le_iff₀ hh).mpr
    have hdiv : 12 * inTol / h ≤ ν * h / 12000 := by
      apply (div_le_iff₀ hh).mpr
      nlinarith only [h4, hν, hh]
    nlinarith only [hdiv, hν, hh]

/-- The native mean-count loss is below the scheduled selection margin. -/
theorem step_mean_loss_le {ν ε delta Ecoh ell ξ eI l2 : ℝ}
    (hν : 0 ≤ ν) (hsmall : 1000 * ν ≤ ε)
    (hdelta : delta ≤ 30 * ν) (hcoh : Ecoh / ell ≤ 3 * ν)
    (hξ : ξ ≤ ν / 1000) (hin : eI ≤ 13 * ν) (hlog : l2 ≤ ν) :
    2 * delta + 6 * ν + 2 * (Ecoh / ell) + 2 * ξ + 2 * ν + 2 * ν + eI + l2 ≤ ε / 2 := by
  linarith only [hν, hsmall, hdelta, hcoh, hξ, hin, hlog]

/-- Conditioning the high-count event and forming the earlier test
respects the prescribed outgoing tolerance. -/
theorem step_outgoing_deficit_le {ν ρ outTol l2 t : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hout : 0 < outTol)
    (hsmall : 100 * ν ≤ outTol * ρ) (hlog : l2 ≤ ν) (ht : t ≤ 1) :
    (3 / 2 : ℝ) * ((30 * ν + (3 / 2 : ℝ) * l2 + ν * t) / ρ + 5 * ν) - ν ≤ outTol := by
  have hnρ : ν / ρ ≤ outTol / 100 := (div_le_iff₀ hρ).mpr (by linarith only [hsmall])
  have hn : ν ≤ outTol / 100 := by nlinarith only [hsmall, hρ1, hout]
  have hnum : 30 * ν + (3 / 2 : ℝ) * l2 + ν * t ≤ (65 / 2 : ℝ) * ν := by
    nlinarith only [hlog, ht, hν]
  have hdiv := div_le_div_of_nonneg_right hnum hρ.le
  have heq : ((65 / 2 : ℝ) * ν) / ρ = (65 / 2 : ℝ) * (ν / ρ) := by ring
  rw [heq] at hdiv
  linarith only [hdiv, hnρ, hn, hout]

/-- The fixed schedule supplies the gap in aspect and the positive
earlier time needed by both depth selection and the prepared start. -/
theorem schedule_step_bounds {γ α κ r h : ℝ} {q i : ℕ}
    (hγ : 0 < γ) (hs : ForcedSchedule γ α κ 10000 q r h) (hi : i < q) :
    let t := r - 2 * (i : ℝ) * h
    h ≤ γ * α / 40000 ∧ 2 * h < t - 2 * h ∧ h ≤ t - 2 * h - h / 2 ∧
      t ≤ min α (κ / 4) ∧ t ≤ 1 := by
  dsimp only
  have hh := hs.2.2.2.1
  have hM := (div_le_iff₀ hγ).mp hs.2.2.2.2.2.1
  have hnext := (hs.2.2.2.2.2.2 (i + 1) (Nat.succ_le_of_lt hi)).1
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have ht : r - 2 * (i : ℝ) * h ≤ r := by nlinarith only [hi0, hh]
  simp only [Nat.cast_add, Nat.cast_one] at hnext
  refine ⟨by linarith only [hM], by nlinarith only [hnext], by nlinarith only [hnext, hh],
    ht.trans hs.2.1.le, ht.trans (by linarith only [hs.2.2.1])⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
