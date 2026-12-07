import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Obl.br3_ren_wang.Supercritical

/-- A small fixed power change of law can be absorbed into any requested
ordinary-window rate error. Both the density power and cutoff precede
the grid and all later window choices. -/
theorem exists_window_density_budget {ξ ℓ ε : ℝ}
    (hξ : 0 < ξ) (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ χ D : ℝ, 0 < χ ∧ 0 < D ∧ ∀ ρ w r : ℝ,
      0 < ρ → ρ < D → ρ < 1 → 0 < w → w ≤ ρ ^ ℓ → r ≤ 2 →
      ρ ^ (-χ) * ρ ^ ξ < 1 ∧
        (r - ε) * Real.log (1 / w) - Real.log 2 ≤
          (1 - ρ ^ (-χ) * ρ ^ ξ) * max (r - ε / 4) 0 * Real.log (1 / w) -
            2 * Real.log (ρ ^ (-χ)) - Real.log 2 := by
  obtain ⟨D₁, hD₁, hsmall₁⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (half_pos hξ) (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨D₂, hD₂, hsmall₂⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (half_pos hξ) (show 0 < 8 / ε by positivity)
  let χ := min (ξ / 2) (ε * ℓ / 16)
  have hχ : 0 < χ := lt_min (by positivity) (by positivity)
  refine ⟨χ, min D₁ D₂, hχ, lt_min hD₁ hD₂, ?_⟩
  intro ρ w r hρ hρD hρ1 hw hwindow hr
  have hχξ : χ ≤ ξ / 2 := min_le_left _ _
  have hχε : χ ≤ ε * ℓ / 16 := min_le_right _ _
  have htail : ρ ^ (-χ) * ρ ^ ξ ≤ ρ ^ (ξ / 2) := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hχξ])
  have ht0 : 0 ≤ ρ ^ (-χ) * ρ ^ ξ := by positivity
  have ht1 : ρ ^ (-χ) * ρ ^ ξ ≤ 1 / 2 := by
    have hh := hsmall₁ ρ hρ (hρD.trans_le (min_le_left _ _))
    linarith only [htail, hh]
  have htε : ρ ^ (-χ) * ρ ^ ξ ≤ ε / 8 := by
    have hh := hsmall₂ ρ hρ (hρD.trans_le (min_le_right _ _))
    have hh' : 8 * ρ ^ (ξ / 2) ≤ ε := by
      have h := (mul_le_mul_of_nonneg_right hh hε.le)
      field_simp at h
      nlinarith only [h]
    linarith only [htail, hh']
  have hρlog : 0 ≤ Real.log (1 / ρ) :=
    Real.log_nonneg ((one_le_div hρ).mpr hρ1.le)
  have hw1 : w ≤ 1 := hwindow.trans (Real.rpow_le_one hρ.le hρ1.le hℓ.le)
  have hwlog : 0 ≤ Real.log (1 / w) := Real.log_nonneg ((one_le_div hw).mpr hw1)
  have hlong : ℓ * Real.log (1 / ρ) ≤ Real.log (1 / w) := by
    have hh := Real.log_le_log hw hwindow
    rw [Real.log_rpow hρ] at hh
    simp only [one_div, Real.log_inv]
    nlinarith only [hh]
  have hlogK : Real.log (ρ ^ (-χ)) = χ * Real.log (1 / ρ) := by
    rw [Real.log_rpow hρ]
    simp only [one_div, Real.log_inv]
    ring
  have hprice : 2 * Real.log (ρ ^ (-χ)) ≤ ε / 8 * Real.log (1 / w) := by
    rw [hlogK]
    have hh := mul_le_mul_of_nonneg_right hχε hρlog
    have hh' := mul_le_mul_of_nonneg_left hlong (by positivity : 0 ≤ ε / 8)
    nlinarith only [hh, hh']
  have hr0 : 0 ≤ max (r - ε / 4) 0 := le_max_right _ _
  have hr2 : max (r - ε / 4) 0 ≤ 2 := max_le (by linarith) (by norm_num)
  have hprod : (ρ ^ (-χ) * ρ ^ ξ) * max (r - ε / 4) 0 ≤ ε / 4 := by
    have hh := mul_le_mul htε hr2 hr0 (by positivity : 0 ≤ ε / 8)
    nlinarith only [hh]
  have hrate : r - ε / 2 ≤ (1 - ρ ^ (-χ) * ρ ^ ξ) * max (r - ε / 4) 0 := by
    nlinarith only [hprod, le_max_left (r - ε / 4) 0]
  have hh := mul_le_mul_of_nonneg_right hrate hwlog
  refine ⟨ht1.trans_lt (by norm_num), ?_⟩
  nlinarith only [hh, hprice, mul_nonneg hε.le hwlog]

end Submission.Obl.br3_ren_wang.Supercritical
