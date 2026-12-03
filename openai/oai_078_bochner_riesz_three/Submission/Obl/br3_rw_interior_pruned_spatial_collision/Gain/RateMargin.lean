import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Predicates
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/RateMargin.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

/-- A strict rate margin gives the stronger fixed-gain formulation, including
its unit leading constant, after shrinking the scale cutoff. -/
theorem IncidenceRate.fixedGain_of_lt {s d t u : ℝ}
    (hR : IncidenceRate s d u) (htu : t < u) : FixedGain s d t := by
  let e : ℝ := (u - t) / 4
  let τ : ℝ := (u - t) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hτ : 0 < τ := by dsimp [τ]; linarith
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := hR e he
  let D₀ : ℝ := c ^ τ⁻¹
  have hD₀ : 0 < D₀ := Real.rpow_pos_of_pos hc _
  refine ⟨e, η, min D D₀, he, hη, lt_min hD hD₀, ?_⟩
  intro ρ hρ hρD hρ1 P m T hC _ _
  have hcoef : ρ ^ τ ≤ c := by
    calc
      _ ≤ D₀ ^ τ := Real.rpow_le_rpow hρ.le (hρD.trans_le (min_le_right _ _)).le hτ.le
      _ = c := Real.rpow_inv_rpow hc.le hτ.ne'
  have hpower : ρ ^ (-(t + e)) = ρ ^ τ * ρ ^ (-u + e) := by
    rw [← Real.rpow_add hρ]
    congr 1
    dsimp [τ, e]
    ring
  calc
    _ = (ρ ^ τ * ρ ^ (-u + e)) * m := by rw [hpower]
    _ ≤ c * ρ ^ (-u + e) * m := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hρ.le _)) (Nat.cast_nonneg _)
    _ ≤ _ := hbound ρ hρ (hρD.trans_le (min_le_left _ _)) P m T hC

theorem no_fixedGain_rate_le {s d t u : ℝ} (hG : ¬ FixedGain s d t)
    (hR : IncidenceRate s d u) : u ≤ t := by
  by_contra h
  exact hG (hR.fixedGain_of_lt (lt_of_not_ge h))

/-- Saturation must lie above the epsilon gain supplied at its original pair. -/
theorem epsilon_margin_of_no_fixedGain {κ γ s d : ℝ}
    (hE : EpsilonFamily) (hκ : 0 < κ)
    (hsκ : κ ≤ s) (hs : s ≤ 1 - κ) (hd : s + κ ≤ d) (hdtop : d ≤ 2 - s)
    (hG : ¬ FixedGain s d ((d + s) / 2 - γ)) :
    ∃ e : ℝ, 0 < e ∧ e ≤ (d - s) / 2 - γ := by
  obtain ⟨e, he, hR⟩ := hE κ hκ
  refine ⟨e, he, ?_⟩
  have h := no_fixedGain_rate_le hG (hR s d hsκ hs hd hdtop)
  linarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
