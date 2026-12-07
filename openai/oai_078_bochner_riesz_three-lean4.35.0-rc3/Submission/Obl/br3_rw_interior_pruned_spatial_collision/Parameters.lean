import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Interfaces

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open Submission.Lib.BR3TwoSided (Rate FixedGain)

/-- All three strict interior margins permit a positive angular increment,
as small as a separately prescribed positive number. -/
theorem exists_interior_increment {κ s d ζ : ℝ} (hκ : 0 < κ) (hsκ : κ ≤ s)
    (hs : s < 1 - κ) (hd : s + κ < d) (hds : d < 2 - s) (hζ : 0 < ζ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < ζ ∧ κ ≤ s + σ ∧ s + σ < 1 - κ ∧
      s + σ + κ < d ∧ d < 2 - (s + σ) ∧ 0 < s + σ ∧ s + σ < 1 := by
  let a := min ζ (min (1 - κ - s) (min (d - s - κ) (2 - s - d)))
  have ha : 0 < a := lt_min hζ (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have haζ : a ≤ ζ := min_le_left _ _
  have has : a ≤ 1 - κ - s := (min_le_right _ _).trans (min_le_left _ _)
  have had : a ≤ d - s - κ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hads : a ≤ 2 - s - d :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨a / 2, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

theorem WindowRate.shift_s {κ γ s d ζ : ℝ} (hR : WindowRate κ γ)
    (hκ : 0 < κ) (hsκ : κ ≤ s) (hs : s < 1 - κ)
    (hd : s + κ < d) (hds : d < 2 - s) (hζ : 0 < ζ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < ζ ∧ 0 < s + σ ∧ s + σ < 1 ∧
      Rate (s + σ) d (((d + s) / 2 - γ) + σ / 2) := by
  obtain ⟨σ, hσ, hσζ, hsκ', hs', hd', hds', hs0, hs1⟩ :=
    exists_interior_increment hκ hsκ hs hd hds hζ
  refine ⟨σ, hσ, hσζ, hs0, hs1, ?_⟩
  convert hR (s + σ) d hsκ' hs'.le hd'.le hds'.le using 1 <;> ring

/-- Failure of a fixed gain forces the target above every available strict rate. -/
theorem rate_exponent_le_of_no_gain {s d t b : ℝ} (hR : Rate s d b)
    (hG : ¬ FixedGain s d t) : b ≤ t := by
  by_contra hn
  exact hG (hR.fixedGain (lt_of_not_ge hn))

theorem EpsilonFamily.margin_of_no_gain {κ s d t : ℝ} (hE : EpsilonFamily)
    (hκ : 0 < κ) (hsκ : κ ≤ s) (hs : s ≤ 1 - κ)
    (hd : s + κ ≤ d) (hds : d ≤ 2 - s) (hG : ¬ FixedGain s d t) :
    ∃ ε : ℝ, 0 < ε ∧ s + ε ≤ t := by
  obtain ⟨ε, hε, hR⟩ := hE κ hκ
  exact ⟨ε, hε, rate_exponent_le_of_no_gain (hR s d hsκ hs hd hds) hG⟩

/-- Rate tolerances are fixed before the original source errors and cap. -/
theorem exists_pruning_exponents {eCap eNear η ηR : ℝ}
    (heCap : 0 < eCap) (heNear : 0 < eNear) (hη : 0 < η) (hηR : 0 < ηR) :
    ∃ u v ε : ℝ, 0 < u ∧ 0 < v ∧ 0 < ε ∧
      ε ≤ 1 / 2 ∧ eNear / 4 + 2 * ε ≤ eNear ∧ 4 * ε ≤ η ∧
      0 < u - 3 * v ∧ 2 * ε + 4 * u + 2 * v < ηR / 2 ∧
      0 < eCap - u - ε - 2 * v - eCap / 8 := by
  let u := min (eCap / 64) (ηR / 64)
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hue : u ≤ eCap / 64 := min_le_left _ _
  have huη : u ≤ ηR / 64 := min_le_right _ _
  let v := u / 16
  let ε := min (1 / 4) (min (η / 8) (min (eNear / 16) (u / 16)))
  have hε : 0 < ε := lt_min (by norm_num)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hεη : ε ≤ η / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεe : ε ≤ eNear / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεu : ε ≤ u / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨u, v, ε, hu, by dsimp [v]; positivity, hε,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩ <;> dsimp [v] <;> linarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
