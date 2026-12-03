import Submission.Obl.br3_ren_wang.BallDyadicPencilCost
import Submission.Obl.br3_ren_wang.BallUnequalCostStability

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

/-- The finite pencil-excess strategy tolerates the additive counting
errors of original point and pencil profiles and simultaneous angular
rounding. Its constants and its finite slope family precede both
profiles, their shortened horizon and every selected cut. -/
theorem uniform_ball_gain_of_approximate_pencil_excess {s d γ θ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hγ : 0 < γ) (hθ : 0 < θ)
    (hsd : s ≤ d) (hds : d + s ≤ 2) :
    let δ₀ := min (γ / 2) ((1 - s) / 2)
    ∃ (M : ℕ) (e η : ℝ), 0 < M ∧ 0 < e ∧ 0 < η ∧
      ∀ (L : ℝ) (h g : ℝ → ℝ), 0 < L → L ≤ 1 →
      g 0 = 0 → ContinuousOn g (Set.Icc (0 : ℝ) L) →
      (∀ t ∈ Set.Icc (0 : ℝ) L, s * t - η ≤ g t) →
      (∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L,
        u ≤ v → g v - g u ≤ v - u + η) →
      s * L + θ ≤ g L → h 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, d * t - η ≤ h t) →
      h (1 - L) - d * (1 - L) ≤ e →
      ∃ (j : ℕ) (c : ℝ), 1 ≤ j ∧ j ≤ M ∧ 0 ≤ c ∧ c < L ∧
        θ / (2 * M) ≤ L - c ∧
        (∀ t ∈ Set.Icc (0 : ℝ) c, s * t - η ≤ g t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (L - c),
          (s + δ₀ / (2 : ℝ) ^ j) * t ≤ g (c + t) - g c) ∧
        ∀ lO lC lF oP oQ u v p q r z : ℝ,
          |(s / 2 - γ) - lO| ≤ η → |(s / 2 - γ) - lC| ≤ η →
          |((s + δ₀ / (2 : ℝ) ^ j) / 2 - γ) - lF| ≤ η →
          0 ≤ oP → oP ≤ oQ → oQ ≤ 1 - L →
          0 ≤ u → u ≤ v → v ≤ L - c →
          u ≤ p → p ≤ q → q ≤ u + c →
          v ≤ r → r ≤ z → z ≤ v + c →
          (d + s) / 2 - γ + e ≤
            ballUnequalCost h lO lC lF (1 - L) c oP oQ u v p q r z := by
  dsimp only
  let δ₀ := min (γ / 2) ((1 - s) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM, hmesh⟩ := exists_dyadic_pencil_depth (show 0 < θ / 2 by positivity)
  let eB := δ₀ * θ / (8 * M)
  let e := eB / 2
  let η := min (eB / 16) (δ₀ * θ / 8)
  have heB : 0 < eB := by dsimp only [eB]; positivity
  have hgainEq : (δ₀ * θ / (2 * M)) / 4 = eB := by dsimp only [eB]; ring
  have he : 0 < e := by dsimp only [e]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηe : η ≤ eB / 16 := min_le_left _ _
  have hηθ : η ≤ δ₀ * θ / 8 := min_le_right _ _
  have hmesh' : δ₀ / (2 : ℝ) ^ M + η ≤ δ₀ * θ / 2 := by
    have hh := mul_le_mul_of_nonneg_left hmesh hδ₀.le
    have hh' : δ₀ / (2 : ℝ) ^ M ≤ δ₀ * θ / 4 := by
      convert hh using 1 <;> ring
    nlinarith only [hh', hηθ, mul_pos hδ₀ hθ]
  refine ⟨M, e, η, hM, he, hη, ?_⟩
  intro L h g hL hL1 hgzero hgcont hgbase hginc hgexcess hhzero hhbase hpoint
  obtain ⟨j, c, hj, hjM, hc, hcL, hlen, htail, hbudget⟩ :=
    Submission.Obl.br3_ren_wang.DyadicPencilBoost.exists_dyadic_boosted_tail_of_errors
      hs hs1 hγ hL hL1 hθ hM hη.le hmesh' hgzero hgcont hgbase hginc hgexcess
  change s * L + δ₀ * θ / (2 * M) ≤
    s * c + (s + δ₀ / (2 : ℝ) ^ j) * (L - c) at hbudget
  let f := fun t : ℝ => max (h t) (d * t)
  have hfzero : f 0 = 0 := by simp only [f, hhzero, mul_zero, max_self]
  have hfbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ f t := fun _ _ => le_max_right _ _
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - h t| ≤ η := by
    intro t ht
    have hh := hhbase t ht
    have hnonneg : 0 ≤ f t - h t := sub_nonneg.mpr (le_max_left _ _)
    rw [abs_of_nonneg hnonneg]
    dsimp only [f]
    exact (sub_le_iff_le_add).mpr (max_le (by linarith only [hη]) (by linarith only [hh]))
  have hfpoint : f (1 - L) - d * (1 - L) ≤ (δ₀ * θ / (2 * M)) / 4 := by
    have hfe : f (1 - L) ≤ d * (1 - L) + e := by
      dsimp only [f]
      exact max_le (by linarith only [hpoint]) (by linarith only [he])
    change f (1 - L) ≤ d * (1 - L) + eB / 2 at hfe
    rw [hgainEq]
    linarith only [hfe, heB]
  refine ⟨j, c, hj, hjM, hc, hcL, hlen,
    fun t ht => hgbase t ⟨ht.1, ht.2.trans hcL.le⟩, htail, ?_⟩
  intro lO lC lF oP oQ u v p q r z hlO hlC hlF hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hβ : s + δ₀ / (2 : ℝ) ^ j ≤ s + γ := by
    have hh : δ₀ / (2 : ℝ) ^ j ≤ δ₀ :=
      div_le_self hδ₀.le (one_le_pow₀ (by norm_num))
    have hh₀ : δ₀ ≤ γ / 2 := min_le_left _ _
    linarith only [hh, hh₀, hγ]
  have hbudget' : s * (1 - (1 - L)) + δ₀ * θ / (2 * M) ≤
      s * c + (s + δ₀ / (2 : ℝ) ^ j) * (1 - (1 - L) - c) := by
    convert hbudget using 1 <;> ring
  have hcost := ballUnequalCost_gap_of_angular_bonus hγ hsd hds hβ
    (sub_nonneg.mpr hL1) hc (by linarith only [hcL])
    hoP hoPQ hoQ hu huv (show v ≤ 1 - (1 - L) - c by linarith only [hv])
    hup hpq hq hvr hrz hz hfzero hfbase hbudget' hfpoint
  rw [hgainEq] at hcost
  have hperturb := ballUnequalCost_close hclose hη.le hlO hlC hlF
    (show 1 - L ∈ Set.Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr hL1, by linarith only [hL]⟩)
    hoP hoPQ hoQ hu huv (show v ≤ 1 - (1 - L) - c by linarith only [hv])
    hup hpq hq hvr hrz hz
  have hh := (abs_le.mp hperturb).2
  change ballUnequalCost f (s / 2 - γ) (s / 2 - γ)
      ((s + δ₀ / (2 : ℝ) ^ j) / 2 - γ) (1 - L) c oP oQ u v p q r z -
    ballUnequalCost h lO lC lF (1 - L) c oP oQ u v p q r z ≤ 4 * η + η at hh
  change (d + s) / 2 - γ + eB / 2 ≤ _
  linarith only [hcost, hh, hηe, heB]

end Submission.Obl.br3_ren_wang.ProfileFunctional
