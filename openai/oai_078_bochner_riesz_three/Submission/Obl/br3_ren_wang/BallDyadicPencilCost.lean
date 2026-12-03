import Submission.Obl.br3_ren_wang.BallUnequalPencilCost
import Submission.Obl.br3_ren_wang.DyadicPencilBoost

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

theorem exists_dyadic_pencil_depth {θ : ℝ} (hθ : 0 < θ) :
    ∃ M : ℕ, 0 < M ∧ 1 / (2 : ℝ) ^ M ≤ θ / 2 := by
  have hlim : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev := hlim.eventually (gt_mem_nhds (show 0 < θ / 2 by positivity))
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n + 1, by omega, ?_⟩
  have hh := hn (n + 1) (by omega)
  simpa only [one_div_pow] using hh.le

/-- A fixed finite angular family detects any prescribed pencil excess
at any shortened clock. Its uniform gain pays a sufficiently small
reflected point excess, for arbitrary nonconcave point profiles. -/
theorem uniform_ball_gain_of_dyadic_pencil_excess {s d γ θ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hγ : 0 < γ) (hθ : 0 < θ)
    (hsd : s ≤ d) (hds : d + s ≤ 2) :
    let δ₀ := min (γ / 2) ((1 - s) / 2)
    ∃ (M : ℕ) (e : ℝ), 0 < M ∧ 0 < e ∧
      ∀ (L : ℝ) (h g : ℝ → ℝ), 0 < L → L ≤ 1 →
      g 0 = 0 → ContinuousOn g (Set.Icc (0 : ℝ) L) →
      (∀ t ∈ Set.Icc (0 : ℝ) L, s * t ≤ g t) →
      (∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L,
        u ≤ v → g v - g u ≤ v - u) →
      s * L + θ ≤ g L → h 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t) →
      h (1 - L) - d * (1 - L) ≤ e →
      ∃ (j : ℕ) (c : ℝ), 1 ≤ j ∧ j ≤ M ∧ 0 ≤ c ∧ c < L ∧
        θ / (2 * M) ≤ L - c ∧
        (∀ t ∈ Set.Icc (0 : ℝ) c, s * t ≤ g t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (L - c),
          (s + δ₀ / (2 : ℝ) ^ j) * t ≤ g (c + t) - g c) ∧
        ∀ oP oQ u v p q r z : ℝ,
          0 ≤ oP → oP ≤ oQ → oQ ≤ 1 - L →
          0 ≤ u → u ≤ v → v ≤ L - c →
          u ≤ p → p ≤ q → q ≤ u + c →
          v ≤ r → r ≤ z → z ≤ v + c →
          (d + s) / 2 - γ + e ≤
            ballUnequalCost h (s / 2 - γ) (s / 2 - γ)
              ((s + δ₀ / (2 : ℝ) ^ j) / 2 - γ)
              (1 - L) c oP oQ u v p q r z := by
  dsimp only
  let δ₀ := min (γ / 2) ((1 - s) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM, hmesh⟩ := exists_dyadic_pencil_depth hθ
  let e := δ₀ * θ / (8 * M)
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨M, e, hM, he, ?_⟩
  intro L h g hL hL1 hgzero hgcont hgbase hginc hgexcess hhzero hhbase hpoint
  obtain ⟨j, c, hj, hjM, hc, hcL, hlen, htail, hbudget⟩ :=
    Submission.Obl.br3_ren_wang.DyadicPencilBoost.exists_dyadic_boosted_tail
      hs hs1 hγ hL hL1 hθ hM hmesh hgzero hgcont hgbase hginc hgexcess
  change s * L + δ₀ * θ / (2 * M) ≤
    s * c + (s + δ₀ / (2 : ℝ) ^ j) * (L - c) at hbudget
  refine ⟨j, c, hj, hjM, hc, hcL, hlen,
    fun t ht => hgbase t ⟨ht.1, ht.2.trans hcL.le⟩, htail, ?_⟩
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hβ : s + δ₀ / (2 : ℝ) ^ j ≤ s + γ := by
    have hh : δ₀ / (2 : ℝ) ^ j ≤ δ₀ :=
      div_le_self hδ₀.le (one_le_pow₀ (by norm_num))
    have hh₀ : δ₀ ≤ γ / 2 := min_le_left _ _
    linarith only [hh, hh₀, hγ]
  have hpoint' : h (1 - L) - d * (1 - L) ≤ (δ₀ * θ / (2 * M)) / 4 := by
    convert hpoint using 1 <;> dsimp only [e] <;> ring
  have hbudget' : s * (1 - (1 - L)) + δ₀ * θ / (2 * M) ≤
      s * c + (s + δ₀ / (2 : ℝ) ^ j) * (1 - (1 - L) - c) := by
    convert hbudget using 1 <;> ring
  have hh := ballUnequalCost_gap_of_angular_bonus hγ hsd hds hβ
    (sub_nonneg.mpr hL1) hc (by linarith only [hcL])
    hoP hoPQ hoQ hu huv (show v ≤ 1 - (1 - L) - c by linarith only [hv])
    hup hpq hq hvr hrz hz hhzero hhbase hbudget' hpoint'
  convert hh using 1 <;> dsimp only [e] <;> ring

end Submission.Obl.br3_ren_wang.ProfileFunctional
