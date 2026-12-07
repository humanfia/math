import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing

open Filter

/-- Both original reference families have a common polynomial budget, with
the endpoint loss and comparison-width loss accounted for explicitly. -/
theorem matching_reference_polynomial {N K a ζ d : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (ha : 0 < a) (hζ : 0 ≤ ζ) (hd : d ≤ 1) :
    4320 * K * (2 * K + 2) * ((N ^ (2 * ζ) * a) / a) ^ d *
        (N ^ ζ * K + 4096 * K ^ 6) ≤
      70796160 * K ^ 8 * N ^ (3 * ζ) := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hKp : 0 ≤ K := zero_le_one.trans hK
  have hNz : 1 ≤ N ^ ζ := Real.one_le_rpow hN hζ
  have hKd : K ≤ K ^ 6 := by
    simpa using pow_le_pow_right₀ hK (show (1 : ℕ) ≤ 6 by norm_num)
  have houter : 4320 * K * (2 * K + 2) ≤ 17280 * K ^ 2 := by nlinarith
  have hinner : N ^ ζ * K + 4096 * K ^ 6 ≤ 4097 * N ^ ζ * K ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left hKd (Real.rpow_nonneg hNp.le ζ)
    have h2 := mul_le_mul_of_nonneg_right hNz (show 0 ≤ K ^ 6 by positivity)
    nlinarith
  have hexp : (N ^ (2 * ζ)) ^ d ≤ N ^ (2 * ζ) := by
    rw [← Real.rpow_mul hNp.le]
    exact Real.rpow_le_rpow_of_exponent_le hN
      (by nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * ζ by positivity)])
  rw [mul_div_cancel_right₀ _ ha.ne']
  calc
    _ ≤ (17280 * K ^ 2) * N ^ (2 * ζ) * (4097 * N ^ ζ * K ^ 6) := by
      exact mul_le_mul (mul_le_mul houter hexp (by positivity) (by positivity))
        hinner (by positivity) (by positivity)
    _ = _ := by
      rw [show N ^ (3 * ζ) = N ^ (2 * ζ) * N ^ ζ by
        rw [← Real.rpow_add hNp]; congr 1; ring]
      ring

theorem eventually_matching_reference_bound {N K : ℕ → ℝ} {ζ d : ℝ}
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hK : ∀ k, 1 ≤ K k)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    (hζ : 0 < ζ) (hd : d ≤ 1) :
    ∀ᶠ k in atTop, ∀ a : ℝ, 0 < a →
      4320 * K k * (2 * K k + 2) * ((N k ^ (2 * ζ) * a) / a) ^ d *
          (N k ^ ζ * K k + 4096 * K k ^ 6) ≤ N k ^ (5 * ζ) := by
  have hb := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hK hsub 8 (show 3 * ζ < 5 * ζ by linarith)
    (show (0 : ℝ) ≤ 70796160 by norm_num)
  filter_upwards [hb] with k hk
  intro a ha
  exact (matching_reference_polynomial (hN k) (hK k) ha hζ.le hd).trans hk.le

/-- The two binning errors in a genuine native entry cost at most one more
original fit error, uniformly over both matching depths. -/
theorem eventually_matching_native_fit {N K : ℕ → ℝ} {s₀ M : ℝ}
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hK : ∀ k, 1 ≤ K k)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    (hs₀ : 0 < s₀) (hM : 100 * s₀ < M) :
    ∀ᶠ k in atTop, ∀ s : ℝ, s ≤ 3 * s₀ / 2 →
      K k * N k ^ (-s) + 36 * K k ^ 4 * (N k ^ (-M) + N k ^ (-M)) ≤
        2 * K k * N k ^ (-s) := by
  have hb := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hK hsub 3 (show -M < -(3 * s₀ / 2) by linarith)
    (show (0 : ℝ) ≤ 72 by norm_num)
  filter_upwards [hb] with k hk
  intro s hs
  have hNp : 0 < N k := zero_lt_one.trans_le (hN k)
  have hKp : 0 ≤ K k := zero_le_one.trans (hK k)
  have hb' : 72 * K k ^ 3 * N k ^ (-M) ≤ N k ^ (-s) :=
    hk.le.trans (Real.rpow_le_rpow_of_exponent_le (hN k) (neg_le_neg hs))
  have hh := mul_le_mul_of_nonneg_left hb' hKp
  nlinarith

end Submission.Obl.k4_subcritical_endpoint_native_pairing
