import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing

open Filter

/-- One fixed original mesh resolves both endpoint depths and every original
native time length there. The raw endpoint coefficient exponent is absent. -/
theorem eventually_matching_resolution {N K : ℕ → ℝ} {κ s₀ M ζ : ℝ}
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hK : ∀ k, 1 ≤ K k)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hs₀ : 0 < s₀) (hM : 100 * s₀ < M) (hζ : 0 < ζ) :
    ∀ᶠ k in atTop,
      12 * K k * N k ^ (-(3 * M / 4)) ≤ N k ^ (-(M / 2)) ∧
      ∀ s q : ℝ, s ≤ 3 * s₀ / 2 → N k ^ (-κ * s) ≤ K k * q →
        15360 * N k ^ ζ * N k ^ (-(M / 2)) ≤ (N k ^ (2 * ζ) * N k ^ (-s)) * q ∧
        15360 * N k ^ ζ * N k ^ (-(M / 2)) ≤
          (N k ^ (2 * ζ) * N k ^ (-s)) * N k ^ (-2 * κ * s) := by
  have hκs : κ * s₀ ≤ s₀ := by simpa using mul_le_mul_of_nonneg_right hκ1 hs₀.le
  have hMpos : 0 < M := by linarith
  have htimeGap : ζ - M / 2 < 2 * ζ - (1 + κ) * (3 * s₀ / 2) := by nlinarith
  have hspaceGap : ζ - M / 2 < 2 * ζ - (1 + 2 * κ) * (3 * s₀ / 2) := by nlinarith
  have ht := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hK hsub 1 htimeGap (show (0 : ℝ) ≤ 15360 by norm_num)
  have hs := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hK hsub 1 hspaceGap (show (0 : ℝ) ≤ 15360 by norm_num)
  have hm := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hK hsub 1 (show -(3 * M / 4) < -(M / 2) by linarith)
    (show (0 : ℝ) ≤ 12 by norm_num)
  filter_upwards [ht, hs, hm] with k htime hspace hmesh
  have hNp : 0 < N k := zero_lt_one.trans_le (hN k)
  have hKp : 0 < K k := zero_lt_one.trans_le (hK k)
  refine ⟨by simpa only [pow_one] using hmesh.le, ?_⟩
  intro s q hss hq
  have hdelta : 0 ≤ N k ^ (2 * ζ) * N k ^ (-s) := by positivity
  have hpowtime : N k ^ (2 * ζ - (1 + κ) * (3 * s₀ / 2)) ≤
      N k ^ (2 * ζ - (1 + κ) * s) :=
    Real.rpow_le_rpow_of_exponent_le (hN k)
      (by nlinarith [mul_le_mul_of_nonneg_left hss (show 0 ≤ 1 + κ by linarith)])
  have hpowspace : N k ^ (2 * ζ - (1 + 2 * κ) * (3 * s₀ / 2)) ≤
      N k ^ (2 * ζ - (1 + 2 * κ) * s) :=
    Real.rpow_le_rpow_of_exponent_le (hN k)
      (by nlinarith [mul_le_mul_of_nonneg_left hss (show 0 ≤ 1 + 2 * κ by linarith)])
  constructor
  · apply (mul_le_mul_iff_right₀ hKp).mp
    calc
      K k * (15360 * N k ^ ζ * N k ^ (-(M / 2))) =
          15360 * K k * N k ^ (ζ - M / 2) := by
        rw [Real.rpow_sub hNp]
        rw [Real.rpow_neg hNp.le]
        ring
      _ ≤ N k ^ (2 * ζ - (1 + κ) * (3 * s₀ / 2)) := by simpa only [pow_one] using htime.le
      _ ≤ N k ^ (2 * ζ - (1 + κ) * s) := hpowtime
      _ = (N k ^ (2 * ζ) * N k ^ (-s)) * N k ^ (-κ * s) := by
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
        congr 1
        ring
      _ ≤ (N k ^ (2 * ζ) * N k ^ (-s)) * (K k * q) :=
        mul_le_mul_of_nonneg_left hq hdelta
      _ = K k * ((N k ^ (2 * ζ) * N k ^ (-s)) * q) := by ring
  · calc
      15360 * N k ^ ζ * N k ^ (-(M / 2)) = 15360 * N k ^ (ζ - M / 2) := by
        rw [Real.rpow_sub hNp, Real.rpow_neg hNp.le]
        ring
      _ ≤ 15360 * K k * N k ^ (ζ - M / 2) := by
        have hh := mul_le_mul_of_nonneg_right (hK k) (Real.rpow_nonneg hNp.le (ζ - M / 2))
        nlinarith
      _ ≤ N k ^ (2 * ζ - (1 + 2 * κ) * (3 * s₀ / 2)) := by simpa only [pow_one] using hspace.le
      _ ≤ N k ^ (2 * ζ - (1 + 2 * κ) * s) := hpowspace
      _ = (N k ^ (2 * ζ) * N k ^ (-s)) * N k ^ (-2 * κ * s) := by
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
        congr 1
        ring

end Submission.Obl.k4_subcritical_endpoint_native_pairing
