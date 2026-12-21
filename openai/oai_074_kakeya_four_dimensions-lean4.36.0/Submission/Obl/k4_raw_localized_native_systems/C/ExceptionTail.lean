import Submission.Obl.k4_raw_localized_native_systems.C.AngularCharge

namespace Submission.Obl.k4_raw_localized_native_systems.C

open Filter

noncomputable section

/-- The common extraction error, using the original three density tails and
the full original short-list angular charge. -/
def extractionError (N κ cA cL c0 S u τ : ℝ) : ℝ :=
  N ^ (-cA) + N ^ (-cL) + N ^ (-c0) +
    N ^ (-S * u + 2 * τ) * ((9 * ⌈κ⌉₊ : ℕ) : ℝ)

theorem eventually_extraction_error {N κ : ℕ → ℝ}
    (hN : ∀ n, 1 ≤ N n) (hNt : Tendsto N atTop atTop) (hκ : ∀ n, 1 ≤ κ n)
    (hsub : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, κ n ≤ N n ^ e)
    {cA cL c0 S u τ : ℝ} (hcA : 0 < cA) (hcL : 0 < cL) (hc0 : 0 < c0)
    (hSu : 0 < S * u) (hτ : τ ≤ S * u / 16) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      extractionError (N n) (κ n) cA cL c0 S u τ ≤ N n ^ (-c) := by
  let b := min cA (min cL c0)
  let c := min (b / 2) (S * u / 8)
  have hb : 0 < b := lt_min hcA (lt_min hcL hc0)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcb : c ≤ b / 2 := min_le_left _ _
  have hcSu : c ≤ S * u / 8 := min_le_right _ _
  have hfirst := k4_profile_density_bounds.eventually_const_mul_rpow_lt hNt
    (show -b < -c by linarith only [hcb, hb]) 6
  have hsecond := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hκ hsub 1
    (show -S * u + 2 * τ < -c by linarith only [hτ, hcSu, hSu])
    (by norm_num : (0 : ℝ) ≤ 36)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hfirst, hsecond] with n hn₁ hn₂
  have hN0 : 0 < N n := lt_of_lt_of_le zero_lt_one (hN n)
  have hbase : N n ^ (-cA) + N n ^ (-cL) + N n ^ (-c0) ≤ 3 * N n ^ (-b) := by
    have hA := Real.rpow_le_rpow_of_exponent_le (hN n)
      (neg_le_neg (show b ≤ cA from min_le_left _ _))
    have hL := Real.rpow_le_rpow_of_exponent_le (hN n)
      (neg_le_neg (show b ≤ cL from (min_le_right _ _).trans (min_le_left _ _)))
    have h0 := Real.rpow_le_rpow_of_exponent_le (hN n)
      (neg_le_neg (show b ≤ c0 from (min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hA, hL, h0]
  have hang : N n ^ (-S * u + 2 * τ) * ((9 * ⌈κ n⌉₊ : ℕ) : ℝ) ≤
      18 * κ n * N n ^ (-S * u + 2 * τ) := by
    have hh := ceil_slack_le_two (hκ n)
    have hp := Real.rpow_nonneg hN0.le (-S * u + 2 * τ)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hh hp]
  dsimp only [extractionError]
  simp only [pow_one] at hn₂
  linarith only [hbase, hang, hn₁.le, hn₂.le]

end
end Submission.Obl.k4_raw_localized_native_systems.C
