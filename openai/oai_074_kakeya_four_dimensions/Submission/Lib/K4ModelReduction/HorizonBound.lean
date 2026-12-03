import Mathlib

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-!
The scalar comparison at the end of the supplied paper's Theorem 2.17.
The geometric work supplies a lower chart floor and an upper slope-volume
bound. Cancelling the thickness and Jacobian then forces short time blocks.
-/

namespace Submission.Lib.K4ModelReduction

open Filter

/-- The chart's thickness and physical Jacobian cancel from the comparison
of its original-prior floor with the eligible-slope volume bound. -/
theorem chart_floor_cancellation {m a J q K M : ℝ}
    (ha : 0 < a) (hJ : 0 < J) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hfloor : m * a * J ≤ K * M)
    (hvolume : M * q ^ 3 ≤ K * a * J) :
    m * q ^ 3 ≤ K ^ 2 := by
  apply le_of_mul_le_mul_right (a := a * J) _ (mul_pos ha hJ)
  calc
    (m * q ^ 3) * (a * J) = (m * a * J) * q ^ 3 := by ring
    _ ≤ (K * M) * q ^ 3 := mul_le_mul_of_nonneg_right hfloor (pow_nonneg hq _)
    _ = K * (M * q ^ 3) := by ring
    _ ≤ K * (K * a * J) := mul_le_mul_of_nonneg_left hvolume hK
    _ = K ^ 2 * (a * J) := by ring

/-- Fixed-tolerance form of the positive-horizon estimate. A density gain
`N^g` cannot fit on a time block longer than `N^(-h)` with only `N^ε` loss,
unless `g ≤ 3h + ε`. -/
theorem time_exponent_bound {N g h ε K q : ℝ}
    (hN : 1 < N) (hK : K ≤ N ^ ε)
    (hq : N ^ (-h) ≤ q) (hfit : N ^ g * q ^ 3 ≤ K) :
    g ≤ 3 * h + ε := by
  have hNpos : 0 < N := zero_lt_one.trans hN
  have hpow : N ^ (g - 3 * h) ≤ N ^ ε := by
    calc
      N ^ (g - 3 * h) = N ^ g * (N ^ (-h)) ^ 3 := by
        rw [← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos]
        congr 1
        ring
      _ ≤ N ^ g * q ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hNpos.le _)
        exact pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hq _
      _ ≤ K := hfit
      _ ≤ N ^ ε := hK
  have hh := (Real.rpow_le_rpow_left_iff hN).1 hpow
  linarith

/-- The fixed-tolerance estimate passes to any resolution sequence and
subpower loss. This quantification also applies to every subsequence and
every retained chart system. -/
theorem asymptotic_time_exponent_bound
    (N K q : ℕ → ℝ) (g h : ℝ)
    (hN : Tendsto N atTop atTop)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, K n ≤ N n ^ ε)
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, N n ^ (-(h + ε)) ≤ q n)
    (hfit : ∀ᶠ n in atTop, N n ^ g * q n ^ 3 ≤ K n) :
    g / 3 ≤ h := by
  by_contra hn
  have hgap : 0 < g - 3 * h := by linarith [lt_of_not_ge hn]
  let ε : ℝ := (g - 3 * h) / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨n, hNn, hKn, hqn, hfitn⟩ :=
    ((hN.eventually (eventually_gt_atTop 1)).and
      ((hK ε hε).and ((hq ε hε).and hfit))).exists
  have hh := time_exponent_bound hNn hKn hqn hfitn
  dsimp [ε] at hh
  linarith

end Submission.Lib.K4ModelReduction
