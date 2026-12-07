import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ScalarRateComparison

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

/-- A Myers oscillation estimate together with Type-I scale bounds has a positive power rate. -/
theorem scaled_oscillation_bound {r k C B q d : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : (k / r) * |d| ^ 2 ≤ C * (B / r) ^ q) :
    |r * d| ≤ Real.sqrt (C * B ^ q / k) * r ^ ((3 - q) / 2) := by
  have hconst : 0 ≤ C * B ^ q / k := by positivity
  have hpow : r ^ q ≠ 0 := (Real.rpow_pos_of_pos hr q).ne'
  have hsq : |r * d| ^ 2 ≤ (C * B ^ q / k) * r ^ (3 - q) := by
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ r ^ (3 : ℕ) / k by positivity)
    have hl : (k / r) * |d| ^ 2 * (r ^ (3 : ℕ) / k) = |r * d| ^ 2 := by
      rw [abs_mul, abs_of_pos hr]
      field_simp
      <;> ring
    have hu : C * (B / r) ^ q * (r ^ (3 : ℕ) / k) =
        (C * B ^ q / k) * r ^ (3 - q) := by
      rw [Real.div_rpow hB hr.le, Real.rpow_sub hr]
      norm_num
      ring
    rwa [hl, hu] at hm
  have heq : (Real.sqrt (C * B ^ q / k) * r ^ ((3 - q) / 2)) ^ 2 =
      (C * B ^ q / k) * r ^ (3 - q) := by
    rw [mul_pow, Real.sq_sqrt hconst, ← Real.rpow_mul_natCast hr.le]
    congr 2
    norm_num
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [heq])

/-- A scaled oscillation bound becomes a multiplicative spatial comparison. -/
theorem ratio_of_scaled_oscillation {r A D v x y : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hlo : A ≤ r * y) (h : |r * (x - y)| ≤ D * v) :
    x ≤ (1 + (D / A) * v) * y := by
  have hu := (abs_le.mp h).2
  have hm := mul_le_mul_of_nonneg_left hlo (show 0 ≤ D / A * v by positivity)
  have heq : D / A * v * A = D * v := by field_simp
  rw [heq] at hm
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith only [hu, hm]

/-- The subquadratic reaction error is a positive power of the time to extinction. -/
theorem subquadratic_reaction_rate {r A S C p : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hS : 0 < S) (hC : 0 ≤ C)
    (hp : p ≤ 2) (hlow : A ≤ r * S) :
    C * S ^ p / S ^ (2 : ℕ) ≤ (C * A ^ (p - 2)) * r ^ (2 - p) := by
  have hlo : A / r ≤ S := (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hlow)
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hA hr) hlo (sub_nonpos.mpr hp)
  have heq : (A / r) ^ (p - 2) = A ^ (p - 2) * r ^ (2 - p) := by
    rw [Real.div_rpow hA.le hr.le, show 2 - p = -(p - 2) by ring,
      Real.rpow_neg hr.le, div_eq_mul_inv]
  have hs : S ^ (p - 2) = S ^ p / S ^ (2 : ℕ) := by
    rw [Real.rpow_sub hS, Real.rpow_two]
  rw [heq, hs] at hpow
  have hm := mul_le_mul_of_nonneg_left hpow hC
  simpa only [mul_div_assoc, mul_assoc] using hm

/-- A pointwise sublinear sectional error has a power rate under the upper Type-I bound. -/
theorem sublinear_sectional_rate {r B S ε p : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hp : 0 ≤ p) (hupper : r * S ≤ B) :
    r * (ε * S ^ p) ≤ (ε * B ^ p) * r ^ (1 - p) := by
  have hup : S ≤ B / r := (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hupper)
  have hpow := Real.rpow_le_rpow hS hup hp
  have hm := mul_le_mul_of_nonneg_left hpow (mul_nonneg hr.le hε)
  have heq : (r * ε) * (B / r) ^ p = (ε * B ^ p) * r ^ (1 - p) := by
    rw [Real.div_rpow hB hr.le, Real.rpow_sub hr, Real.rpow_one]
    ring
  simpa only [heq, mul_assoc] using hm

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
