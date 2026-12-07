import Mathlib

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

/-- The logarithmic repetition count makes even m² address guesses negligible. -/
theorem repetition_bound (t : ℕ) :
    ((4 ^ t : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ (40 * (t + 1)) ≤ 1 := by
  have hb0 : (0 : ℝ) ≤ (2 / 3) ^ 40 := by positivity
  have hb1 : (2 / 3 : ℝ) ^ 40 ≤ 1 := by norm_num
  have hc : 16 * (2 / 3 : ℝ) ^ 40 ≤ 1 := by norm_num
  have he : ((4 ^ t : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ (40 * (t + 1)) =
      (16 * (2 / 3 : ℝ) ^ 40) ^ t * (2 / 3 : ℝ) ^ 40 := by
    push_cast
    rw [Nat.mul_add, pow_add, pow_mul, mul_pow]
    rw [← pow_mul (4 : ℝ) t 2, Nat.mul_comm t 2, pow_mul]
    norm_num
    ring
  rw [he]
  exact mul_le_one₀ (pow_le_one₀ (by positivity) hc) hb0 hb1

/-- Uniform numerical estimate used in the final coupling contradiction. -/
theorem distinguishing_bound (t L : ℕ) (hL : 1 ≤ L) (hLm : L ≤ 4 ^ t) :
    let G := (4 ^ t) * L / 100
    2 * (G : ℝ) / (((4 ^ t : ℕ) : ℝ) ^ 2) +
      (G : ℝ) / (((4 ^ t : ℕ) : ℝ) * L) +
      (G : ℝ) * (2 / 3 : ℝ) ^ (40 * (t + 1)) < 1 / 3 := by
  dsimp only
  let m : ℝ := (4 ^ t : ℕ)
  let G : ℝ := ((4 ^ t) * L / 100 : ℕ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hle : (L : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast hLm
  have hg : G ≤ m * L / 100 := by
    have h := Nat.div_mul_le_self ((4 ^ t) * L) 100
    have h' : G * 100 ≤ m * L := by
      dsimp [G, m]
      exact_mod_cast h
    linarith
  have hg' : G ≤ m ^ 2 / 100 := by
    calc
      G ≤ m * L / 100 := hg
      _ ≤ m * m / 100 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hm.le) (by norm_num)
      _ = m ^ 2 / 100 := by ring
  have h1 : 2 * G / m ^ 2 ≤ 2 / 100 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
    nlinarith
  have h2 : G / (m * L) ≤ 1 / 100 := by
    apply (div_le_iff₀ (mul_pos hm hl)).mpr
    linarith
  have h3 : G * (2 / 3 : ℝ) ^ (40 * (t + 1)) ≤ 1 / 100 := by
    have hb : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (40 * (t + 1)) := by positivity
    have hrep := repetition_bound t
    change m ^ 2 * (2 / 3 : ℝ) ^ (40 * (t + 1)) ≤ 1 at hrep
    have hmul := mul_le_mul_of_nonneg_right hg' hb
    nlinarith
  change 2 * G / m ^ 2 + G / (m * L) + G * (2 / 3 : ℝ) ^ (40 * (t + 1)) < 1 / 3
  linarith

end Submission.Obl.Quartic__randomized_totalization
