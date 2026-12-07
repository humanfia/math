import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RationalRayDisks
import Submission.Obl.attachment_periodic_access_height.BottcherQuantitative

/-! Rational approximations to the ten unit-circle directions. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma norm_exp_imag_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have he : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * (x - y)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs, Complex.ofReal_sub] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

lemma norm_pow_sub_pow_le_two {z w : ℂ} (hz : ‖z‖ ≤ 2) (hw : ‖w‖ ≤ 2) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ n * (2 : ℝ) ^ n * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : z ^ (n + 1) - w ^ (n + 1) =
        z ^ n * (z - w) + (z ^ n - w ^ n) * w := by ring
    rw [he]
    calc
      _ ≤ ‖z ^ n * (z - w)‖ + ‖(z ^ n - w ^ n) * w‖ := norm_add_le _ _
      _ ≤ 2 ^ n * ‖z - w‖ + (n * 2 ^ n * ‖z - w‖) * 2 := by
        simp only [norm_mul, norm_pow]
        gcongr
      _ ≤ (n + 1 : ℕ) * (2 : ℝ) ^ (n + 1) * ‖z - w‖ := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n) (norm_nonneg (z - w))]

noncomputable def angleTaylor (k : ℝ) : ℂ :=
  (∑ m ∈ Finset.range 10,
    (Complex.I * ((3141592 / 1000000 : ℝ) * k / 4092 : ℝ)) ^ m / (m.factorial : ℂ)) ^ 8

set_option maxHeartbeats 2000000 in
theorem angleTaylor_error {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1023) :
    ‖rpt 0 (k / 1023) - angleTaylor k‖ ≤ 3 / 4000 := by
  let t : ℝ := (3141592 / 1000000 : ℝ) * k / 4092
  let x : ℂ := Complex.I * t
  let T : ℂ := ∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℂ)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hx : ‖x‖ ≤ 1 := by
    dsimp [x]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ht1
  have hT : ‖Complex.exp x - T‖ ≤ 1 / 3000000 := by
    have h := Complex.exp_bound hx (n := 10) (by norm_num)
    have hpow : ‖x‖ ^ 10 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    norm_num [Nat.factorial] at h
    dsimp [T]
    nlinarith only [h, hpow]
  have hE : ‖Complex.exp x‖ = 1 := by
    dsimp [x]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hTnorm : ‖T‖ ≤ 2 := by
    have := norm_le_norm_sub_add T (Complex.exp x)
    rw [norm_sub_rev T, hE] at this
    linarith
  have hpow := norm_pow_sub_pow_le_two (z := Complex.exp x) (w := T) (by rw [hE]; norm_num) hTnorm 8
  have hphase : |2 * Real.pi * k / 1023 - 8 * t| ≤ 1 / 500000 := by
    rw [abs_le]
    dsimp [t]
    have hpi0 := Real.pi_gt_d6.le
    have hpi1 := Real.pi_lt_d6.le
    have hlow := mul_nonneg (sub_nonneg.mpr hpi0) hk0
    have hhigh := mul_nonneg (sub_nonneg.mpr hpi1) hk0
    constructor <;> nlinarith only [hlow, hhigh, hk1]
  have heq : (Complex.exp x) ^ 8 = Complex.exp (Complex.I * (8 * t : ℝ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [x]
    push_cast
    ring
  have hrpt : rpt 0 (k / 1023) = Complex.exp (Complex.I * (2 * Real.pi * k / 1023 : ℝ)) := by
    unfold rpt
    congr 1
    push_cast
    ring
  rw [hrpt]
  change ‖Complex.exp (Complex.I * (2 * Real.pi * k / 1023 : ℝ)) - T ^ 8‖ ≤ _
  have he := norm_exp_imag_sub_le (2 * Real.pi * k / 1023) (8 * t)
  rw [← heq] at he
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Complex.exp (Complex.I * (2 * Real.pi * k / 1023 : ℝ))) ((Complex.exp x) ^ 8) (T ^ 8)
  norm_num at hpow
  linarith only [htri, he, hphase, hpow, hT]

end Submission.Obl.attachment_periodic_access_height
