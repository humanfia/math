import Mathlib

open Set MeasureTheory Real
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

def unitDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

lemma unitDisk_isClosed : IsClosed unitDisk :=
  isClosed_le (by fun_prop) continuous_const

lemma unitDisk_isCompact : IsCompact unitDisk := by
  apply (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset unitDisk_isClosed
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Polar coordinates for all polynomial moments of the closed unit disk. -/
theorem integral_unitDisk_monomial (m n : ℕ) :
    (∫ p in unitDisk, p.1 ^ m * p.2 ^ n) =
      (1 / ((m : ℝ) + n + 2)) *
        ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ m * Real.sin θ ^ n := by
  rw [← integral_indicator unitDisk_isClosed.measurableSet,
    ← integral_comp_polarCoord_symm]
  have he : (∫ p in polarCoord.target,
      p.1 • unitDisk.indicator (fun p : ℝ × ℝ => p.1 ^ m * p.2 ^ n) (polarCoord.symm p)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ((Iic (1 : ℝ)).indicator (fun r => r ^ (m + n + 1)) p.1) *
          (Real.cos p.2 ^ m * Real.sin p.2 ^ n) := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    dsimp only
    have hr : 0 < p.1 := hp.1
    have hd : polarCoord.symm p ∈ unitDisk ↔ p.1 ≤ 1 := by
      change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 ≤ 1 ↔ p.1 ≤ 1
      have heq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq p.2]
      rw [heq]
      constructor <;> intro h <;> nlinarith
    by_cases hp1 : p.1 ≤ 1
    · rw [indicator_of_mem (hd.mpr hp1),
        indicator_of_mem (show p.1 ∈ Iic (1 : ℝ) from hp1)]
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_pow, pow_add, pow_one]
      ring
    · simp only [indicator_of_notMem (mt hd.mp hp1),
        indicator_of_notMem (show p.1 ∉ Iic (1 : ℝ) from hp1),
        smul_zero, zero_mul]
  rw [he]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [setIntegral_prod_mul ((Iic (1 : ℝ)).indicator (fun r => r ^ (m + n + 1)))
    (fun θ : ℝ => Real.cos θ ^ m * Real.sin θ ^ n)]
  rw [setIntegral_indicator measurableSet_Iic]
  have hi : Ioi (0 : ℝ) ∩ Iic 1 = Ioc 0 1 := by ext r; rfl
  rw [hi, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  congr 1
  rw [integral_pow]
  norm_num [Nat.cast_add]
  ring

lemma integral_unitDisk_one : (∫ p in unitDisk, (1 : ℝ)) = Real.pi := by
  have h := integral_unitDisk_monomial 0 0
  norm_num at h
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  nlinarith

lemma integral_unitDisk_fst_sq : (∫ p in unitDisk, p.1 ^ 2) = Real.pi / 4 := by
  convert integral_unitDisk_monomial 2 0 using 1 <;> norm_num
  ring

lemma integral_unitDisk_snd_sq : (∫ p in unitDisk, p.2 ^ 2) = Real.pi / 4 := by
  convert integral_unitDisk_monomial 0 2 using 1 <;> norm_num
  ring

lemma integral_unitDisk_fst_mul_snd : (∫ p in unitDisk, p.1 * p.2) = 0 := by
  have h := integral_unitDisk_monomial 1 1
  simp only [pow_one] at h
  rw [show (fun θ : ℝ => Real.cos θ * Real.sin θ) =
    (fun θ => Real.sin θ * Real.cos θ) by funext θ; ring] at h
  simpa using h

lemma integral_circle_cos_four : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4) =
    3 * Real.pi / 4 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, integral_cos_pow]
  simp
  ring

lemma integral_circle_sin_four : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 4) =
    3 * Real.pi / 4 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, integral_sin_pow]
  simp
  ring

lemma integral_circle_sin_sq_cos_sq :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos θ ^ 2) = Real.pi / 4 := by
  rw [integral_sin_sq_mul_cos_sq]
  rw [show 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi by norm_num; ring,
    Real.sin_nat_mul_pi]
  simp only [mul_zero, Real.sin_zero, sub_zero]
  ring

lemma integral_circle_sin_cos_cube :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ ^ 3) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := 0) (b := 2 * Real.pi) 0 3
  simpa using h

lemma integral_circle_sin_cube_cos :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 3 * Real.cos θ) = 0 := by
  have h := integral_sin_pow_mul_cos_pow_odd (a := 0) (b := 2 * Real.pi) 3 0
  simpa using h

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
