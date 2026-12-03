import Submission.Lib.BR3Incidence

namespace Submission.Obl.br3_eps_heavy_strip_energy

open Submission.Lib.BR3Incidence

theorem normal_component_bounds {n₀ n₁ : ℝ} (hn : n₀ ^ 2 + n₁ ^ 2 = 1) :
    |n₀| ≤ 1 ∧ |n₁| ≤ 1 := by
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp <;>
    nlinarith [sq_nonneg n₀, sq_nonneg n₁, sq_abs n₀, sq_abs n₁]

/-- Near-parallel bounded-slope parameters force a substantial second normal component. -/
theorem normal_second_lower {n₀ n₁ a : ℝ} {l : Plane}
    (hn : n₀ ^ 2 + n₁ ^ 2 = 1) (ha : a ≤ 1 / 4)
    (hl : |l 0| ≤ 1) (hbad : |n₀ + n₁ * l 0| ≤ a) : 1 / 4 ≤ |n₁| := by
  have hn₀ : |n₀| ≤ a + |n₁| := by
    calc
      |n₀| = |(n₀ + n₁ * l 0) - n₁ * l 0| := by congr 1; ring
      _ ≤ |n₀ + n₁ * l 0| + |n₁ * l 0| := abs_sub _ _
      _ ≤ a + |n₁| := by
        rw [abs_mul]
        exact add_le_add hbad (mul_le_of_le_one_right (abs_nonneg _) hl)
  by_contra h
  have hn₁ : |n₁| < 1 / 4 := lt_of_not_ge h
  have : |n₀| ≤ 1 / 2 := by linarith
  nlinarith [sq_abs n₀, sq_abs n₁, abs_nonneg n₀, abs_nonneg n₁]

/-- The discarded part of a bush is contained in one small parameter ball. -/
theorem parallel_parameters_close {ρ a n₀ n₁ : ℝ} {x l l' : Plane}
    (hn : n₀ ^ 2 + n₁ ^ 2 = 1) (ha : a ≤ 1 / 4) (hρa : ρ ≤ a)
    (hx : |x 0| ≤ 1) (hl : |l 0| ≤ 1)
    (hbad : |n₀ + n₁ * l 0| ≤ a) (hbad' : |n₀ + n₁ * l' 0| ≤ a)
    (hxl : |residual x l| ≤ ρ) (hxl' : |residual x l'| ≤ ρ) :
    dist l l' ≤ 18 * a := by
  have hn₁ := normal_second_lower hn ha hl hbad
  have hprod : |n₁| * |l 0 - l' 0| ≤ 2 * a := by
    calc
      _ = |(n₀ + n₁ * l 0) - (n₀ + n₁ * l' 0)| := by
        rw [← abs_mul]; congr 1; ring
      _ ≤ |n₀ + n₁ * l 0| + |n₀ + n₁ * l' 0| := abs_sub _ _
      _ ≤ 2 * a := by linarith
  have hslope : |l 0 - l' 0| ≤ 8 * a := by
    nlinarith [abs_nonneg (l 0 - l' 0)]
  have hi := incident_intercept_bound hx hxl hxl'
  linarith [plane_dist_le l l']

/-- A transverse common tube meets the strip in a short segment. -/
theorem transverse_points_close {ρ a w n₀ n₁ b : ℝ} {x y l : Plane}
    (hn : n₀ ^ 2 + n₁ ^ 2 = 1) (ha : 0 < a) (ha1 : a ≤ 1)
    (hρ : 0 ≤ ρ) (hρw : ρ ≤ w) (hwa : w = a * a)
    (hx : |n₀ * x 0 + n₁ * x 1 - b| ≤ w)
    (hy : |n₀ * y 0 + n₁ * y 1 - b| ≤ w)
    (hl : |l 0| ≤ 1) (hgood : a ≤ |n₀ + n₁ * l 0|)
    (hxl : |residual x l| ≤ ρ) (hyl : |residual y l| ≤ ρ) :
    dist x y ≤ 10 * a := by
  have hn₁ := (normal_component_bounds hn).2
  have hnormal : |n₀ * (x 0 - y 0) + n₁ * (x 1 - y 1)| ≤ 2 * w := by
    calc
      _ = |(n₀ * x 0 + n₁ * x 1 - b) - (n₀ * y 0 + n₁ * y 1 - b)| := by
        congr 1; ring
      _ ≤ |n₀ * x 0 + n₁ * x 1 - b| + |n₀ * y 0 + n₁ * y 1 - b| := abs_sub _ _
      _ ≤ 2 * w := by linarith
  have hd := residual_diff_bound hxl hyl
  have hprod : a * |x 0 - y 0| ≤ 2 * w + 2 * ρ := by
    calc
      _ ≤ |n₀ + n₁ * l 0| * |x 0 - y 0| :=
        mul_le_mul_of_nonneg_right hgood (abs_nonneg _)
      _ = |(n₀ * (x 0 - y 0) + n₁ * (x 1 - y 1)) -
          n₁ * ((x 1 - y 1) - l 0 * (x 0 - y 0))| := by
        rw [← abs_mul]; congr 1; ring
      _ ≤ |n₀ * (x 0 - y 0) + n₁ * (x 1 - y 1)| +
          |n₁ * ((x 1 - y 1) - l 0 * (x 0 - y 0))| := abs_sub _ _
      _ ≤ 2 * w + 2 * ρ := by
        rw [abs_mul]
        exact add_le_add hnormal ((mul_le_of_le_one_left (abs_nonneg _) hn₁).trans hd)
  have hdist : dist x y ≤ 2 * |x 0 - y 0| + 2 * ρ := by
    linarith [plane_dist_le x y, incident_vertical_bound hl hxl hyl]
  have hmul := mul_le_mul_of_nonneg_left hdist ha.le
  have har : a * ρ ≤ ρ := mul_le_of_le_one_left hρ ha1
  have hfinal : a * dist x y ≤ a * (10 * a) := by nlinarith [hwa]
  exact (mul_le_mul_iff_right₀ ha).mp hfinal

end Submission.Obl.br3_eps_heavy_strip_energy
