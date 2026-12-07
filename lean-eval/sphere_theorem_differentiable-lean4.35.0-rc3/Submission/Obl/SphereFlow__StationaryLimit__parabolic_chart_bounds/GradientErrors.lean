import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.GradientAlgebra

/-! Quantitative control of the lower-order terms in the gradient evolution. -/

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

theorem abs_two_products_le {x y u v R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hu : |u| ≤ S) (hv : |v| ≤ S) :
    |x * u + y * v| ≤ 2 * R * S := by
  calc
    |x * u + y * v| ≤ |x| * |u| + |y| * |v| := by
      simpa only [abs_mul] using abs_add_le (x * u) (y * v)
    _ ≤ R * S + R * S := by gcongr
    _ = _ := by ring

/-- A single coefficient controls all terms below the principal Hessian
part, assuming the compact frame bounds. -/
theorem gradient_lower_error_bound {A P C : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (k : ℝ) : ∃ J : ℝ, 0 ≤ J ∧
      ∀ a p l x y H cx cy z K Kx Ky : ℝ,
        0 ≤ a → a ≤ A → 0 ≤ p → p ≤ P → |l| ≤ 2 → 0 ≤ H →
        let q := x ^ 2 + y ^ 2
        |cx| ≤ C * (Real.sqrt H + Real.sqrt q) →
        |cy| ≤ C * (Real.sqrt H + Real.sqrt q) →
        |z| ≤ C * Real.sqrt q → |K| ≤ C → |Kx| ≤ C → |Ky| ≤ C →
        2 * a * p * (x * cx + y * cy) - 4 * a * p * q * (z - K) -
          2 * a * p * (x * Kx + y * Ky) + p * l * q * (k - a * K) ≤
          J * (1 + q + q * Real.sqrt q + Real.sqrt q * Real.sqrt H) := by
  let J := 20 * A * P * C + 2 * P * (|k| + A * C)
  refine ⟨J, by dsimp [J]; positivity, ?_⟩
  intro a p l x y H cx cy z K Kx Ky ha haA hp hpP hl hH q hcx hcy hz hK hKx hKy
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let r := Real.sqrt q
  let s := Real.sqrt H
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq
  have hx : |x| ≤ r := Real.abs_le_sqrt (by dsimp [q]; nlinarith only [sq_nonneg y])
  have hy : |y| ≤ r := Real.abs_le_sqrt (by dsimp [q]; nlinarith only [sq_nonneg x])
  have hdot := abs_two_products_le hr (show 0 ≤ C * (s + r) by positivity) hx hy hcx hcy
  have hdotK := abs_two_products_le hr hC hx hy hKx hKy
  have hterm1 : 2 * a * p * (x * cx + y * cy) ≤ 4 * A * P * C * (r * s + q) := by
    calc
      2 * a * p * (x * cx + y * cy) ≤ 2 * a * p * |x * cx + y * cy| := by gcongr; exact le_abs_self _
      _ ≤ 2 * A * P * (2 * r * (C * (s + r))) := by gcongr
      _ = _ := by nlinarith only [congrArg (fun z : ℝ => 4 * A * P * C * z) hr2]
  have hzK : |z - K| ≤ C * r + C := (abs_sub z K).trans (add_le_add hz hK)
  have hterm2 : -(4 * a * p * q * (z - K)) ≤ 4 * A * P * C * (q * r + q) := by
    calc
      -(4 * a * p * q * (z - K)) = 4 * a * p * q * (-(z - K)) := by ring
      _ ≤ 4 * a * p * q * |z - K| := by gcongr; exact neg_le_abs _
      _ ≤ 4 * A * P * q * (C * r + C) := by gcongr
      _ = _ := by ring
  have hterm3 : -(2 * a * p * (x * Kx + y * Ky)) ≤ 4 * A * P * C * r := by
    calc
      -(2 * a * p * (x * Kx + y * Ky)) = 2 * a * p * (-(x * Kx + y * Ky)) := by ring
      _ ≤ 2 * a * p * |x * Kx + y * Ky| := by gcongr; exact neg_le_abs _
      _ ≤ 2 * A * P * (2 * r * C) := by gcongr
      _ = _ := by ring
  have hsource : |k - a * K| ≤ |k| + A * C := by
    calc
      |k - a * K| ≤ |k| + |a * K| := abs_sub _ _
      _ = |k| + a * |K| := by rw [abs_mul, abs_of_nonneg ha]
      _ ≤ _ := by gcongr
  have hterm4 : p * l * q * (k - a * K) ≤ 2 * P * (|k| + A * C) * q := by
    calc
      p * l * q * (k - a * K) ≤ |p * l * q * (k - a * K)| := le_abs_self _
      _ = p * |l| * q * |k - a * K| := by simp only [abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      _ ≤ P * 2 * q * (|k| + A * C) := by gcongr
      _ = _ := by ring
  let N := 1 + q + q * r + r * s
  have hrN : r ≤ N := by
    have hroot : r ≤ 1 + q := by nlinarith only [sq_nonneg (r - 1), hr2]
    dsimp [N]
    linarith only [hroot, mul_nonneg hq hr, mul_nonneg hr hs]
  have hqN : q ≤ N := by dsimp [N]; nlinarith only [mul_nonneg hq hr, mul_nonneg hr hs]
  have hqrN : q * r ≤ N := by dsimp [N]; linarith only [hq, mul_nonneg hr hs]
  have hrsN : r * s ≤ N := by dsimp [N]; linarith only [hq, mul_nonneg hq hr]
  have hc0 : 0 ≤ 4 * A * P * C := by positivity
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hrsN hqN) hc0
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hqrN hqN) hc0
  have h3 := mul_le_mul_of_nonneg_left hrN hc0
  have h4 := mul_le_mul_of_nonneg_left hqN (show 0 ≤ 2 * P * (|k| + A * C) by positivity)
  change _ ≤ J * N
  dsimp only [J]
  nlinarith only [hterm1, hterm2, hterm3, hterm4, h1, h2, h3, h4]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
