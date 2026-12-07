import Mathlib

/-!
# Algebra for the two-dimensional weighted gradient estimate

For `q = x²+y²`, `H` a symmetric two-by-two Hessian, and logarithmic
weight derivative `v-2`, the residuals `e0,e1` measure failure of the
weighted gradient to be critical. Keeping these residuals is useful when
a spatial cutoff is present.
-/

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

/-- The square completion behind the surface Bernstein estimate. The
coefficient `v` is the reciprocal of the positive gap `A-w`. -/
theorem bernstein_square_identity (x y h00 h01 h11 v : ℝ) :
    let q := x ^ 2 + y ^ 2
    let e0 := h00 * x + h01 * y + ((v - 2) / 2) * q * x
    let e1 := h01 * x + h11 * y + ((v - 2) / 2) * q * y
    let Z := h00 + h11 + (v / 2) * q
    q * (-2 * (h00 ^ 2 + 2 * h01 ^ 2 + h11 ^ 2)
      - 4 * q * (h00 + h11) + (4 - 4 * v) * q ^ 2
      + (v ^ 2 / 2) * q ^ 2 - (2 * v - 8) * (x * e0 + y * e1))
      = -2 * ((Z * x - e0) ^ 2 + (Z * y - e1) ^ 2 + e0 ^ 2 + e1 ^ 2) := by
  dsimp
  ring

/-- The bad Hessian trace term is dominated by a negative quartic gradient
term, apart from the explicitly recorded critical-point residual. -/
theorem bernstein_hessian_inequality (x y h00 h01 h11 v : ℝ) :
    let q := x ^ 2 + y ^ 2
    let e0 := h00 * x + h01 * y + ((v - 2) / 2) * q * x
    let e1 := h01 * x + h11 * y + ((v - 2) / 2) * q * y
    (-2 * (h00 ^ 2 + 2 * h01 ^ 2 + h11 ^ 2)
      - 4 * q * (h00 + h11) + (4 - 4 * v) * q ^ 2)
      ≤ -(v ^ 2 / 2) * q ^ 2 + (2 * v - 8) * (x * e0 + y * e1) := by
  dsimp only
  by_cases hq : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    subst x y
    simp only [mul_zero, add_zero]
    nlinarith [sq_nonneg h00, sq_nonneg h01, sq_nonneg h11]
  · have hqp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hq)
    have hid := bernstein_square_identity x y h00 h01 h11 v
    dsimp only at hid
    have hnon : -2 *
        (((h00 + h11 + v / 2 * (x ^ 2 + y ^ 2)) * x -
            (h00 * x + h01 * y + (v - 2) / 2 * (x ^ 2 + y ^ 2) * x)) ^ 2 +
         ((h00 + h11 + v / 2 * (x ^ 2 + y ^ 2)) * y -
            (h01 * x + h11 * y + (v - 2) / 2 * (x ^ 2 + y ^ 2) * y)) ^ 2 +
         (h00 * x + h01 * y + (v - 2) / 2 * (x ^ 2 + y ^ 2) * x) ^ 2 +
         (h01 * x + h11 * y + (v - 2) / 2 * (x ^ 2 + y ^ 2) * y) ^ 2) ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    have hh := hid.trans_le hnon
    have hh' := nonpos_of_mul_nonpos_right hh hqp
    linarith

/-- At an exact critical point, the residual term vanishes. -/
theorem bernstein_hessian_at_critical (x y h00 h01 h11 v : ℝ)
    (h0 : h00 * x + h01 * y = -((v - 2) / 2) * (x ^ 2 + y ^ 2) * x)
    (h1 : h01 * x + h11 * y = -((v - 2) / 2) * (x ^ 2 + y ^ 2) * y) :
    -2 * (h00 ^ 2 + 2 * h01 ^ 2 + h11 ^ 2)
      - 4 * (x ^ 2 + y ^ 2) * (h00 + h11) +
        (4 - 4 * v) * (x ^ 2 + y ^ 2) ^ 2
      ≤ -(v ^ 2 / 2) * (x ^ 2 + y ^ 2) ^ 2 := by
  have h := bernstein_hessian_inequality x y h00 h01 h11 v
  dsimp only at h
  have he0 : h00 * x + h01 * y + (v - 2) / 2 * (x ^ 2 + y ^ 2) * x = 0 := by
    rw [h0]; ring
  have he1 : h01 * x + h11 * y + (v - 2) / 2 * (x ^ 2 + y ^ 2) * y = 0 := by
    rw [h1]; ring
  simpa only [he0, he1, mul_zero, add_zero] using h


/-- A small part of the negative Hessian square can be retained to absorb
variable-frame commutator errors. -/
theorem bernstein_coercive_hessian (x y h00 h01 h11 v v0 : ℝ)
    (hv0 : 0 < v0) (hvlo : v0 ≤ v) (hvhi : v ≤ 1) :
    let q := x ^ 2 + y ^ 2
    let e0 := h00 * x + h01 * y + ((v - 2) / 2) * q * x
    let e1 := h01 * x + h11 * y + ((v - 2) / 2) * q * y
    (-2 * (h00 ^ 2 + 2 * h01 ^ 2 + h11 ^ 2)
      - 4 * q * (h00 + h11) + (4 - 4 * v) * q ^ 2) ≤
      -(v0 ^ 2 / (4 * (12 + v0 ^ 2))) * (h00 ^ 2 + 2 * h01 ^ 2 + h11 ^ 2) -
        (v0 ^ 2 / 4) * q ^ 2 + 8 * |x * e0 + y * e1| := by
  dsimp only
  set q := x ^ 2 + y ^ 2
  set e0 := h00 * x + h01 * y + (v - 2) / 2 * q * x
  set e1 := h01 * x + h11 * y + (v - 2) / 2 * q * y
  set H := h00 ^ 2 + 2 * h01 ^ 2 + h11 ^ 2
  set S := -2 * H - 4 * q * (h00 + h11) + (4 - 4 * v) * q ^ 2
  set E := x * e0 + y * e1
  have hv : 0 ≤ v := hv0.le.trans hvlo
  have hE : (2 * v - 8) * E ≤ 8 * |E| := by
    calc (2 * v - 8) * E ≤ |(2 * v - 8) * E| := le_abs_self _
      _ = |2 * v - 8| * |E| := abs_mul _ _
      _ ≤ 8 * |E| := mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith))
        (abs_nonneg _)
  have hsq : v0 ^ 2 ≤ v ^ 2 := by nlinarith
  have hmain := bernstein_hessian_inequality x y h00 h01 h11 v
  change S ≤ -(v ^ 2 / 2) * q ^ 2 + (2 * v - 8) * E at hmain
  have hstrong : S ≤ -(v0 ^ 2 / 2) * q ^ 2 + 8 * |E| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg q)]
  have hrough : S ≤ -H + 12 * q ^ 2 := by
    have hvq := mul_nonneg hv (sq_nonneg q)
    dsimp only [S, H]
    nlinarith [sq_nonneg (h00 + 2 * q), sq_nonneg (h11 + 2 * q), sq_nonneg h01]
  set θ := v0 ^ 2 / (4 * (12 + v0 ^ 2))
  have hden : 0 < 4 * (12 + v0 ^ 2) := by positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    apply (div_le_one hden).mpr
    nlinarith [sq_nonneg v0]
  have hθid : θ * (12 + v0 ^ 2) = v0 ^ 2 / 4 := by
    dsimp [θ]
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hstrong (sub_nonneg.mpr hθ1)
  have h2 := mul_le_mul_of_nonneg_left hrough hθ
  have h3 := congrArg (fun z : ℝ => z * q ^ 2) hθid
  have h4 := mul_nonneg hθ (abs_nonneg E)
  have h5 := mul_nonneg (mul_nonneg hθ (sq_nonneg v0)) (sq_nonneg q)
  change S ≤ -θ * H - v0 ^ 2 / 4 * q ^ 2 + 8 * |E|
  nlinarith only [h1, h2, h3, h4, h5]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
