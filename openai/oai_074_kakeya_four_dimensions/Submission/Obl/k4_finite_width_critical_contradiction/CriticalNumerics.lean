import Mathlib

/-! Scalar estimates for the finite-narrowness critical path argument. -/

namespace Submission.Obl.k4_finite_width_critical_contradiction

/-- Segment lower bounds and a terminal upper bound force each cumulative
width to be close to the linear profile. The actual segment lengths occur. -/
theorem cumulative_narrowness_estimate
    {a b x y ℓ ζ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hζ : 0 ≤ ζ)
    (hx : (ℓ - ζ) * a ≤ x) (hy : (ℓ - ζ) * b ≤ y)
    (hxy : x + y ≤ (ℓ + ζ) * (a + b)) :
    |x - ℓ * a| ≤ 2 * ζ * (a + b) := by
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hζ ha, mul_nonneg hζ hb]

/-- Cumulative estimates give the same linear law on each segment, with twice
the cumulative error. -/
theorem narrowness_increment_estimate
    {a b x y ℓ error : ℝ}
    (hx : |x - ℓ * a| ≤ error) (hy : |y - ℓ * b| ≤ error) :
    |(y - x) - ℓ * (b - a)| ≤ 2 * error := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  rw [abs_le]
  constructor <;> nlinarith

/-- A depth gain at half the critical rate contradicts maximization once its
fixed gain dominates the three approximation errors. -/
theorem horizon_gain_contradiction
    {H rate L r r' h h' error gain : ℝ}
    (hrate : 0 < rate) (_hgain : 0 < gain)
    (hdepth : r + gain ≤ r')
    (hnode : h ≤ rate * r + error)
    (houtput : h' ≤ h + rate * gain / 2)
    (hcomposition : H ≤ h' + rate * (L - r') + error)
    (hmax : rate * L - error < H)
    (herror : 6 * error ≤ rate * gain) : False := by
  have hmono := mul_le_mul_of_nonneg_left hdepth hrate.le
  nlinarith [mul_pos hrate _hgain]

/-- An extra width gain at unchanged depth and horizon contradicts the
terminal width upper bound after a near-optimal remainder is lifted. -/
theorem width_gain_contradiction
    {ℓ ζ L r node terminal error gain : ℝ}
    (hr : 0 ≤ r) (hζ : 0 ≤ ζ)
    (hnode : ℓ * r - error ≤ node)
    (hlift : node + gain + (ℓ - ζ) * (L - r) ≤ terminal)
    (hterminal : terminal ≤ (ℓ + ζ) * L)
    (hgain : error + 2 * ζ * L < gain) : False := by
  nlinarith [mul_nonneg hζ hr]

/-- Rounding a depth changes its predicted width by at most slope times the
depth error. No positive lower bound on the slope is required. -/
theorem rounded_width_estimate
    {width actual target predicted error depthError : ℝ}
    (hwidth : 0 ≤ width)
    (hactual : |actual - width * predicted| ≤ error)
    (hdepth : |predicted - target| ≤ depthError) :
    |actual - width * target| ≤ error + width * depthError := by
  calc
    |actual - width * target| =
        |(actual - width * predicted) + width * (predicted - target)| := by
      congr 1
      ring
    _ ≤ |actual - width * predicted| + |width * (predicted - target)| := abs_add_le _ _
    _ = |actual - width * predicted| + width * |predicted - target| := by
      rw [abs_mul, abs_of_nonneg hwidth]
    _ ≤ error + width * depthError :=
      add_le_add hactual (mul_le_mul_of_nonneg_left hdepth hwidth)

end Submission.Obl.k4_finite_width_critical_contradiction
