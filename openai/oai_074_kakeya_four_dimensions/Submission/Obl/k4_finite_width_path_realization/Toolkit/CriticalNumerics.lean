/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/CriticalNumerics.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Mathlib

/-! Scalar estimates for the finite-narrowness critical path argument. -/

namespace Submission.Obl.k4_finite_width_path_realization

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

/-- The numerical depth exclusion with the actual rounded node numbers and a
slightly larger universal remainder rate. -/
theorem depth_gain_from_approximate_node
    {H rate r s r' h h' e gain q t : ℝ}
    (hrate : 0 ≤ rate) (hq : 0 ≤ q) (hr' : 0 ≤ r')
    (hdepth : r + gain ≤ r') (hround : |r - s| ≤ e)
    (hnode : h ≤ rate * s + e) (houtput : h' ≤ h + rate * gain / 2)
    (hcomposition : H ≤ h' + (rate + q) * (1 - r') + e)
    (hmax : rate - t < H)
    (hbudget : t + (rate + 2) * e + q ≤ rate * gain / 2) : False := by
  have hround' : s ≤ r + e := by linarith [(abs_le.mp hround).1]
  have hnode' := mul_le_mul_of_nonneg_left hround' hrate
  have hdepth' := mul_le_mul_of_nonneg_left hdepth hrate
  nlinarith [mul_nonneg hq hr']

/-- The numerical width exclusion uses only the rounded node depth and width.
The candidate need not be a subatlas of the original critical path. -/
theorem width_gain_from_approximate_node
    {ell ζ r s nw W e gain loss : ℝ}
    (hell : 0 ≤ ell) (hζ : 0 ≤ ζ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hround : |r - s| ≤ e) (hwidth : |nw - ell * s| ≤ 4 * ζ)
    (hcompletion : nw + gain + max 0 (ell - ζ) * (1 - r) - loss ≤ W)
    (hupper : W ≤ ell + ζ)
    (hbudget : 6 * ζ + ell * e + loss < gain) : False := by
  have hs : r - e ≤ s := by linarith [(abs_le.mp hround).2]
  have hs' := mul_le_mul_of_nonneg_left hs hell
  have hmax := mul_le_mul_of_nonneg_right (le_max_right 0 (ell - ζ))
    (sub_nonneg.mpr hr1)
  nlinarith [(abs_le.mp hwidth).1, mul_nonneg hζ hr]

/-- Internal rounding can be chosen without dividing by the optimized width,
so the zero-width case obeys exactly the same error budget. -/
theorem width_rounding_budget {ell ζ e : ℝ}
    (hell : 0 ≤ ell) (he : 0 ≤ e) (hsmall : e ≤ ζ / (ell + 1)) :
    ell * e ≤ ζ := by
  have hpos : 0 < ell + 1 := by linarith
  have := (le_div_iff₀ hpos).mp hsmall
  nlinarith

end Submission.Obl.k4_finite_width_path_realization
