import Mathlib

/-!
# Three-dimensional Ricci reaction algebra

For ordered Ricci eigenvalues `a ≤ b ≤ c`, the reaction term for `a` is
`a * (b + c) + (b - c)^2`. These scalar identities are ingredients for a
tensor maximum-principle argument; they do not supply that analytic principle.
-/

namespace Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit

/-- The quartic expression governing the reaction of the normalized traceless
Ricci norm in dimension three. -/
def ricciPinchingPolynomial (a b c : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 +
    (a + b + c) * (a ^ 3 + b ^ 3 + c ^ 3) +
    3 * (a + b + c) * a * b * c -
    (a + b + c) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)

/-- Taking the trace of the Ricci reaction gives twice its squared norm. -/
theorem ricci_reaction_trace (a b c : ℝ) :
    (a * (b + c) + (b - c) ^ 2) +
      (b * (a + c) + (a - c) ^ 2) +
      (c * (a + b) + (a - b) ^ 2) = 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  ring

/-- The Ricci reaction points into the cone `Ric ≥ ε Scal g` at its boundary,
for `0 ≤ ε ≤ 1/3`. -/
theorem ricci_reaction_relative_boundary
    (a b c ε : ℝ) (_hε : 0 ≤ ε) (hεmax : ε ≤ 1 / 3)
    (ha : a = ε * (a + b + c)) :
    2 * ε * (a ^ 2 + b ^ 2 + c ^ 2) ≤ a * (b + c) + (b - c) ^ 2 := by
  have h₁ : 0 ≤ 1 - 3 * ε := by linarith
  have h₂ : 0 ≤ 1 - ε := by linarith
  have hid : a * (b + c) + (b - c) ^ 2 -
      2 * ε * (a ^ 2 + b ^ 2 + c ^ 2) =
      ε ^ 2 * (1 - 3 * ε) * (a + b + c) ^ 2 + (1 - ε) * (b - c) ^ 2 := by
    calc
      _ = ε ^ 2 * (1 - 3 * ε) * (a + b + c) ^ 2 + (1 - ε) * (b - c) ^ 2 +
          (a - ε * (a + b + c)) *
            ((1 + ε - 3 * ε ^ 2) * (a + b + c) - (1 + 3 * ε) * a) := by ring
      _ = _ := by rw [sub_eq_zero.mpr ha]; ring
  apply sub_nonneg.mp
  rw [hid]
  positivity

/-- The squared norm of traceless Ricci is a sum of squared eigenvalue gaps. -/
theorem traceless_ricci_sq_eq (a b c : ℝ) :
    a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3 =
      ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) / 3 := by
  ring

/-- Hamilton's quartic pinching term controls the traceless Ricci norm when the
eigenvalues are nonnegative and ordered. -/
theorem ricci_pinching_lower_bound_ordered
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    a ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) ≤
      ricciPinchingPolynomial a b c := by
  have hb : 0 ≤ b - a := sub_nonneg.mpr hab
  have hc : 0 ≤ c - b := sub_nonneg.mpr hbc
  apply sub_nonneg.mp
  calc
    ricciPinchingPolynomial a b c -
        a ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) =
        a ^ 2 * ((b - a) ^ 2 + (b - a) * (c - b) + (c - b) ^ 2) / 3 +
        4 * a * (b - a) * (c - b) ^ 2 + 2 * a * (c - b) ^ 3 +
        3 * (b - a) ^ 2 * (c - b) ^ 2 + 3 * (b - a) * (c - b) ^ 3 +
        (c - b) ^ 4 := by unfold ricciPinchingPolynomial; ring
    _ ≥ 0 := by positivity

/-- The same estimate only needs the first eigenvalue to be minimal. -/
theorem ricci_pinching_lower_bound
    (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c) :
    a ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) ≤
      ricciPinchingPolynomial a b c := by
  rcases le_total b c with hbc | hcb
  · exact ricci_pinching_lower_bound_ordered a b c ha hab hbc
  · have h := ricci_pinching_lower_bound_ordered a c b ha hac hcb
    simpa only [ricciPinchingPolynomial, add_assoc, add_comm, add_left_comm,
      mul_assoc, mul_comm, mul_left_comm] using h

/-- Relative lower Ricci pinching gives a scalar-curvature-weighted quartic
coercivity bound. -/
theorem ricci_pinching_relative_lower_bound
    (a b c ε : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c) (hε : 0 ≤ ε)
    (hpinch : ε * (a + b + c) ≤ a) :
    ε ^ 2 * (a + b + c) ^ 2 *
        (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) ≤
      ricciPinchingPolynomial a b c := by
  have hs : 0 ≤ a + b + c := by linarith
  have hsq : (ε * (a + b + c)) ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hε hs) hpinch 2
  have hdef : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3 := by
    rw [traceless_ricci_sq_eq]
    positivity
  calc
    _ = (ε * (a + b + c)) ^ 2 *
        (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) := by ring
    _ ≤ a ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) :=
      mul_le_mul_of_nonneg_right hsq hdef
    _ ≤ _ := ricci_pinching_lower_bound a b c ha hab hac

/-- The numerator of the reaction of `|Ric|² / Scal²` is `-4 P`. -/
theorem ricci_reaction_ratio_numerator (a b c : ℝ) :
    2 * (a * (a * (b + c) + (b - c) ^ 2) +
      b * (b * (a + c) + (a - c) ^ 2) +
      c * (c * (a + b) + (a - b) ^ 2)) * (a + b + c) -
      4 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 =
      -4 * ricciPinchingPolynomial a b c := by
  unfold ricciPinchingPolynomial
  ring

/-- For a sufficiently small positive exponent, the reaction contribution to
`|Ric₀|² / Scal^(2-δ)` is nonpositive. -/
theorem ricci_pinching_power_reaction_nonpos
    (a b c ε δ : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδmax : δ ≤ 2 * ε ^ 2)
    (hpinch : ε * (a + b + c) ≤ a) :
    -4 * ricciPinchingPolynomial a b c +
      2 * δ * (a ^ 2 + b ^ 2 + c ^ 2) *
        (a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3) ≤ 0 := by
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := ha.trans hac
  have hA : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  have hD : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3 := by
    rw [traceless_ricci_sq_eq]
    positivity
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * δ by positivity)) hD
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδmax (sq_nonneg (a + b + c))) hD
  have h₃ := ricci_pinching_relative_lower_bound a b c ε ha hab hac hε hpinch
  nlinarith

end Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
