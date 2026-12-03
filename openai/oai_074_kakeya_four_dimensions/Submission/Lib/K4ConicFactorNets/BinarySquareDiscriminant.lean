/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/BinarySquareDiscriminant.lean.
   General conic-factor library export; the proofs are our own. -/
import Mathlib

/-! A quantitative obstruction to a nonsingular binary quadratic being
a square after cancellation of a linear factor. This is the scalar
core of the degree-four resultant separation estimate. -/

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

/-- If `(a X²+b XY+c Y²)²-(u X²+v XY+w Y²)Y²` is small,
the discriminant of the second binary quadratic is small. Only four
of its five coefficients are needed. -/
theorem binary_discriminant_sq_le (a b c u v w H eps : ℝ)
    (hH : 1 ≤ H) (heps : 0 ≤ eps)
    (_ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H)
    (hu : |u| ≤ H) (hv : |v| ≤ H) (hw : |w| ≤ H)
    (he0 : a ^ 2 ≤ eps)
    (he2 : |b ^ 2 + 2 * a * c - u| ≤ eps)
    (he3 : |2 * b * c - v| ≤ eps)
    (he4 : |c ^ 2 - w| ≤ eps) :
    (v ^ 2 - 4 * u * w) ^ 2 ≤ 400 * H ^ 6 * eps := by
  have hH0 : 0 ≤ H := by linarith
  have hH2 : H ≤ H ^ 2 := by nlinarith
  have hc2 : c ^ 2 ≤ H ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg c) hH0).mpr hc
  have hc6 : c ^ 6 ≤ H ^ 6 := by
    have hh := pow_le_pow_left₀ (sq_nonneg c) hc2 3
    simpa only [← pow_mul] using hh
  have hvm : |2 * b * c| ≤ 2 * H ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul hb hc (abs_nonneg _) hH0]
  have hwm : |c ^ 2| ≤ H ^ 2 := by simpa only [abs_of_nonneg (sq_nonneg c)] using hc2
  have herr : |v ^ 2 - 4 * u * w + 8 * a * c ^ 3| ≤ 11 * H ^ 2 * eps := by
    have hid : v ^ 2 - 4 * u * w + 8 * a * c ^ 3 =
        (v - 2*b*c) * (v + 2*b*c) -
          4 * (u * (w-c^2) + c^2 * (u-(b^2+2*a*c))) := by ring
    have hdiffv : |v - 2*b*c| ≤ eps := by rwa [abs_sub_comm]
    have hdiffw : |w-c^2| ≤ eps := by rwa [abs_sub_comm]
    have hdiffu : |u-(b^2+2*a*c)| ≤ eps := by rwa [abs_sub_comm]
    have hsumv : |v+2*b*c| ≤ H+2*H^2 := (abs_add_le _ _).trans (add_le_add hv hvm)
    have hvprod : |(v-2*b*c)*(v+2*b*c)| ≤ eps*(H+2*H^2) := by
      rw [abs_mul]
      exact mul_le_mul hdiffv hsumv (abs_nonneg _) heps
    have huwm : |u*(w-c^2)| ≤ H*eps := by
      rw [abs_mul]
      exact mul_le_mul hu hdiffw (abs_nonneg _) hH0
    have hwum : |c^2*(u-(b^2+2*a*c))| ≤ H^2*eps := by
      rw [abs_mul]
      exact mul_le_mul hwm hdiffu (abs_nonneg _) (sq_nonneg H)
    have hs : |u*(w-c^2)+c^2*(u-(b^2+2*a*c))| ≤ H*eps+H^2*eps :=
      (abs_add_le _ _).trans (add_le_add huwm hwum)
    rw [hid]
    calc
      _ ≤ |(v-2*b*c)*(v+2*b*c)| + |4*(u*(w-c^2)+c^2*(u-(b^2+2*a*c)))| := abs_sub _ _
      _ ≤ eps*(H+2*H^2) + 4*(H*eps+H^2*eps) := by
        apply add_le_add hvprod
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ 11*H^2*eps := by nlinarith [mul_nonneg (sub_nonneg.mpr hH2) heps]
  have hH46 : H ^ 4 ≤ H ^ 6 := pow_le_pow_right₀ hH (by omega)
  by_cases heps1 : eps ≤ 1
  · have hsmall : eps ^ 2 ≤ eps := by nlinarith
    have hlead : (8*a*c^3)^2 ≤ 64 * H^6 * eps := by
      have hh := mul_le_mul he0 hc6 (by positivity : 0 ≤ c^6) heps
      nlinarith
    have herrsq : (v^2-4*u*w+8*a*c^3)^2 ≤ 121*H^4*eps := by
      have hh := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 11*H^2*eps) |>.mpr herr
      have hh' : (11*H^2*eps)^2 ≤ 121*H^4*eps := by
        nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 121*H^4)]
      simpa only [sq_abs] using hh.trans hh'
    have hsplit : (v^2-4*u*w)^2 ≤
        2*(v^2-4*u*w+8*a*c^3)^2 + 2*(8*a*c^3)^2 := by nlinarith [sq_nonneg (v^2-4*u*w+16*a*c^3)]
    have hscale := mul_le_mul_of_nonneg_right hH46 heps
    nlinarith only [hsplit, hlead, herrsq, hscale, mul_nonneg (pow_nonneg hH0 6) heps]
  · have heps1' : 1 ≤ eps := le_of_not_ge heps1
    have hv2 : v ^ 2 ≤ H ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hH0).mpr hv
    have huw : |u*w| ≤ H^2 := by
      rw [abs_mul]
      nlinarith [mul_le_mul hu hw (abs_nonneg _) hH0]
    have hdisc : |v^2-4*u*w| ≤ 5*H^2 := by
      calc
        _ ≤ |v^2|+|4*u*w| := abs_sub _ _
        _ = v^2+4*|u*w| := by rw [abs_of_nonneg (sq_nonneg v), mul_assoc, abs_mul]; norm_num
        _ ≤ _ := by nlinarith
    have hsq := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 5*H^2) |>.mpr hdisc
    have hscale := mul_le_mul_of_nonneg_left heps1' (by positivity : 0 ≤ H^6)
    simp only [sq_abs] at hsq
    calc
      _ ≤ 25*H^4 := by nlinarith only [hsq]
      _ ≤ 25*H^6 := mul_le_mul_of_nonneg_left hH46 (by norm_num)
      _ ≤ 400*H^6*eps := by nlinarith only [hscale, mul_nonneg (pow_nonneg hH0 6) heps]

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
