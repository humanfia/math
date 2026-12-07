import Mathlib

/-!
# The squared Rosenau isoperimetric profile

The profile is normalized by `(4 * pi)^2` and squared. In this form its
parabolic equation is polynomial in the profile and its spatial derivatives.
-/

open Set

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

/-- The normalized squared Rosenau profile at parameter `z > 0`. -/
noncomputable def rosenauProfile (z x : ℝ) : ℝ :=
  (Real.cosh z - Real.cosh ((1 - 2 * x) * z)) / (2 * z * Real.sinh z)

lemma rosenauProfile_zero (z : ℝ) : rosenauProfile z 0 = 0 := by
  simp [rosenauProfile]

lemma rosenauProfile_one (z : ℝ) : rosenauProfile z 1 = 0 := by
  norm_num [rosenauProfile]

lemma rosenauProfile_symm (z x : ℝ) : rosenauProfile z (1 - x) = rosenauProfile z x := by
  unfold rosenauProfile
  rw [show (1 - 2 * (1 - x)) * z = -((1 - 2 * x) * z) by ring, Real.cosh_neg]

lemma rosenauProfile_pos {z x : ℝ} (hz : 0 < z) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < rosenauProfile z x := by
  apply div_pos _ (mul_pos (mul_pos (by norm_num) hz) (Real.sinh_pos_iff.mpr hz))
  apply sub_pos.mpr
  apply Real.cosh_lt_cosh.mpr
  rw [abs_of_pos hz, abs_mul]
  have ha : |1 - 2 * x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa [abs_of_pos hz] using mul_lt_mul_of_pos_right ha hz

lemma rosenauProfile_hasDerivAt (z : ℝ) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (rosenauProfile z)
      (Real.sinh ((1 - 2 * x) * z) / Real.sinh z) x := by
  have hlin : HasDerivAt (fun y : ℝ => (1 - 2 * y) * z) (-2 * z) x := by
    simpa only [id_eq, mul_one, zero_sub] using
      (((hasDerivAt_id x).const_mul 2).const_sub 1).mul_const z
  have h := ((hasDerivAt_const x (Real.cosh z)).sub hlin.cosh).div_const
    (2 * z * Real.sinh z)
  refine h.congr_deriv ?_
  field_simp [ne_of_gt hz]
  ring

lemma rosenauProfile_deriv (z : ℝ) (hz : 0 < z) :
    deriv (rosenauProfile z) = fun x => Real.sinh ((1 - 2 * x) * z) / Real.sinh z := by
  funext x
  exact (rosenauProfile_hasDerivAt z hz x).deriv

lemma rosenauProfile_hasDerivAt_deriv (z : ℝ) (hz : 0 < z) (x : ℝ) :
    HasDerivAt (deriv (rosenauProfile z))
      (-2 * z * Real.cosh ((1 - 2 * x) * z) / Real.sinh z) x := by
  rw [rosenauProfile_deriv z hz]
  have hlin : HasDerivAt (fun y : ℝ => (1 - 2 * y) * z) (-2 * z) x := by
    simpa only [id_eq, mul_one, zero_sub] using
      (((hasDerivAt_id x).const_mul 2).const_sub 1).mul_const z
  refine (hlin.sinh.div_const (Real.sinh z)).congr_deriv ?_
  ring

lemma rosenauProfile_deriv_deriv_neg (z : ℝ) (hz : 0 < z) (x : ℝ) :
    deriv (deriv (rosenauProfile z)) x < 0 := by
  rw [(rosenauProfile_hasDerivAt_deriv z hz x).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hz) (Real.cosh_pos _))
    (Real.sinh_pos_iff.mpr hz)

lemma rosenauProfile_hasDerivAt_time (x : ℝ) {z : ℝ → ℝ} {t : ℝ}
    (hz : 0 < z t) (hzd : HasDerivAt z (-2 * z t) t) :
    HasDerivAt (fun s => rosenauProfile (z s) x)
      (rosenauProfile (z t) x * deriv (deriv (rosenauProfile (z t))) x -
        (deriv (rosenauProfile (z t)) x) ^ 2 + 2 * rosenauProfile (z t) x +
        (1 - 2 * x) * deriv (rosenauProfile (z t)) x) t := by
  have hs : Real.sinh (z t) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hz)
  have hd : 2 * z t * Real.sinh (z t) ≠ 0 := by positivity
  have h := (hzd.cosh.sub ((hzd.const_mul (1 - 2 * x)).cosh)).div
    ((hzd.const_mul 2).mul hzd.sinh) hd
  refine h.congr_deriv ?_
  rw [(rosenauProfile_hasDerivAt_deriv _ hz x).deriv,
    (rosenauProfile_hasDerivAt _ hz x).deriv]
  dsimp [rosenauProfile]
  field_simp [hs, ne_of_gt hz]
  linear_combination (z t) * (Real.cosh_sq_sub_sinh_sq (z t)) -
    (z t) * (Real.cosh_sq_sub_sinh_sq (z t * (1 - 2 * x)))

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
