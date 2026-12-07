import Mathlib

open Set

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

/-- A reciprocal quantity that vanishes at extinction and whose derivative
approaches `-a` at a power rate has the corresponding linear extinction profile.
Only right derivatives before the extinction time are required. -/
theorem reciprocal_extinction_profile {f f' : ℝ → ℝ} {t T a B δ : ℝ}
    (ht : t ≤ T) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hf : ContinuousOn f (Icc t T)) (hfT : f T = 0)
    (hderiv : ∀ s ∈ Ico t T, HasDerivWithinAt f (f' s) (Ici s) s)
    (hbound : ∀ s ∈ Ico t T, |f' s + a| ≤ B * (T - s) ^ δ) :
    |f t - a * (T - t)| ≤ B * (T - t) ^ (δ + 1) := by
  by_cases heq : t = T
  · subst t
    simp [hfT, Real.zero_rpow (by linarith : δ + 1 ≠ 0)]
  have htT : t < T := lt_of_le_of_ne ht heq
  have hcont : ContinuousOn (fun s => f s - a * (T - s)) (Icc t T) :=
    hf.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hd : ∀ s ∈ Ico t T,
      HasDerivWithinAt (fun u => f u - a * (T - u)) (f' s + a) (Ici s) s := by
    intro s hs
    convert (hderiv s hs).sub
      (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul a).hasDerivWithinAt using 1 <;>
      first | rfl | simp
  have hb : ∀ s ∈ Ico t T, ‖f' s + a‖ ≤ B * (T - t) ^ δ := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact (hbound s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) hδ) hB)
  have hm := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hd hb T ⟨ht, le_rfl⟩
  calc
    |f t - a * (T - t)| ≤ B * (T - t) ^ δ * (T - t) := by
      simpa only [hfT, sub_self, mul_zero, sub_zero, zero_sub, norm_neg,
        Real.norm_eq_abs] using hm
    _ = B * (T - t) ^ (δ + 1) := by
      rw [Real.rpow_add (sub_pos.mpr htT), Real.rpow_one]
      ring

/-- A Type-I upper bound converts an error for reciprocal curvature into
an error for the rescaled curvature itself. -/
theorem curvature_profile_of_reciprocal {q r a b B δ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (ha : 0 < a) (hB : 0 ≤ B)
    (hupper : r * q ≤ b)
    (herror : |q⁻¹ - a * r| ≤ B * r ^ (δ + 1)) :
    |r * q - 1 / a| ≤ (b * B / a) * r ^ δ := by
  have hid : r * q - 1 / a = -(q / a) * (q⁻¹ - a * r) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (div_pos hq ha)]
  calc
    q / a * |q⁻¹ - a * r| ≤ q / a * (B * r ^ (δ + 1)) :=
      mul_le_mul_of_nonneg_left herror (div_pos hq ha).le
    _ = (r * q) * (B / a * r ^ δ) := by
      rw [Real.rpow_add hr, Real.rpow_one]
      ring
    _ ≤ b * (B / a * r ^ δ) := mul_le_mul_of_nonneg_right hupper
      (mul_nonneg (div_nonneg hB ha.le) (Real.rpow_nonneg hr.le δ))
    _ = _ := by ring

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
