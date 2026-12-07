import Submission.Obl.SphereFlow__quarter_pinched_pic2.Algebra

/-! Explicit bounds on a curvature tensor from bounds on its sectional values. -/

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- Homogeneity extends the sectional bound to all orthogonal pairs. -/
theorem sectional_bound_orthogonal {ε : ℝ}
    (hsec : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → |R u v v u| ≤ ε)
    (u v : V) (huv : inner ℝ u v = 0) :
    |R u v v u| ≤ ε * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  by_cases hu : u = 0
  · subst u; simp
  by_cases hv : v = 0
  · subst v; simp
  let u' : V := ‖u‖⁻¹ • u
  let v' : V := ‖v‖⁻¹ • v
  have hu' : ‖u'‖ = 1 := norm_smul_inv_norm hu
  have hv' : ‖v'‖ = 1 := norm_smul_inv_norm hv
  have huv' : inner ℝ u' v' = 0 := by simp [u', v', inner_smul_left, inner_smul_right, huv]
  have he := hsec u' v' hu' hv' huv'
  have hue : u = ‖u‖ • u' := by simp [u', smul_smul, norm_ne_zero_iff.mpr hu]
  have hve : v = ‖v‖ • v' := by simp [v', smul_smul, norm_ne_zero_iff.mpr hv]
  have hR : R u v v u = (‖u‖ ^ 2 * ‖v‖ ^ 2) * R u' v' v' u' := by
    conv_lhs => rw [hue, hve]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hR, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc
    _ ≤ (‖u‖ ^ 2 * ‖v‖ ^ 2) * ε := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

variable
  (hfirst : ∀ u v w z, R u v w z = -R v u w z)
  (hlast : ∀ u v w z, R u v w z = -R u v z w)

include hfirst hlast in
/-- Removing a component parallel to the first vector preserves a sectional numerator. -/
theorem sectional_sub_smul (u v : V) (c : ℝ) :
    R u (v - c • u) (v - c • u) u = R u v v u := by
  have hz₁ : R u u v u = 0 := by linarith [hfirst u u v u]
  have hz₂ : R u v u u = 0 := by linarith [hlast u v u u]
  have hz₃ : R u u u u = 0 := by linarith [hfirst u u u u]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hz₁, hz₂, hz₃, mul_zero, sub_zero]

include hfirst hlast in
/-- A sectional bound on orthonormal pairs gives a homogeneous bound on all
sectional numerators. -/
theorem sectional_bound_all {ε : ℝ} (hε : 0 ≤ ε)
    (hsec : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → |R u v v u| ≤ ε)
    (u v : V) : |R u v v u| ≤ ε * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  by_cases hu : u = 0
  · subst u; simp
  let u' : V := ‖u‖⁻¹ • u
  have hu' : ‖u'‖ = 1 := norm_smul_inv_norm hu
  let a : ℝ := inner ℝ u' v
  let w : V := v - a • u'
  have horth : inner ℝ u' w = 0 := by simp [w, inner_sub_right, inner_smul_right, hu', a]
  have hw : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have he : ‖w‖ ^ 2 = ‖v‖ ^ 2 - a ^ 2 := by
      simp only [w, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu', mul_one,
        real_inner_smul_right]
      rw [real_inner_comm u' v]
      change ‖v‖ ^ 2 - 2 * (a * a) + |a| ^ 2 = ‖v‖ ^ 2 - a ^ 2
      rw [sq_abs]
      ring
    rw [he]
    linarith [sq_nonneg a]
  have hb := sectional_bound_orthogonal R hsec u' w horth
  rw [sectional_sub_smul R hfirst hlast u' v a, hu', one_pow, mul_one] at hb
  have hb' : |R u' v v u'| ≤ ε * ‖v‖ ^ 2 :=
    hb.trans (mul_le_mul_of_nonneg_left hw hε)
  have hue : u = ‖u‖ • u' := by simp [u', smul_smul, norm_ne_zero_iff.mpr hu]
  have he : R u v v u = ‖u‖ ^ 2 * R u' v v u' := by
    conv_lhs => rw [hue]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ‖u‖ ^ 2 * (ε * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
    _ = _ := by ring


include hfirst hlast in
/-- Curvature polarization gives a dimension-independent tensor bound from
sectional bounds. The constant six is sufficient for quantitative interpolation. -/
theorem curvature_bound_of_sectional_bound
    (hcyc : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsec : ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → |R u v v u| ≤ ε)
    (u v w z : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    |R u v w z| ≤ 6 * ε := by
  have hsmall (a b : V) (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) : |R a b b a| ≤ 16 * ε := by
    have ha2 : ‖a‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg a]
    have hb2 : ‖b‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg b]
    calc
      _ ≤ ε * ‖a‖ ^ 2 * ‖b‖ ^ 2 := sectional_bound_all R hfirst hlast hε hsec a b
      _ ≤ ε * 4 * 4 := mul_le_mul (mul_le_mul_of_nonneg_left ha2 hε) hb2
        (sq_nonneg _) (mul_nonneg hε (by norm_num))
      _ = _ := by ring
  have hadd (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a + b‖ ≤ 2 := by
    calc _ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
         _ = 2 := by rw [ha, hb]; norm_num
  have hsub (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a - b‖ ≤ 2 := by
    calc _ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
         _ = 2 := by rw [ha, hb]; norm_num
  have h₁ := abs_le.mp (hsmall (u + z) (v + w) (hadd u z hu hz) (hadd v w hv hw))
  have h₂ := abs_le.mp (hsmall (u - z) (v - w) (hsub u z hu hz) (hsub v w hv hw))
  have h₃ := abs_le.mp (hsmall (u + z) (v - w) (hadd u z hu hz) (hsub v w hv hw))
  have h₄ := abs_le.mp (hsmall (u - z) (v + w) (hsub u z hu hz) (hadd v w hv hw))
  have h₅ := abs_le.mp (hsmall (u + w) (v + z) (hadd u w hu hw) (hadd v z hv hz))
  have h₆ := abs_le.mp (hsmall (u - w) (v - z) (hsub u w hu hw) (hsub v z hv hz))
  have h₇ := abs_le.mp (hsmall (u + w) (v - z) (hadd u w hu hw) (hsub v z hv hz))
  have h₈ := abs_le.mp (hsmall (u - w) (v + z) (hsub u w hu hw) (hadd v z hv hz))
  have hid := berger_identity R hfirst hlast hcyc u v w z
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2,
    h₅.1, h₅.2, h₆.1, h₆.2, h₇.1, h₇.2, h₈.1, h₈.2]

end

end Submission.Obl.SphereFlow__pic2_rounding
