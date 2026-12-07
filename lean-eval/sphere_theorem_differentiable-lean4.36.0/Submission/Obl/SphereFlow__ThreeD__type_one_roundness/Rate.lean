import Mathlib

/-!
One-dimensional endpoint estimates for the extinction rate. The derivative bound and
endpoint limit below are hypotheses; their geometric proofs are separate from this module.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Set Filter
open scoped Topology

/-- A derivative close to `-c` and a zero terminal limit give a linear endpoint estimate. -/
theorem endpoint_linear_estimate
    (f f' : ℝ → ℝ) {a T c η : ℝ}
    (hderiv : ∀ t ∈ Ico a T, HasDerivWithinAt f (f' t) (Ico a T) t)
    (hbound : ∀ t ∈ Ico a T, |f' t + c| ≤ η)
    (hlim : Tendsto f (𝓝[<] T) (𝓝 0)) {t : ℝ} (ht : t ∈ Ico a T) :
    |f t - c * (T - t)| ≤ η * (T - t) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hleft : Tendsto (fun s : ℝ => |(f s + c * s) - (f t + c * t)|)
      (𝓝[<] T) (𝓝 |c * T - (f t + c * t)|) := by
    simpa using ((hlim.add (hid.const_mul c)).sub_const (f t + c * t)).abs
  have hright : Tendsto (fun s : ℝ => η * (s - t)) (𝓝[<] T) (𝓝 (η * (T - t))) :=
    (hid.sub_const t).const_mul η
  have hle : |c * T - (f t + c * t)| ≤ η * (T - t) := by
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [Ico_mem_nhdsLT ht.2] with s hs
    have hds : ∀ z ∈ Ico a T,
        HasDerivWithinAt (fun r => f r + c * r) (f' z + c) (Ico a T) z := by
      intro z hz
      convert (hderiv z hz).add ((hasDerivWithinAt_id z (Ico a T)).const_mul c) using 1 <;>
        first | rfl | simp
    have hb := (convex_Ico a T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hds (fun z hz => by simpa only [Real.norm_eq_abs] using hbound z hz)
      ht ⟨ht.1.trans hs.1, hs.2⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] using hb
  have habs : |f t - c * (T - t)| = |c * T - (f t + c * t)| := by
    rw [abs_eq_abs]
    right
    ring
  rwa [habs]

/-- The reciprocal form of the quadratic ODE comparison. -/
theorem inverse_quadratic_rate_estimate
    (r r' : ℝ → ℝ) {a T c η : ℝ}
    (hpos : ∀ t ∈ Ico a T, 0 < r t)
    (hderiv : ∀ t ∈ Ico a T, HasDerivWithinAt r (r' t) (Ico a T) t)
    (hbound : ∀ t ∈ Ico a T, |r' t / r t ^ 2 - c| ≤ η)
    (hlim : Tendsto r (𝓝[<] T) atTop) {t : ℝ} (ht : t ∈ Ico a T) :
    |(r t)⁻¹ - c * (T - t)| ≤ η * (T - t) := by
  apply endpoint_linear_estimate (fun s => (r s)⁻¹) (fun s => -r' s / r s ^ 2)
    (fun s hs => (hderiv s hs).inv (hpos s hs).ne') _ hlim.inv_tendsto_atTop ht
  intro s hs
  have heq : -r' s / r s ^ 2 + c = -(r' s / r s ^ 2 - c) := by ring
  simpa only [heq, abs_neg] using hbound s hs

/-- Convert reciprocal comparison into the dimensionless extinction-rate estimate. -/
theorem normalized_rate_of_inverse_estimate
    {r d c η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hηc : η < c)
    (h : |r⁻¹ - c * d| ≤ η * d) :
    |c * d * r - 1| ≤ η / (c - η) := by
  have hcd : 0 < c - η := sub_pos.mpr hηc
  have hlo := (abs_le.mp h).1
  have hdr : d * r ≤ (c - η)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hcd).mpr
    have hh := mul_le_mul_of_nonneg_right hlo hr.le
    have hir : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
    nlinarith
  have herr : |c * d * r - 1| ≤ η * (d * r) := by
    have hh := mul_le_mul_of_nonneg_right h hr.le
    have habs : |(r⁻¹ - c * d) * r| = |r⁻¹ - c * d| * r := by
      rw [abs_mul, abs_of_pos hr]
    rw [← habs] at hh
    have heq : (r⁻¹ - c * d) * r = -(c * d * r - 1) := by
      rw [sub_mul, inv_mul_cancel₀ hr.ne']
      ring
    simpa only [heq, abs_neg, mul_assoc] using hh
  calc
    _ ≤ η * (d * r) := herr
    _ ≤ η * (c - η)⁻¹ := mul_le_mul_of_nonneg_left hdr hη
    _ = η / (c - η) := (div_eq_mul_inv _ _).symm

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
