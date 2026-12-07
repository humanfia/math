import Mathlib

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The variational inequality on nonnegative probability densities is the
positive-part Euler equation. The measure may be a compact-domain restriction. -/
theorem positive_part_of_probability_variation
    (u F : X → ℝ) (hu : MemLp u 2 μ) (hF : MemLp F 2 μ)
    (hupos : ∀ᵐ x ∂μ, 0 ≤ u x) (humass : ∫ x, u x ∂μ = 1)
    (lam c : ℝ) (hlam : 0 < lam)
    (hc : ∫ x, u x * (F x - lam * u x) ∂μ = c)
    (hvar : ∀ w : X → ℝ, MemLp w 2 μ →
      (∀ᵐ x ∂μ, 0 ≤ w x) → (∫ x, w x ∂μ) = 1 →
      (∫ x, w x * (F x - lam * u x) ∂μ) ≤ c) :
    ∀ᵐ x ∂μ, u x = max (F x - c) 0 / lam := by
  let r : X → ℝ := fun x => F x - lam * u x
  let q : X → ℝ := fun x => r x - c
  let z : X → ℝ := fun x => max (q x) 0
  have hr : MemLp r 2 μ := hF.sub (hu.const_mul lam)
  have hq : MemLp q 2 μ := hr.sub (memLp_const c)
  have hz : MemLp z 2 μ := by
    apply hq.of_le (hq.aestronglyMeasurable.sup aestronglyMeasurable_const)
    apply ae_of_all
    intro x
    change ‖max (q x) 0‖ ≤ ‖q x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hui : Integrable u μ := hu.integrable (by norm_num)
  have hzi : Integrable z μ := hz.integrable (by norm_num)
  have hur : Integrable (fun x => u x * r x) μ := hu.integrable_mul hr
  have hzr : Integrable (fun x => z x * r x) μ := hz.integrable_mul hr
  have hzq : Integrable (fun x => z x * q x) μ := hz.integrable_mul hq
  have huq : Integrable (fun x => u x * q x) μ := hu.integrable_mul hq
  have hzpos (x : X) : 0 ≤ z x := le_max_right _ _
  let m : ℝ := 1 + ∫ x, z x ∂μ
  have hm : 0 < m := by
    have hi : 0 ≤ ∫ x, z x ∂μ := integral_nonneg hzpos
    dsimp [m]
    linarith
  let w : X → ℝ := fun x => (u x + z x) / m
  have hw : MemLp w 2 μ := by
    simpa only [w, div_eq_mul_inv, Pi.add_apply] using (hu.add hz).mul_const m⁻¹
  have hwpos : ∀ᵐ x ∂μ, 0 ≤ w x := by
    filter_upwards [hupos] with x hx
    exact div_nonneg (add_nonneg hx (hzpos x)) hm.le
  have hwmass : ∫ x, w x ∂μ = 1 := by
    rw [show w = (fun x => (u x + z x) / m) from rfl,
      integral_div, integral_add hui hzi, humass]
    exact div_self hm.ne'
  have hwvar := hvar w hw hwpos hwmass
  have hwr : (∫ x, w x * r x ∂μ) = (c + ∫ x, z x * r x ∂μ) / m := by
    calc
      _ = ∫ x, (u x * r x + z x * r x) / m ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by dsimp [w]; ring)
      _ = _ := by rw [integral_div, integral_add hur hzr, hc]
  change (∫ x, w x * r x ∂μ) ≤ c at hwvar
  rw [hwr, div_le_iff₀ hm] at hwvar
  have hzqle : (∫ x, z x * q x ∂μ) ≤ 0 := by
    have heq : (∫ x, z x * q x ∂μ) =
        (∫ x, z x * r x ∂μ) - c * ∫ x, z x ∂μ := by
      calc
        _ = ∫ x, z x * r x - c * z x ∂μ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun x => by dsimp [q]; ring)
        _ = _ := by rw [integral_sub hzr (hzi.const_mul c), integral_const_mul]
    rw [heq]
    dsimp [m] at hwvar
    linarith
  have hzqpos (x : X) : 0 ≤ z x * q x := by
    by_cases hx : 0 ≤ q x
    · exact mul_nonneg (hzpos x) hx
    · simp [z, max_eq_right (le_of_not_ge hx)]
  have hzqzero : ∀ᵐ x ∂μ, z x * q x = 0 := by
    apply (integral_eq_zero_iff_of_nonneg hzqpos hzq).mp
    exact le_antisymm hzqle (integral_nonneg hzqpos)
  have hqnonpos : ∀ᵐ x ∂μ, q x ≤ 0 := by
    filter_upwards [hzqzero] with x hx
    by_contra! hqpos
    have hzval : z x = q x := max_eq_left hqpos.le
    rw [hzval] at hx
    nlinarith
  have huqzero : ∫ x, -(u x * q x) ∂μ = 0 := by
    have heq : (∫ x, u x * q x ∂μ) = c - c * ∫ x, u x ∂μ := by
      calc
        _ = ∫ x, u x * r x - c * u x ∂μ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun x => by dsimp [q]; ring)
        _ = _ := by rw [integral_sub hur (hui.const_mul c), integral_const_mul, hc]
    rw [integral_neg, heq, humass]
    ring
  have huqnonneg : ∀ᵐ x ∂μ, 0 ≤ -(u x * q x) := by
    filter_upwards [hupos, hqnonpos] with x hx hqx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx hqx)
  have hcomp : ∀ᵐ x ∂μ, u x * q x = 0 := by
    have heq := (integral_eq_zero_iff_of_nonneg_ae huqnonneg huq.neg).mp huqzero
    filter_upwards [heq] with x hx
    exact neg_eq_zero.mp hx
  filter_upwards [hupos, hqnonpos, hcomp] with x hux hqx hcx
  by_cases hzero : u x = 0
  · have hFc : F x - c ≤ 0 := by
      dsimp [q, r] at hqx
      rw [hzero] at hqx
      linarith
    simp [hzero, max_eq_right hFc]
  · have hqzero : q x = 0 := (mul_eq_zero.mp hcx).resolve_left hzero
    have heq : F x - c = lam * u x := by
      dsimp [q, r] at hqzero
      linarith
    rw [heq, max_eq_left (mul_nonneg hlam.le hux), mul_div_cancel_left₀ _ hlam.ne']

end Submission.Obl.hs304_escape_cutoff_decay
