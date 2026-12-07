import Mathlib
import ChallengeDeps

open Set Metric Function LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__nestedBallAnnulusChart

noncomputable abbrev UnitSphere := sphere (0 : R3) 1

/-- Linear interpolation of the radius, with fixed angular coordinate. -/
noncomputable def roundShell (r R : ℝ) (p : unitInterval × UnitSphere) : R3 :=
  (r + (p.1 : ℝ) * (R - r)) • (p.2 : R3)

theorem roundShell_continuous (r R : ℝ) : Continuous (roundShell r R) := by
  unfold roundShell
  fun_prop

theorem roundShell_norm {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (p : unitInterval × UnitSphere) :
    ‖roundShell r R p‖ = r + (p.1 : ℝ) * (R - r) := by
  have hu : ‖(p.2 : R3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
  rw [roundShell, norm_smul, Real.norm_eq_abs, abs_of_nonneg, hu, mul_one]
  exact add_nonneg hr.le (mul_nonneg p.1.property.1 (sub_nonneg.mpr hle))

theorem roundShell_injective {r R : ℝ} (hr : 0 < r) (hlt : r < R) :
    Injective (roundShell r R) := by
  rintro ⟨s, u⟩ ⟨t, v⟩ h
  have hnorm := congrArg norm h
  simp only [roundShell_norm hr hlt.le] at hnorm
  have hst : s = t := by
    apply Subtype.ext
    exact mul_right_cancel₀ (sub_ne_zero.mpr hlt.ne') (add_left_cancel hnorm)
  subst t
  have hp : 0 < r + (s : ℝ) * (R - r) :=
    add_pos_of_pos_of_nonneg hr (mul_nonneg s.property.1 (sub_nonneg.mpr hlt.le))
  have huv : (u : R3) = v := (smul_right_injective _ hp.ne') h
  cases Subtype.ext huv
  rfl

theorem range_roundShell {r R : ℝ} (hr : 0 < r) (hlt : r < R) :
    range (roundShell r R) = closedBall 0 R \ ball 0 r := by
  ext x
  simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  constructor
  · rintro ⟨⟨t, u⟩, rfl⟩
    rw [roundShell_norm hr hlt.le]
    have h₀ := t.property.1
    have h₁ := t.property.2
    dsimp
    constructor <;> nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hlt.le),
      mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hlt.le)]
  · rintro ⟨hxR, hrx⟩
    have hx : 0 < ‖x‖ := lt_of_lt_of_le hr hrx
    have hd : 0 < R - r := sub_pos.mpr hlt
    let t : unitInterval := ⟨(‖x‖ - r) / (R - r), div_nonneg (sub_nonneg.mpr hrx) hd.le,
      (div_le_one hd).2 (sub_le_sub_right hxR r)⟩
    let u : UnitSphere := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne'])⟩
    refine ⟨(t, u), ?_⟩
    change (r + (‖x‖ - r) / (R - r) * (R - r)) • (‖x‖⁻¹ • x) = x
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- Transport round coordinates by an ambient homeomorphism with prescribed values
on the small ball and on the exterior. -/
theorem chart_of_localization (f : R3 → R3) (e : R3 ≃ₜ R3) {r R : ℝ}
    (hr : 0 < r) (hlt : r < R) (hsmall : EqOn e f (closedBall 0 r))
    (hext : ∀ x, R ≤ ‖x‖ → e x = x) :
    ∃ (b : UnitSphere ≃ₜ UnitSphere) (C : unitInterval × UnitSphere → R3),
      Continuous C ∧ Injective C ∧ range C = closedBall 0 R \ (f '' ball 0 r) ∧
      (∀ u, C (0, u) = f (r • (u : R3))) ∧ ∀ u, C (1, u) = R • (b u : R3) := by
  refine ⟨Homeomorph.refl _, e ∘ roundShell r R, e.continuous.comp (roundShell_continuous _ _),
    e.injective.comp (roundShell_injective hr hlt), ?_, ?_, ?_⟩
  · have hball : e '' closedBall 0 R = closedBall 0 R := by
      ext y
      rw [e.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      by_cases hy : R < ‖y‖
      · rw [show e.symm y = y from (e.symm_apply_eq.mpr (hext y hy.le).symm)]
      · simp only [not_lt.mp hy, iff_true]
        by_contra! h
        have hh := hext (e.symm y) h.le
        rw [e.apply_symm_apply] at hh
        exact hy (hh.symm ▸ h)
    rw [range_comp, range_roundShell hr hlt, image_sdiff e.injective, hball,
      (hsmall.mono ball_subset_closedBall).image_eq]
  · intro u
    change e ((r + (0 : unitInterval).val * (R - r)) • (u : R3)) = _
    simp only [Icc.coe_zero, zero_mul, add_zero]
    apply hsmall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp u.property, mul_one]
  · intro u
    change e ((r + (1 : unitInterval).val * (R - r)) • (u : R3)) = R • (u : R3)
    simp only [Icc.coe_one, one_mul, add_sub_cancel]
    apply hext
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans hlt),
      mem_sphere_zero_iff_norm.mp u.property, mul_one]

end Submission.Obl.Piccirillo__nestedBallAnnulusChart
