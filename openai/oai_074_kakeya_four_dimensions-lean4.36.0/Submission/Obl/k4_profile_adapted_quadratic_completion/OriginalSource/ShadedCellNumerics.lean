import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CellCoefficientBounds

/-! The actual weighted original-cell bill cancels its world weight and clock. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

theorem weighted_clock_cube_real_bound {ω q qchild Λ : ℝ} {D : ℕ}
    (hω : 0 < ω) (hq : 0 < q) (hD : 0 < D) (hΛ : 0 ≤ Λ)
    (hclock : (D : ℝ) * qchild = q) {mass : ENNReal}
    (hbill : (ENNReal.ofReal ω * ENNReal.ofReal q) * mass ≤
      ENNReal.ofReal ω * ENNReal.ofReal (qchild^3 * Λ)) :
    mass.toReal ≤ q^2 * Λ / (D : ℝ)^3 := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hchild : qchild = q / (D : ℝ) := by
    apply (eq_div_iff hDr.ne').mpr
    simpa only [mul_comm] using hclock
  have hqchild : 0 < qchild := by rw [hchild]; positivity
  have hc : ENNReal.ofReal q * mass ≤ ENNReal.ofReal (qchild^3 * Λ) :=
    (ENNReal.mul_le_mul_iff_left (ne_of_gt (ENNReal.ofReal_pos.mpr hω))
      ENNReal.ofReal_ne_top).mp (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hbill)
  have hh : mass ≤ ENNReal.ofReal (qchild^3 * Λ) / ENNReal.ofReal q :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hq)))
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hc)
  rw [← ENNReal.ofReal_div_of_pos hq] at hh
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ qchild^3 * Λ / q)] at hr
  apply hr.trans_eq
  rw [hchild]
  field_simp

theorem actual_cell_series_nonneg {W : ℕ} (p : OriginalPath W)
    {N δ₀ L Kworld K θ α Uclass A base d τ pad loss gain : ℝ}
    (hN : 0 < N) (hκ : 0 ≤ p.κ) (hK : 0 ≤ K) (hθ : 0 < θ) (hd : d < 1) :
    0 ≤ ((sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ *
      classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ N α Uclass)
        (A * N^base) (1 / (2 * p.κ)) *
          N^(τ + 4*δ₀*L + d*(pad+loss) - gain/2)) /
            (1-(2 : ℝ)^(-((1-d)/2)))) := by
  have hc : 0 ≤ sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ := by
    unfold sameAmplitudeCellCountConstant originalCoarseCellVolumeFactor originalCoarseCellRadius
    positivity
  have hb : 0 ≤ classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ N α Uclass)
      (A * N^base) (1 / (2 * p.κ)) := hκ.trans (le_max_left _ _)
  have hden : 0 < 1-(2 : ℝ)^(-((1-d)/2)) := by
    have hh := (amplitude_decay_ratio_lt_one (show 0 < (1-d)/2 by linarith only [hd])).2
    linarith only [hh]
  exact div_nonneg (mul_nonneg (mul_nonneg hc hb) (Real.rpow_pos_of_pos hN _).le) hden.le

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
