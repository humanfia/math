import Mathlib
import Submission.Obl.k4_profile_density_bounds.Asymptotics

/-! Moving physical exponents and the exact mass units of a heavy packet. -/

namespace Submission.Obl.k4_scalar_heavy_intercept_selection

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

/-- The exponent for the physical side of a normalized base cell. -/
def physicalExponent (N Z h : ℝ) : ℝ := Z - Real.logb N h

theorem rpow_neg_physicalExponent {N Z h : ℝ} (hN : 1 < N) (hh : 0 < h) :
    N ^ (-physicalExponent N Z h) = h * N ^ (-Z) := by
  have hN₀ : 0 < N := zero_lt_one.trans hN
  rw [physicalExponent, neg_sub, sub_eq_add_neg, Real.rpow_add hN₀,
    Real.rpow_logb hN₀ hN.ne' hh]

/-- The moving physical exponent stays in a fixed compact range. It is
therefore covered by the uniform original cap hypothesis. -/
theorem physicalExponent_bounds {N Z h κ H : ℝ}
    (hN : 1 < N) (hh : 0 < h) (hh₁ : h ≤ 1) (hκ : κ ≤ 1)
    (hH : 0 < H) (hHN : H ≤ N)
    (hlower : N ^ (-κ) / H ≤ h) :
    Z ≤ physicalExponent N Z h ∧ physicalExponent N Z h ≤ Z + 2 := by
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hlog₀ : Real.logb N h ≤ 0 := by
    rw [Real.logb_le_iff_le_rpow hN hh, Real.rpow_zero]
    exact hh₁
  have hloglow : -2 ≤ Real.logb N h := by
    rw [Real.le_logb_iff_rpow_le hN hh]
    calc
      N ^ (-2 : ℝ) = N ^ (-1 : ℝ) / N := by
        simpa only [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_one] using
          Real.rpow_sub hN₀ (-1 : ℝ) 1
      _ ≤ N ^ (-κ) / H := by
        apply div_le_div₀ (Real.rpow_nonneg hN₀.le _)
          (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)) hH hHN
      _ ≤ h := hlower
  dsimp [physicalExponent]
  constructor <;> linarith

/-- Exact power identity behind the original rectangular cap. -/
theorem heavy_rectangular_scale_identity {N h Z d c : ℝ} (hN : 1 < N) (hh : 0 < h) :
    N ^ (-2 * physicalExponent N Z h - d * (1 + c)) =
      (h * N ^ (-Z)) ^ 2 * N ^ (-d) * N ^ (-d * c) := by
  have hN₀ : 0 < N := zero_lt_one.trans hN
  rw [show -2 * physicalExponent N Z h - d * (1 + c) =
    (-physicalExponent N Z h) * 2 + (-d) + (-d * c) by ring,
    Real.rpow_add hN₀, Real.rpow_add hN₀,
    Real.rpow_mul hN₀.le, Real.rpow_two,
    rpow_neg_physicalExponent hN hh]

/-- The original prior floor converts the rectangular cap to the exact
heavy-packet base ceiling, including its factor `N ^ (-d * c)`. -/
theorem rectangular_cap_to_heavy_base_units {N h Z d c H K L : ℝ} {a : ℝ≥0∞}
    (hN : 1 < N) (hh : 0 < h) (hH : 0 < H) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hprior : ENNReal.ofReal (N ^ (-d) * h / H) ≤ a) :
    ENNReal.ofReal (L * K * N ^ (-2 * physicalExponent N Z h - d * (1 + c))) ≤
      ENNReal.ofReal ((L * K * H * h * N ^ (-d * c)) * N ^ (-2 * Z)) * a := by
  have hN₀ : 0 < N := zero_lt_one.trans hN
  calc
    _ = ENNReal.ofReal ((L * K * H * h * N ^ (-d * c)) * N ^ (-2 * Z)) *
        ENNReal.ofReal (N ^ (-d) * h / H) := by
      rw [← ENNReal.ofReal_mul (by positivity), heavy_rectangular_scale_identity hN hh]
      congr 1
      have hξ : N ^ (-2 * Z) = (N ^ (-Z)) ^ 2 := by
        rw [show -2 * Z = (-Z) * 2 by ring, Real.rpow_mul hN₀.le, Real.rpow_two]
      rw [hξ]
      field_simp
    _ ≤ _ := mul_le_mul' le_rfl hprior

end

end Submission.Obl.k4_scalar_heavy_intercept_selection
