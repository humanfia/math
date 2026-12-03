import Mathlib

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- Actual world weight, finer class profile, and the original clock cube. -/
def classCubeScale (ω q N fclass err : ℝ) : ENNReal :=
  ENNReal.ofReal ω * ENNReal.ofReal (q ^ 3) * ENNReal.ofReal (N ^ (-fclass + err))

theorem classCubeScale_mul_power {N q : ℝ} (hN : 0 < N) (hq : 0 ≤ q)
    (ω fclass err C b : ℝ) :
    classCubeScale ω q N fclass err * ENNReal.ofReal (C * N ^ b) =
      ENNReal.ofReal ω * ENNReal.ofReal (C * q ^ 3 * N ^ (-fclass + err + b)) := by
  have heq : C * q ^ 3 * N ^ (-fclass + err + b) =
      (q ^ 3 * N ^ (-fclass + err)) * (C * N ^ b) := by
    rw [Real.rpow_add hN]
    ring
  rw [heq, ENNReal.ofReal_mul (by positivity : 0 ≤ q ^ 3 * N ^ (-fclass + err)),
    ENNReal.ofReal_mul (pow_nonneg hq 3)]
  unfold classCubeScale
  ring

theorem classCubeScale_light_bound {N q κ C : ℝ} (hN : 1 ≤ N) (hq : 0 ≤ q)
    (hκ : 0 ≤ κ) (hC : κ ≤ C) (ω fclass a err₀ err : ℝ) (herr : err₀ ≤ err) :
    ENNReal.ofReal ω * ENNReal.ofReal (κ * q ^ 3 * N ^ (-fclass - a + err₀)) ≤
      classCubeScale ω q N fclass err * ENNReal.ofReal (C * N ^ (-a)) := by
  rw [classCubeScale_mul_power (zero_lt_one.trans_le hN) hq]
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right hC (pow_nonneg hq 3)
  · exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · positivity
  · exact mul_nonneg (hκ.trans hC) (pow_nonneg hq 3)

theorem classCubeScale_slab_bound {N q : ℝ} (hN : 0 < N) (hq : 0 ≤ q)
    (ω fclass err₀ err₁ factor slab γ : ℝ) (hfactor : 0 ≤ factor) :
    ((ENNReal.ofReal ω * ENNReal.ofReal (N ^ (-fclass + err₀))) * ENNReal.ofReal factor *
      ENNReal.ofReal (q ^ 3)) * ENNReal.ofReal (slab * N ^ (err₁ - γ)) =
      classCubeScale ω q N fclass (err₀ + err₁) * ENNReal.ofReal ((factor * slab) * N ^ (-γ)) := by
  rw [classCubeScale_mul_power hN hq]
  have heq : (factor * slab) * q ^ 3 * N ^ (-fclass + (err₀ + err₁) + -γ) =
      (N ^ (-fclass + err₀)) * factor * q ^ 3 * (slab * N ^ (err₁ - γ)) := by
    have hexp : -fclass + (err₀ + err₁) + -γ = (-fclass + err₀) + (err₁ - γ) := by ring
    rw [hexp, Real.rpow_add hN]
    ring
  rw [heq]
  simp only [ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _),
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hN.le _) hfactor),
    ENNReal.ofReal_mul (by positivity : 0 ≤ N ^ (-fclass + err₀) * factor * q ^ 3)]
  ring

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
