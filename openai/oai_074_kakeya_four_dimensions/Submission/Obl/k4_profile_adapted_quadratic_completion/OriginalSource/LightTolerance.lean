import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.MultiLevelLightness

/-! The internal pure-density tolerance may be smaller than the requested
final tolerance. Full original-reference lightness transfers in precisely
that direction; output Width then uses the accepted width monotonicity. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

theorem AtlasData.multiLevelLight.mono_tolerance {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {N L ρ Ξ d₁ τ τ₀ α e : ℝ} {ν : Fin W → Measure Trajectory} {H : Fin W → Set Incidence}
    (hlight : a.multiLevelLight N L ρ Ξ d₁ τ α e ν H) (hN : 1 ≤ N) (hτ : τ₀ ≤ τ) :
    a.multiLevelLight N L ρ Ξ d₁ τ₀ α e ν H := by
  intro v b hw hlev ag width code hgain hag hroom hwidth hwidth1 hdepth hprecision
  have hfit : N ^ α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) + width / 2 ≤
        N ^ (ρ * Ξ * L + τ) * delta N (p.r (p.lev b) + ag * L) := by
    apply hprecision.trans
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (Submission.Lib.K4XInterface.gδ_pos _ _).le
  apply (hlight v b hw hlev ag width code hgain hag hroom hwidth hwidth1 hdepth hfit).trans_le
  apply mul_le_mul' ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
