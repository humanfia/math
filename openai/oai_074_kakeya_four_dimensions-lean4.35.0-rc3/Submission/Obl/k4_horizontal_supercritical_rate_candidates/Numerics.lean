import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Submission.Obl.k4_horizontal_supercritical_rate_candidates

open Filter

/-- The strict supercritical margin absorbs dyadic horizon slack, including
the endpoint `κ = 1` where the actual dyadic horizon can be smaller than `a`. -/
theorem eventually_projection_fiber_budget {N K : ℕ → ℝ}
    (hN : ∀ k, 2 ≤ N k) (hK : ∀ k, 1 ≤ K k)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    {κ s₀ smax : ℝ} (hκ : κ ≤ 1) (hgap : smax < 2 * κ * s₀) :
    ∀ᶠ k in atTop, ∀ s q : ℝ, 0 ≤ s → s ≤ smax → 0 < q →
      N k ^ (-κ * s) / K k ≤ q →
      N k ^ (-2 * κ * s₀) * K k * (1 + N k ^ (-s) / q) ≤
        2 * K k * N k ^ (-s) := by
  let δ := 2 * κ * s₀ - smax
  have hδ : 0 < δ := sub_pos.mpr hgap
  filter_upwards [hsub δ hδ] with k hk
  intro s q hs hssmax hq hqlo
  have hNk : 0 < N k := (by norm_num : (0 : ℝ) < 2).trans_le (hN k)
  have hN₁ : 1 ≤ N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hN k)
  have hKpos : 0 < K k := zero_lt_one.trans_le (hK k)
  have hD : 0 ≤ N k ^ (-2 * κ * s₀) := Real.rpow_nonneg hNk.le _
  have hexp : -s ≤ -κ * s := by
    have h := mul_le_mul_of_nonneg_right hκ hs
    linarith only [h]
  have ha : N k ^ (-s) ≤ N k ^ (-κ * s) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ hexp
  have hratio : N k ^ (-s) / q ≤ K k := by
    apply (div_le_iff₀ hq).mpr
    calc
      _ ≤ N k ^ (-κ * s) := ha
      _ ≤ q * K k := (div_le_iff₀ hKpos).mp hqlo
      _ = _ := mul_comm _ _
  have hprod : N k ^ δ * N k ^ (-2 * κ * s₀) = N k ^ (-smax) := by
    rw [← Real.rpow_add hNk]
    congr 1
    dsimp [δ]
    ring
  have hKD : K k * N k ^ (-2 * κ * s₀) ≤ N k ^ (-s) := by
    calc
      _ ≤ N k ^ δ * N k ^ (-2 * κ * s₀) := mul_le_mul_of_nonneg_right hk hD
      _ = N k ^ (-smax) := hprod
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hssmax])
  calc
    _ ≤ N k ^ (-2 * κ * s₀) * K k * (2 * K k) :=
      mul_le_mul_of_nonneg_left (by linarith only [hratio, hK k]) (mul_nonneg hD hKpos.le)
    _ = 2 * K k * (K k * N k ^ (-2 * κ * s₀)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hKD (by positivity)

end Submission.Obl.k4_horizontal_supercritical_rate_candidates
