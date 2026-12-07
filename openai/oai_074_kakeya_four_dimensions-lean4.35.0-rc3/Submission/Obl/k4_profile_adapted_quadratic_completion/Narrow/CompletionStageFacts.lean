import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CompletionStage

/-! Consequences of the final scalar and actual source packages. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
noncomputable section
set_option autoImplicit false

theorem CompletionNumerics.geometric_budgets {d : ProblemData} {S η : ℝ} {hd : d.Valid S η}
    {ρ Ξ δ₀ d₁ εOut εT1 ζ lam σ : ℝ} {Mp Mf Df J : ℕ}
    (num : CompletionNumerics hd ρ Ξ δ₀ d₁ Mp Mf Df J εOut εT1 ζ lam)
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hΞ : 0 < Ξ) (hL : 0 < d.L) (hσ : σ ≤ lam) :
    lam ≤ 1 ∧ σ ≤ 1 ∧ 12 * lam ≤ ρ * Ξ * d.L ∧
      7 * lam ≤ 4 * Ξ * d.L ∧ 2 * σ + δ₀ * d.L ≤ 2 * Ξ * d.L := by
  have hprod : 0 < ρ * Ξ * d.L := by positivity
  have hgap : 0 < Ξ * d.L := by positivity
  have hg : 0 < (1 - d₁) * (ρ * Ξ * d.L) := by positivity
  have hgρ : (1 - d₁) * (ρ * Ξ * d.L) ≤ ρ * Ξ * d.L :=
    mul_le_of_le_one_left hprod.le (by linarith)
  have hρΞ : ρ * Ξ * d.L ≤ Ξ * d.L := by
    calc _ = ρ * (Ξ * d.L) := by ring
         _ ≤ _ := mul_le_of_le_one_left hgap.le hρ1
  have hlg := num.lam_gain
  have hδ := num.profile_cost
  have hsmall := num.lam_le
  refine ⟨by linarith,by linarith,?_,?_,?_⟩ <;> nlinarith only [hlg,hgρ,hρΞ,hg,hσ,hδ]

theorem CompletionNumerics.class_share_power_bounds {d : ProblemData} {S η : ℝ} {hd : d.Valid S η}
    {ρ Ξ δ₀ d₁ εOut εT1 ζ lam N : ℝ} {Mp Mf Df J : ℕ}
    (num : CompletionNumerics hd ρ Ξ δ₀ d₁ Mp Mf Df J εOut εT1 ζ lam) (hN : 1 ≤ N) :
    N⁻¹ ≤ ((N ^ lam) ^ 13)⁻¹ ∧ N⁻¹ ≤ ((N ^ lam) ^ 10)⁻¹ := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hsmall := num.lam_le
  rw [subpower_inverse_pow hN0 lam 13,subpower_inverse_pow hN0 lam 10,
    ← Real.rpow_neg_one N]
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le hN <;> norm_num <;> linarith

theorem completion_sparse_cost_power {N lam C mesh ζ : ℝ} (hN : 0 < N)
    (hH : 1936 ≤ N ^ lam) (hC : 0 ≤ C) (hCH : C ≤ N ^ lam)
    (hmesh : 0 ≤ mesh) (hmeshζ : mesh ≤ N ^ ζ) :
    512 * C * mesh ≤ N ^ (2 * lam + ζ) := by
  have hpow : N ^ lam * N ^ lam * N ^ ζ = N ^ (2 * lam + ζ) := by
    rw [← Real.rpow_add hN,← Real.rpow_add hN]
    congr 1
    ring
  apply le_trans ?_ hpow.le
  exact mul_le_mul (mul_le_mul (by linarith : (512 : ℝ) ≤ N ^ lam) hCH hC (by positivity))
    hmeshζ hmesh (by positivity)

theorem completion_grid_delta_small {κ₁ ρ Ξ δ₀ u : ℝ} {m : ℕ} {s : ℕ → ℝ}
    (hg : Grid κ₁ ρ m s Ξ δ₀ u) : δ₀ ≤ 1 / 2 := by
  have hδ := hg.2.2.2.2.2.2.2.2.2.1
  have hΞ := hg.2.2.1
  linarith only [hδ,hΞ]

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
