import Submission.Obl.k4_fixed_budget_quadratic_recovery.Numerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ReturnCutoff

open Filter

noncomputable section
set_option autoImplicit false

/-- The return budget leaves a strict exponent gap for the restored loss. -/
theorem engine_exponent_lt {b R Hq CB g : ℝ} (hb : 0 < b) (hR : 64*b ≤ R)
    (hHq : 0 ≤ Hq) (hg : 0 ≤ g) (hbudget : (Hq+3*CB+1)*g ≤ 3*b/2) : CB*g < R := by
  nlinarith only [hb,hR,hbudget,mul_nonneg hHq hg,hg]

/-- One cutoff, fixed before the path and source, pays the rounding,
world subpower, strict numerical constant and EVERY restored loss. -/
theorem exists_return_cutoff {N K : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k^ε)
    {b s target : ℝ} (hb : 0 < b) (hs : s < target) (C : ℝ) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      2 ≤ N k ∧ 2 ≤ N k^b ∧ K k ≤ N k^b ∧ C < N k^(4*b) ∧
        ∀ Cr : ℝ, Cr ≤ N k^s → 4*Cr ≤ N k^target := by
  have hN2 := hN.eventually_ge_atTop (2 : ℝ)
  have hRound := ((tendsto_rpow_atTop hb).comp hN).eventually_ge_atTop (2 : ℝ)
  have hBig := ((tendsto_rpow_atTop (by positivity : 0 < 4*b)).comp hN).eventually_ge_atTop (C+1)
  have hLoss := hN.eventually
    (Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le 4 hs)
  apply eventually_atTop.mp
  filter_upwards [hN2,hRound,hK b hb,hBig,hLoss] with k hn hr hk hc hsmall
  dsimp only [Function.comp_apply] at hr hc
  exact ⟨hn,hr,hk,by linarith only [hc],fun Cr hCr =>
    (mul_le_mul_of_nonneg_left hCr (by norm_num : (0 : ℝ) ≤ 4)).trans hsmall⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ReturnCutoff
