import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.OldCellPlanks

/-! Exact determinant cancellation and fixed format budgets for actual T1 planks. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

noncomputable section
set_option autoImplicit false

theorem oldCellDensity_relative_lower {mass oldMass floor ε : ℝ}
    (ho : 0 < oldMass) (hf : 0 ≤ floor) (hm : ε * oldMass ≤ mass) :
    ε * floor / 121 ≤ oldCellDensity mass floor oldMass := by
  unfold oldCellDensity
  apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 121) (by positivity : 0 < 121 * oldMass)).mpr
  have hh := mul_le_mul_of_nonneg_right hm hf
  nlinarith only [hh]

/-- The same original determinant in the OLD density floor and physical plank
volume cancels. No grid-rounding exponent enters the observation list budget. -/
theorem physical_plank_density_lower {θ ε share β detOld mass oldMass C meshCost : ℝ}
    (ho : 0 < oldMass) (hdet : 0 < detOld) (hC : 0 < C) (hmesh : 0 < meshCost)
    (hθ : 0 ≤ θ) (hshare : 0 ≤ share) (hβ : 0 ≤ β) (hm : ε * oldMass ≤ mass) :
    θ * ε * share * β / (1936 * C * meshCost) ≤
      θ * (oldCellDensity mass (share * β * detOld / 4) oldMass / (C * meshCost)) / (4 * detOld) := by
  have hratio : ε ≤ mass / oldMass := (le_div_iff₀ ho).mpr hm
  calc _ ≤ θ * (mass / oldMass) * share * β / (1936 * C * meshCost) := by gcongr
       _ = _ := by unfold oldCellDensity; field_simp; ring

theorem class_plank_count_power {N C density lineMass ε : ℝ} {D n MC MD MR : ℕ}
    (hN : 1 ≤ N) (hD : 1 ≤ D) (hC0 : 0 ≤ C) (hC : C ≤ N ^ MC)
    (hρ : 0 < density) (hρpow : (N ^ MR)⁻¹ ≤ density)
    (hε : ε ≤ 1) (hline : lineMass ≤ 1)
    (hn : (n : ℝ) ≤ (C * (D : ℝ) ^ (2 + ε) / density) * lineMass)
    (hDpow : (D : ℝ) ≤ N ^ MD) :
    (n : ℝ) ≤ N ^ (MC + 3 * MD + MR) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : 0 < (D : ℝ) := by linarith
  have hmesh : (D : ℝ) ^ (2 + ε) ≤ (N ^ MD) ^ 3 := by
    calc _ ≤ (D : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
         _ = (D : ℝ) ^ 3 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ hD0.le hDpow 3
  have hinv : density⁻¹ ≤ N ^ MR := by
    have hh := inv_anti₀ (by positivity : 0 < (N ^ MR)⁻¹) hρpow
    simpa only [inv_inv] using hh
  have hnon : 0 ≤ C * (D : ℝ) ^ (2 + ε) / density := by positivity
  calc (n : ℝ) ≤ (C * (D : ℝ) ^ (2 + ε) / density) * lineMass := hn
       _ ≤ C * (D : ℝ) ^ (2 + ε) / density := (mul_le_mul_of_nonneg_left hline hnon).trans_eq (mul_one _)
       _ ≤ N ^ MC * (N ^ MD) ^ 3 * N ^ MR := by rw [div_eq_mul_inv]; gcongr
       _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; omega

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
