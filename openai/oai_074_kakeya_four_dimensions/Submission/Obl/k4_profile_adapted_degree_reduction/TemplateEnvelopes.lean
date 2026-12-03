import Submission.Lib.K4PotentialStripAtlas.TemplateDataBounds

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Submission.Lib.K4PotentialStripAtlas

noncomputable section

/-- All actual finite slope codes fit a fixed fourth-power envelope. -/
theorem template_codes_envelope {H K κ : ℝ} (hH : 2 ≤ H) (hK : 1 ≤ K)
    (hκ : 1 ≤ κ) (hKH : K ≤ H) (hκH : κ ≤ H) :
    ((FiniteSlopePalette.codeRange K (2*κ)).card : ℝ) ≤ 225 * H^4 := by
  have hHp : 0 ≤ H := by linarith
  have hKp : 0 ≤ K := by linarith
  have hκp : 0 ≤ κ := by linarith
  have hlin : 1 + 2*κ ≤ 3*H := by linarith
  have hmul : K * (1+2*κ) ≤ H * (3*H) := mul_le_mul hKH hlin (by positivity) hHp
  have hbox : 4*K*(1+2*κ)+3 ≤ 15*H^2 := by nlinarith
  calc
    _ ≤ (4*K*(1+2*κ)+3)^2 := FiniteSlopePalette.codeRange_card_bound K (2*κ) hKp (by positivity)
    _ ≤ (15*H^2)^2 := by gcongr
    _ = _ := by ring

/-- A common power envelope gives fixed template/refinement format budgets.
Only the chart slack and final list/mass margins depend on the later tolerance. -/
theorem template_format_envelope {H x n D codes bins : ℝ} (hH : 2 ≤ H)
    (hx : 0 ≤ x) (hxH : x ≤ H) (hn : 0 ≤ n) (hnH : n ≤ H)
    (hD : 0 ≤ D) (hDH : D ≤ H) (hc : 0 ≤ codes) (hcH : codes ≤ 225*H^4)
    (hb : 0 ≤ bins) (hbH : bins ≤ 2*H) :
    x + 2*codes*(x+n*D) ≤ H^16 ∧
    4*(H^16)^2*(16*H) ≤ H^40 ∧
    H^16*(2*(H+5+H)) ≤ H^40 ∧
    2*H^16+4 ≤ H^40 ∧
    H*(2*codes)*(2*bins+1) ≤ H^40 := by
  have hH0 : 0 ≤ H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have h12 : H ≤ H^2 := by nlinarith
  have h16 : H ≤ H^6 := by simpa only [pow_one] using pow_le_pow_right₀ hH1 (by norm_num : 1 ≤ 6)
  have h901 : (901 : ℝ) ≤ H^10 := by
    calc 901 ≤ (2 : ℝ)^10 := by norm_num
      _ ≤ H^10 := pow_le_pow_left₀ (by norm_num) hH _
  have h64 : (64 : ℝ) ≤ H^6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hH 6
    norm_num at hh
    exact hh
  have h14 : (14 : ℝ) ≤ H^4 := by
    calc 14 ≤ (2 : ℝ)^4 := by norm_num
      _ ≤ H^4 := pow_le_pow_left₀ (by norm_num) hH _
  have h6 : (6 : ℝ) ≤ H^3 := by
    calc 6 ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ H^3 := pow_le_pow_left₀ (by norm_num) hH _
  have h2250 : (2250 : ℝ) ≤ H^12 := by
    calc 2250 ≤ (2 : ℝ)^12 := by norm_num
      _ ≤ H^12 := pow_le_pow_left₀ (by norm_num) hH _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ H + 2*(225*H^4)*(H+H*H) := by gcongr
      _ ≤ 901*H^6 := by
        have h45 : H^5 ≤ H^6 := pow_le_pow_right₀ hH1 (by norm_num)
        nlinarith
      _ ≤ H^10*H^6 := mul_le_mul_of_nonneg_right h901 (by positivity)
      _ = H^16 := by ring
  · calc
      _ = 64*H^33 := by ring
      _ ≤ H^6*H^33 := mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = H^39 := by ring
      _ ≤ H^40 := pow_le_pow_right₀ hH1 (by norm_num)
  · calc
      _ ≤ H^16*(14*H) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ H^16*(H^4*H) := by gcongr
      _ = H^21 := by ring
      _ ≤ H^40 := pow_le_pow_right₀ hH1 (by norm_num)
  · calc
      _ ≤ 6*H^16 := by
        have hh : 1 ≤ H^16 := one_le_pow₀ hH1
        nlinarith
      _ ≤ H^3*H^16 := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = H^19 := by ring
      _ ≤ H^40 := pow_le_pow_right₀ hH1 (by norm_num)
  · calc
      _ ≤ H*(2*(225*H^4))*(2*(2*H)+1) := by gcongr
      _ ≤ 2250*H^6 := by
        have h56 : H^5 ≤ H^6 := pow_le_pow_right₀ hH1 (by norm_num)
        nlinarith
      _ ≤ H^12*H^6 := mul_le_mul_of_nonneg_right h2250 (by positivity)
      _ = H^18 := by ring
      _ ≤ H^40 := pow_le_pow_right₀ hH1 (by norm_num)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
