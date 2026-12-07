import Submission.CM163MultiplierFormula

set_option warningAsError false

noncomputable section

namespace CM163Certificate

local notation "u₀" => (guilleraURadical : ℂ)

theorem weberInvariant_u₀_value :
    weberInvariant u₀ = -(640320 : ℂ) ^ 3 := by
  have hw := weberParameter_u₀_value
  have hu := u₀_ne_zero
  have hd := u₀_twelfth_sub_sixteen_ne_zero
  unfold weberParameter at hw
  unfold weberInvariant
  field_simp [hu, hd] at hw ⊢
  ring_nf at hw ⊢
  linear_combination hw

theorem jClassical_tau163_value :
    WeberSystemCertificate.jClassical tau163 = -(640320 : ℂ) ^ 3 := by
  rw [jClassical_eq_guilleraUAnalytic,
    CM163EliminationCertificate.guilleraAnalytic_pair_eq_radicals.1]
  exact weberInvariant_u₀_value

theorem modularJ_tau163_value :
    modularJ tau163 = -(53360 : ℂ) ^ 3 := by
  have h := jClassical_tau163_value
  unfold WeberSystemCertificate.jClassical at h
  unfold modularJ
  calc
    WeberSystemCertificate.modularJ tau163 =
        (1728 * WeberSystemCertificate.modularJ tau163) / 1728 := by
      norm_num
    _ = (-(640320 : ℂ) ^ 3) / 1728 := by rw [h]
    _ = -(53360 : ℂ) ^ 3 := by norm_num

theorem modularJ_tau163_inverse :
    (modularJ tau163)⁻¹ = -(1 : ℂ) / 53360 ^ 3 := by
  rw [modularJ_tau163_value]
  norm_num

theorem guillera_four_alpha_beta_complex :
    4 * (guilleraAlpha : ℂ) * guilleraBeta =
      (modularJ tau163)⁻¹ := by
  rw [modularJ_tau163_inverse]
  have h := congrArg (fun x : ℝ => (x : ℂ)) guillera_four_alpha_beta
  norm_num at h ⊢
  exact h

theorem classical_normalization_tau163 :
    1728 * modularJ tau163 = -(640320 : ℂ) ^ 3 := by
  rw [modularJ_tau163_value]
  norm_num

end CM163Certificate
