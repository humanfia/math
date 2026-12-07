import Submission.CM163RepDerivative

set_option warningAsError false

noncomputable section

namespace CM163Certificate

local notation "u₀" => (guilleraURadical : ℂ)
local notation "v₀" => guilleraVRadical
local notation "k₀" => (alphaK : ℂ)
local notation "δ₀" => (((1 - 2 * guilleraAlpha : ℝ) : ℂ))

theorem weberParameter_eq_inv_weberInvariant (x : ℂ)
    (hx : x ≠ 0) (hd : x ^ 12 - 16 ≠ 0) :
    weberParameter x = (weberInvariant x)⁻¹ := by
  unfold weberParameter weberInvariant
  field_simp [hx, hd]

theorem weberParameter_v₀_value :
    weberParameter v₀ = -(1 : ℂ) / 640320 ^ 3 := by
  rw [weberParameter_eq_inv_weberInvariant v₀ v₀_ne_zero
    v₀_twelfth_sub_sixteen_ne_zero]
  have hj := jClassical_eq_guilleraVAnalytic
  rw [CM163EliminationCertificate.guilleraAnalytic_pair_eq_radicals.2] at hj
  rw [← hj, jClassical_tau163_value]
  norm_num

theorem weberParameter_u₀_ne_zero : weberParameter u₀ ≠ 0 := by
  rw [weberParameter_u₀_value]
  norm_num

theorem weberParameter_v₀_ne_zero : weberParameter v₀ ≠ 0 := by
  rw [weberParameter_v₀_value]
  norm_num

theorem alphaK_eq_parameter_u₀ :
    k₀ = 432 * weberParameter u₀ := by
  rw [weberParameter_u₀_value]
  norm_num [alphaK]

theorem alphaK_eq_parameter_v₀ :
    k₀ = 432 * weberParameter v₀ := by
  rw [weberParameter_v₀_value]
  norm_num [alphaK]

theorem weberInvariantPrime_eq_parameter (x : ℂ)
    (hx : x ≠ 0) (hd : x ^ 12 - 16 ≠ 0) :
    weberInvariantPrime x =
      -weberParameterPrime x / weberParameter x ^ 2 := by
  unfold weberInvariantPrime weberParameterPrime weberParameter
  field_simp [hx, hd]

theorem weberInvariantSecond_eq_parameter (x : ℂ)
    (hx : x ≠ 0) (_hd : x ^ 12 - 16 ≠ 0) :
    weberInvariantSecond x =
      (2 * weberParameterPrime x ^ 2 -
        weberParameter x * weberParameterSecond x) /
          weberParameter x ^ 3 := by
  unfold weberInvariantSecond weberParameterPrime
  unfold weberParameterSecond weberParameter
  field_simp [hx, _hd]
  ring

theorem cmAOne_parameter :
    cmAOne = -guilleraWPrime /
      (1728 * weberParameter u₀ ^ 2) := by
  unfold cmAOne
  rw [weberInvariantPrime_eq_parameter u₀ u₀_ne_zero
    u₀_twelfth_sub_sixteen_ne_zero, ← guilleraWPrime_eq]
  ring

theorem cmATwo_parameter :
    cmATwo =
      (2 * guilleraWPrime ^ 2 -
        weberParameter u₀ * guilleraWSecond) /
          (1728 * weberParameter u₀ ^ 3) := by
  unfold cmATwo
  rw [weberInvariantSecond_eq_parameter u₀ u₀_ne_zero
    u₀_twelfth_sub_sixteen_ne_zero,
    ← guilleraWPrime_eq, ← guilleraWSecond_eq]
  ring

theorem cmBOne_parameter :
    cmBOne = -guilleraYPrime /
      (1728 * weberParameter v₀ ^ 2) := by
  unfold cmBOne
  rw [weberInvariantPrime_eq_parameter v₀ v₀_ne_zero
    v₀_twelfth_sub_sixteen_ne_zero, guilleraYPrime_eq]
  ring

theorem cmBTwo_parameter :
    cmBTwo =
      (2 * guilleraYPrime ^ 2 -
        weberParameter v₀ * guilleraYSecond) /
          (1728 * weberParameter v₀ ^ 3) := by
  unfold cmBTwo
  rw [weberInvariantSecond_eq_parameter v₀ v₀_ne_zero
      v₀_twelfth_sub_sixteen_ne_zero,
    weberInvariantPrime_eq_parameter v₀ v₀_ne_zero
      v₀_twelfth_sub_sixteen_ne_zero,
    guilleraYPrime_eq, guilleraYSecond_eq]
  have hw := weberParameter_v₀_ne_zero
  field_simp [hw]
  ring

theorem cmAOne_alpha :
    cmAOne = -δ₀ * guilleraAlphaPrime / (4 * k₀ ^ 2) := by
  rw [cmAOne_parameter, alphaK_eq_parameter_u₀]
  have hw := weberParameter_u₀_ne_zero
  have hδ := guillera_alpha_delta_cast_ne_zero
  unfold guilleraAlphaPrime
  field_simp [hw, hδ]
  ring

theorem cmBOne_alpha :
    cmBOne = δ₀ * guilleraBetaPrime / (4 * k₀ ^ 2) := by
  rw [cmBOne_parameter, alphaK_eq_parameter_v₀]
  have hw := weberParameter_v₀_ne_zero
  have hδ : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast guillera_two_alpha_sub_one_ne_zero
  unfold guilleraBetaPrime
  field_simp [hw, hδ]
  push_cast
  ring

theorem cmATwo_alpha :
    cmATwo =
      (k₀ + δ₀ ^ 2) / (2 * k₀ ^ 3) * guilleraAlphaPrime ^ 2 -
        δ₀ / (4 * k₀ ^ 2) * guilleraAlphaSecond := by
  rw [cmATwo_parameter, alphaK_eq_parameter_u₀]
  have hw := weberParameter_u₀_ne_zero
  have hδ := guillera_alpha_delta_cast_ne_zero
  unfold guilleraAlphaSecond guilleraAlphaPrime
  field_simp [hw, hδ]
  ring

theorem cmBTwo_alpha :
    cmBTwo =
      (k₀ + δ₀ ^ 2) / (2 * k₀ ^ 3) * guilleraBetaPrime ^ 2 +
        δ₀ / (4 * k₀ ^ 2) * guilleraBetaSecond := by
  rw [cmBTwo_parameter, alphaK_eq_parameter_v₀]
  have hw := weberParameter_v₀_ne_zero
  have hδ : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast guillera_two_alpha_sub_one_ne_zero
  unfold guilleraBetaSecond guilleraBetaPrime
  field_simp [hw, hδ]
  push_cast
  ring

end CM163Certificate
