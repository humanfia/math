import Submission.CM163ParameterDerivatives

set_option warningAsError false

noncomputable section

namespace CM163Certificate

/-- The negative product `alpha₀ beta₀` at the discriminant `-163` point. -/
def guilleraAlphaProduct : ℝ := -(1 : ℝ) / (4 * 53360 ^ 3)

def guilleraAlphaRadicand : ℝ := 1 - 4 * guilleraAlphaProduct

/-- Guillera's branch: `alpha₀` is the negative root and `beta₀=1-alpha₀`. -/
def guilleraAlpha : ℝ :=
  (1 - Real.sqrt guilleraAlphaRadicand) / 2

def guilleraBeta : ℝ := 1 - guilleraAlpha

theorem guilleraAlphaRadicand_pos : 0 < guilleraAlphaRadicand := by
  norm_num [guilleraAlphaRadicand, guilleraAlphaProduct]

theorem guilleraAlphaRadicand_sqrt_sq :
    Real.sqrt guilleraAlphaRadicand ^ 2 = guilleraAlphaRadicand := by
  exact Real.sq_sqrt guilleraAlphaRadicand_pos.le

theorem guillera_one_sub_two_alpha :
    1 - 2 * guilleraAlpha = Real.sqrt guilleraAlphaRadicand := by
  unfold guilleraAlpha
  ring

theorem guillera_one_sub_two_alpha_pos :
    0 < 1 - 2 * guilleraAlpha := by
  rw [guillera_one_sub_two_alpha]
  exact Real.sqrt_pos.2 guilleraAlphaRadicand_pos

theorem guillera_one_sub_two_alpha_ne_zero :
    (1 - 2 * guilleraAlpha : ℝ) ≠ 0 :=
  guillera_one_sub_two_alpha_pos.ne'

theorem guillera_alpha_beta_product :
    guilleraAlpha * guilleraBeta = guilleraAlphaProduct := by
  rw [guilleraBeta, guilleraAlpha]
  have hs := guilleraAlphaRadicand_sqrt_sq
  unfold guilleraAlphaRadicand at hs ⊢
  field_simp
  nlinarith

theorem guillera_four_alpha_beta :
    4 * guilleraAlpha * guilleraBeta = -(1 : ℝ) / 53360 ^ 3 := by
  rw [show 4 * guilleraAlpha * guilleraBeta =
      4 * (guilleraAlpha * guilleraBeta) by ring,
    guillera_alpha_beta_product]
  norm_num [guilleraAlphaProduct]

theorem guilleraAlpha_ne_zero : guilleraAlpha ≠ 0 := by
  intro h
  have hp := guillera_alpha_beta_product
  rw [h, zero_mul] at hp
  norm_num [guilleraAlphaProduct] at hp

theorem guilleraBeta_ne_zero : guilleraBeta ≠ 0 := by
  intro h
  have hp := guillera_alpha_beta_product
  rw [h, mul_zero] at hp
  norm_num [guilleraAlphaProduct] at hp

theorem guillera_alpha_delta_cast_ne_zero :
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast guillera_one_sub_two_alpha_ne_zero

theorem guillera_two_alpha_sub_one_ne_zero :
    (2 * guilleraAlpha - 1 : ℝ) ≠ 0 := by
  rw [show 2 * guilleraAlpha - 1 =
      -(1 - 2 * guilleraAlpha) by ring]
  exact neg_ne_zero.mpr guillera_one_sub_two_alpha_ne_zero

def guilleraAlphaPrime : ℂ :=
  432 * guilleraWPrime / ((1 - 2 * guilleraAlpha : ℝ) : ℂ)

def guilleraBetaPrime : ℂ :=
  432 * guilleraYPrime / ((2 * guilleraAlpha - 1 : ℝ) : ℂ)

def guilleraAlphaSecond : ℂ :=
  (2 * guilleraAlphaPrime ^ 2 + 432 * guilleraWSecond) /
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ)

def guilleraBetaSecond : ℂ :=
  (2 * guilleraBetaPrime ^ 2 + 432 * guilleraYSecond) /
    ((2 * guilleraAlpha - 1 : ℝ) : ℂ)

theorem guilleraAlphaPrime_defining_equation :
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ) * guilleraAlphaPrime =
      432 * guilleraWPrime := by
  rw [guilleraAlphaPrime]
  calc
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
        ((432 * guilleraWPrime) /
          ((1 - 2 * guilleraAlpha : ℝ) : ℂ)) =
        ((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
          (432 * guilleraWPrime) /
            ((1 - 2 * guilleraAlpha : ℝ) : ℂ) := by ring
    _ = 432 * guilleraWPrime :=
      mul_div_cancel_left₀ _ guillera_alpha_delta_cast_ne_zero

theorem guilleraBetaPrime_defining_equation :
    ((2 * guilleraAlpha - 1 : ℝ) : ℂ) * guilleraBetaPrime =
      432 * guilleraYPrime := by
  rw [guilleraBetaPrime]
  have hneg : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast guillera_two_alpha_sub_one_ne_zero
  field_simp [hneg]

theorem guilleraAlphaSecond_defining_equation :
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ) * guilleraAlphaSecond =
      2 * guilleraAlphaPrime ^ 2 + 432 * guilleraWSecond := by
  rw [guilleraAlphaSecond]
  calc
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
        ((2 * guilleraAlphaPrime ^ 2 + 432 * guilleraWSecond) /
          ((1 - 2 * guilleraAlpha : ℝ) : ℂ)) =
        ((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
          (2 * guilleraAlphaPrime ^ 2 + 432 * guilleraWSecond) /
            ((1 - 2 * guilleraAlpha : ℝ) : ℂ) := by ring
    _ = 2 * guilleraAlphaPrime ^ 2 + 432 * guilleraWSecond :=
      mul_div_cancel_left₀ _ guillera_alpha_delta_cast_ne_zero

theorem guilleraBetaSecond_defining_equation :
    ((2 * guilleraAlpha - 1 : ℝ) : ℂ) * guilleraBetaSecond =
      2 * guilleraBetaPrime ^ 2 + 432 * guilleraYSecond := by
  rw [guilleraBetaSecond]
  have hneg : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast guillera_two_alpha_sub_one_ne_zero
  field_simp [hneg]

end CM163Certificate
