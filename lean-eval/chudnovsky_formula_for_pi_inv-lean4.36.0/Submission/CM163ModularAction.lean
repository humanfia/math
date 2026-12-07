import Submission.CM163ModularCurvature

set_option warningAsError false

noncomputable section

open Complex EisensteinSeries Function MatrixGroups ModularForm UpperHalfPlane
open scoped Manifold ModularForm MatrixGroups Topology

namespace CM163Certificate

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "Jₘ" => _root_.modularJ

def cmGamma : SL(2, ℤ) := ModularGroup.T ^ (41 : ℤ) * ModularGroup.S

theorem round7_modularJ_slash (gamma : SL(2, ℤ)) :
    Jₘ ∣[(0 : ℤ)] gamma = Jₘ := by
  ext z
  have h4slash : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] gamma = E₄ := by
    rw [ModularForm.SL_slash]
    exact E₄.slash_action_eq' _ ⟨_, rfl⟩
  have h6slash : (E₆ : ℍ → ℂ) ∣[(6 : ℤ)] gamma = E₆ := by
    rw [ModularForm.SL_slash]
    exact E₆.slash_action_eq' _ ⟨_, rfl⟩
  have h4' : E₄ (gamma • z) = denom gamma z ^ (4 : ℤ) * E₄ z :=
    (ModularForm.slash_action_eq'_iff 4 (E₄ : ℍ → ℂ) gamma z).mp
      (congrFun h4slash z)
  have h6' : E₆ (gamma • z) = denom gamma z ^ (6 : ℤ) * E₆ z :=
    (ModularForm.slash_action_eq'_iff 6 (E₆ : ℍ → ℂ) gamma z).mp
      (congrFun h6slash z)
  simp only [ModularForm.SL_slash_apply]
  unfold _root_.modularJ
  rw [h4', h6']
  have hP := E4_cube_sub_E6_sq_ne_zero z
  have hPg := E4_cube_sub_E6_sq_ne_zero (gamma • z)
  have hd := denom_ne_zero gamma z
  field_simp [hP, hPg, hd]
  ring_nf
  simp

theorem cmGamma_smul_tau163 : cmGamma • tau163 =
    Degree41Analytic.repPoint guilleraRoot tau163 := by
  simpa [cmGamma, zpow_natCast, mul_smul] using
    repPoint_guilleraRoot_tau163.symm

theorem cmGamma_c_int : cmGamma 1 0 = (1 : ℤ) := by
  have hrow := ModularGroup.T_pow_mul_apply_one (41 : ℤ) ModularGroup.S
  unfold cmGamma
  simpa [ModularGroup.coe_S] using congrFun hrow (0 : Fin 2)

theorem cmGamma_d_int : cmGamma 1 1 = (0 : ℤ) := by
  have hrow := ModularGroup.T_pow_mul_apply_one (41 : ℤ) ModularGroup.S
  unfold cmGamma
  simpa [ModularGroup.coe_S] using congrFun hrow (1 : Fin 2)

theorem cmGamma_c : (cmGamma 1 0 : ℂ) = 1 := by
  exact_mod_cast cmGamma_c_int

theorem cmGamma_d : (cmGamma 1 1 : ℂ) = 0 := by
  exact_mod_cast cmGamma_d_int

theorem cmGamma_denom_tau163 :
    denom cmGamma tau163 = (tau163 : ℂ) := by
  unfold denom
  change ((cmGamma 1 0 : ℤ) : ℂ) * (tau163 : ℂ) +
      ((cmGamma 1 1 : ℤ) : ℂ) = (tau163 : ℂ)
  rw [cmGamma_c_int, cmGamma_d_int]
  ring

theorem DJ_at_cmGamma_tau163 :
    D Jₘ (cmGamma • tau163) =
      (tau163 : ℂ) ^ 2 * D Jₘ tau163 := by
  have hDraw := congrArg D (round7_modularJ_slash cmGamma)
  rw [Derivative.normalizedDerivOfComplex_SL_slash
      round7_modularJ_mdifferentiable] at hDraw
  have hWeightTwo : D Jₘ ∣[(2 : ℤ)] cmGamma = D Jₘ := by
    calc
      D Jₘ ∣[(2 : ℤ)] cmGamma =
          D Jₘ ∣[(0 + 2 : ℤ)] cmGamma -
            (fun z : ℍ ↦ ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
              (cmGamma 1 0 / denom cmGamma z) *
                (Jₘ ∣[(0 : ℤ)] cmGamma) z) := by
        ext z
        simp
      _ = D Jₘ := hDraw
  have hz := congrFun hWeightTwo tau163
  simp only [ModularForm.SL_slash_apply] at hz
  rw [cmGamma_denom_tau163] at hz
  have ht := tau163_ne_zero
  field_simp [ht] at hz
  simpa [mul_comm] using hz

theorem D2J_at_cmGamma_tau163 :
    D (D Jₘ) (cmGamma • tau163) =
      (tau163 : ℂ) ^ 4 * D (D Jₘ) tau163 +
        2 * (2 * Real.pi * Complex.I)⁻¹ * (tau163 : ℂ) ^ 3 *
          D Jₘ tau163 := by
  have hD := congrArg D (round7_modularJ_slash cmGamma)
  rw [Derivative.normalizedDerivOfComplex_SL_slash
      round7_modularJ_mdifferentiable] at hD
  have hWeightTwo : D Jₘ ∣[(2 : ℤ)] cmGamma = D Jₘ := by
    calc
      D Jₘ ∣[(2 : ℤ)] cmGamma =
          D Jₘ ∣[(0 + 2 : ℤ)] cmGamma -
            (fun z : ℍ ↦ ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
              (cmGamma 1 0 / denom cmGamma z) *
                (Jₘ ∣[(0 : ℤ)] cmGamma) z) := by
        ext z
        simp
      _ = D Jₘ := hD
  have hD2 := congrArg D hWeightTwo
  rw [Derivative.normalizedDerivOfComplex_SL_slash
      (Derivative.normalizedDerivOfComplex_mdifferentiable
        round7_modularJ_mdifferentiable)] at hD2
  have hz := congrFun hD2 tau163
  simp only [Pi.sub_apply] at hz
  simp only [ModularForm.SL_slash_apply] at hz
  rw [cmGamma_denom_tau163, cmGamma_c,
    DJ_at_cmGamma_tau163] at hz
  have ht := tau163_ne_zero
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [zpow_neg] at hz
  field_simp [ht, hp, Complex.I_ne_zero] at hz
  have hcoeff :
      2 * (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
        1 / ((Real.pi : ℂ) * Complex.I) := by
    field_simp [hp, Complex.I_ne_zero]
  rw [hcoeff]
  have hfactor : (2 : ℂ) * (tau163 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) ht
  have hz' :
      D (D Jₘ) (cmGamma • tau163) * (Real.pi : ℂ) * Complex.I *
            (tau163 : ℂ) * 2 -
          (tau163 : ℂ) ^ 4 * D Jₘ tau163 * 2 =
        (Real.pi : ℂ) * Complex.I * (tau163 : ℂ) *
          (tau163 : ℂ) ^ 4 * D (D Jₘ) tau163 * 2 := by
    norm_num at hz ⊢
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hz
  have hmul :
      (2 * (tau163 : ℂ)) *
        (((Real.pi : ℂ) * Complex.I) *
            D (D Jₘ) (cmGamma • tau163) -
          ((Real.pi : ℂ) * Complex.I) * (tau163 : ℂ) ^ 4 *
            D (D Jₘ) tau163 -
          (tau163 : ℂ) ^ 3 * D Jₘ tau163) = 0 := by
    calc
      _ = (D (D Jₘ) (cmGamma • tau163) * (Real.pi : ℂ) *
              Complex.I * (tau163 : ℂ) * 2 -
            (tau163 : ℂ) ^ 4 * D Jₘ tau163 * 2) -
          ((Real.pi : ℂ) * Complex.I * (tau163 : ℂ) *
            (tau163 : ℂ) ^ 4 * D (D Jₘ) tau163 * 2) := by ring
      _ = 0 := sub_eq_zero.mpr hz'
  have hzero :
      ((Real.pi : ℂ) * Complex.I) *
            D (D Jₘ) (cmGamma • tau163) -
          ((Real.pi : ℂ) * Complex.I) * (tau163 : ℂ) ^ 4 *
            D (D Jₘ) tau163 -
          (tau163 : ℂ) ^ 3 * D Jₘ tau163 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hfactor
  field_simp [hp, Complex.I_ne_zero]
  ring_nf at hzero ⊢
  linear_combination hzero

end CM163Certificate
