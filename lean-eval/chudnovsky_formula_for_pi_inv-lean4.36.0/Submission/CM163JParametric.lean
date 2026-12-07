import Submission.CM163InvariantChain

set_option warningAsError false

noncomputable section

open Complex Function UpperHalfPlane
open scoped Manifold

namespace CM163Certificate

open Degree41Analytic WeberSystemCertificate

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "Jₘ" => _root_.modularJ

def cmA (z : ℍ) : ℂ := Jₘ (repPoint guilleraRoot z)

def cmB (z : ℍ) : ℂ := Jₘ z

theorem cmA_mdifferentiable : MDiff cmA := by
  unfold cmA
  exact round7_modularJ_mdifferentiable.comp
    (repPoint_mdifferentiable guilleraRoot)

theorem cmB_mdifferentiable : MDiff cmB := by
  exact round7_modularJ_mdifferentiable

theorem cmV_pow_twelve (z : ℍ) :
    cmV z ^ 12 = weberF z ^ 24 := by
  simp only [cmV, guilleraState, stateValue, phaseExponent, kindValue]
  norm_num
  rw [show ((weberPhase ^ 4 * weberF z) ^ 2) ^ 12 =
      weberPhase ^ 96 * weberF z ^ 24 by ring,
    weberPhase_pow_96, one_mul]

theorem weberPhase_pow_480 : weberPhase ^ 480 = 1 := by
  rw [show 480 = 48 * 10 by norm_num, pow_mul,
    Degree41Analytic.weberPhase_pow_48]
  norm_num

theorem cmU_pow_twelve (z : ℍ) :
    cmU z ^ 12 = weberF (repPoint guilleraRoot z) ^ 24 := by
  simp only [cmU, rootValue, scaledState_guilleraState, stateValue,
    phaseExponent, kindValue]
  norm_num
  rw [show ((weberPhase ^ 20 * weberF (repPoint guilleraRoot z)) ^ 2) ^ 12 =
      weberPhase ^ 480 * weberF (repPoint guilleraRoot z) ^ 24 by ring,
    weberPhase_pow_480, one_mul]

theorem cmB_weberInvariant (z : ℍ) :
    1728 * cmB z = weberInvariant (cmV z) := by
  calc
    1728 * cmB z = jClassical z := rfl
    _ = (weberF z ^ 24 - 16) ^ 3 / weberF z ^ 24 :=
      jClassical_eq_weberF z
    _ = weberInvariant (cmV z) := by
      unfold weberInvariant
      rw [cmV_pow_twelve]

theorem cmA_weberInvariant (z : ℍ) :
    1728 * cmA z = weberInvariant (cmU z) := by
  calc
    1728 * cmA z = jClassical (repPoint guilleraRoot z) := rfl
    _ = (weberF (repPoint guilleraRoot z) ^ 24 - 16) ^ 3 /
          weberF (repPoint guilleraRoot z) ^ 24 :=
      jClassical_eq_weberF (repPoint guilleraRoot z)
    _ = weberInvariant (cmU z) := by
      unfold weberInvariant
      rw [cmU_pow_twelve]

theorem cmB_weberInvariant_function :
    (1728 : ℂ) • cmB = fun z => weberInvariant (cmV z) := by
  ext z
  exact cmB_weberInvariant z

theorem cmA_weberInvariant_function :
    (1728 : ℂ) • cmA = fun z => weberInvariant (cmU z) := by
  ext z
  exact cmA_weberInvariant z

theorem cmB_first_derivative (z : ℍ) :
    1728 * D cmB z =
      weberInvariantPrime (cmV z) * D cmV z := by
  have h := congrArg D cmB_weberInvariant_function
  rw [Derivative.normalizedDerivOfComplex_smul
      (1728 : ℂ) cmB cmB_mdifferentiable,
    weberInvariant_comp_D cmV cmV_mdifferentiable cmV_ne_zero] at h
  have hz := congrFun h z
  exact hz

theorem cmA_first_derivative (z : ℍ) :
    1728 * D cmA z =
      weberInvariantPrime (cmU z) * D cmU z := by
  have h := congrArg D cmA_weberInvariant_function
  rw [Derivative.normalizedDerivOfComplex_smul
      (1728 : ℂ) cmA cmA_mdifferentiable,
    weberInvariant_comp_D cmU cmU_mdifferentiable cmU_ne_zero] at h
  have hz := congrFun h z
  exact hz

theorem cmB_second_derivative (z : ℍ) :
    1728 * D (D cmB) z =
      weberInvariantSecond (cmV z) * (D cmV z) ^ 2 +
        weberInvariantPrime (cmV z) * D (D cmV) z := by
  have h := congrArg D (congrArg D cmB_weberInvariant_function)
  rw [Derivative.normalizedDerivOfComplex_smul
      (1728 : ℂ) cmB cmB_mdifferentiable,
    Derivative.normalizedDerivOfComplex_smul
      (1728 : ℂ) (D cmB)
      (Derivative.normalizedDerivOfComplex_mdifferentiable
        cmB_mdifferentiable),
    weberInvariant_comp_D2 cmV cmV_mdifferentiable cmV_ne_zero] at h
  have hz := congrFun h z
  exact hz

theorem cmA_second_derivative (z : ℍ) :
    1728 * D (D cmA) z =
      weberInvariantSecond (cmU z) * (D cmU z) ^ 2 +
        weberInvariantPrime (cmU z) * D (D cmU) z := by
  have h := congrArg D (congrArg D cmA_weberInvariant_function)
  rw [Derivative.normalizedDerivOfComplex_smul
      (1728 : ℂ) cmA cmA_mdifferentiable,
    Derivative.normalizedDerivOfComplex_smul
      (1728 : ℂ) (D cmA)
      (Derivative.normalizedDerivOfComplex_mdifferentiable
        cmA_mdifferentiable),
    weberInvariant_comp_D2 cmU cmU_mdifferentiable cmU_ne_zero] at h
  have hz := congrFun h z
  exact hz

def cmAOne : ℂ := weberInvariantPrime guilleraURadical / 1728

def cmATwo : ℂ := weberInvariantSecond guilleraURadical / 1728

def cmBOne : ℂ :=
  weberInvariantPrime guilleraVRadical * guilleraVPrime / 1728

def cmBTwo : ℂ :=
  (weberInvariantSecond guilleraVRadical * guilleraVPrime ^ 2 +
    weberInvariantPrime guilleraVRadical * guilleraVSecond) / 1728

theorem cmA_first_derivative_tau163 :
    D cmA tau163 = cmAOne * D cmU tau163 := by
  have h := cmA_first_derivative tau163
  rw [cmU_tau163_eq_radical] at h
  unfold cmAOne
  linear_combination h / 1728

theorem cmB_first_derivative_tau163 :
    D cmB tau163 = cmBOne * D cmU tau163 := by
  have h := cmB_first_derivative tau163
  rw [cmV_tau163_eq_radical, cmV_first_derivative] at h
  unfold cmBOne
  linear_combination h / 1728

theorem cmA_second_derivative_tau163 :
    D (D cmA) tau163 =
      cmATwo * (D cmU tau163) ^ 2 +
        cmAOne * D (D cmU) tau163 := by
  have h := cmA_second_derivative tau163
  rw [cmU_tau163_eq_radical] at h
  unfold cmATwo cmAOne
  linear_combination h / 1728

theorem cmB_second_derivative_tau163 :
    D (D cmB) tau163 =
      cmBTwo * (D cmU tau163) ^ 2 +
        cmBOne * D (D cmU) tau163 := by
  have h := cmB_second_derivative tau163
  rw [cmV_tau163_eq_radical, cmV_first_derivative,
    cmV_second_derivative] at h
  unfold cmBTwo cmBOne
  linear_combination h / 1728

end CM163Certificate
