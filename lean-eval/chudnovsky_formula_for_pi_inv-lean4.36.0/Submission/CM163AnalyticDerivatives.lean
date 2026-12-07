import Submission.CM163MvPolynomialChain

set_option warningAsError false

noncomputable section

open Complex Function MvPolynomial UpperHalfPlane
open scoped Manifold

namespace CM163Certificate

open Degree41Analytic Degree41Certificate

local notation "D" => Derivative.normalizedDerivOfComplex

def cmU (z : ℍ) : ℂ :=
  rootValue guilleraState guilleraRoot z ^ 2

def cmV (z : ℍ) : ℂ :=
  stateValue guilleraState z ^ 2

theorem cmU_tau163 : cmU tau163 = guilleraUAnalytic := rfl

theorem cmV_tau163 : cmV tau163 = guilleraVAnalytic := rfl

theorem cmU_tau163_eq_radical :
    cmU tau163 = (guilleraURadical : ℂ) := by
  rw [cmU_tau163]
  exact CM163EliminationCertificate.guilleraAnalytic_pair_eq_radicals.1

theorem cmV_tau163_eq_radical :
    cmV tau163 = guilleraVRadical := by
  rw [cmV_tau163]
  exact CM163EliminationCertificate.guilleraAnalytic_pair_eq_radicals.2

theorem cmU_mdifferentiable : MDiff cmU :=
  (rootValue_mdifferentiable guilleraState guilleraRoot).pow 2

theorem cmV_mdifferentiable : MDiff cmV :=
  (stateValue_mdifferentiable guilleraState).pow 2

theorem cmP41_zero (z : ℍ) :
    mvEval cmU cmV P41 z = 0 := by
  change p41Value (cmU z) (cmV z) = 0
  rw [CM163EliminationCertificate.p41Value_comm]
  exact p41Value_state_root guilleraState guilleraRoot z

theorem cmP41_function_zero : mvEval cmU cmV P41 = 0 := by
  ext z
  exact cmP41_zero z

theorem cmPartialX_eval :
    mvEval cmU cmV (MvPolynomial.pderiv 0 P41) tau163 =
      p41PartialXAtCM := by
  unfold p41PartialXAtCM p41PartialX mvEval
  rw [cmU_tau163_eq_radical, cmV_tau163_eq_radical]

theorem cmPartialY_eval :
    mvEval cmU cmV (MvPolynomial.pderiv 1 P41) tau163 =
      p41PartialYAtCM := by
  unfold p41PartialYAtCM p41PartialY mvEval
  rw [cmU_tau163_eq_radical, cmV_tau163_eq_radical]

theorem cmPartialXX_eval :
    mvEval cmU cmV
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P41)) tau163 =
      p41PartialXXAtCM := by
  unfold p41PartialXXAtCM p41PartialXX p41PartialX mvEval
  rw [cmU_tau163_eq_radical, cmV_tau163_eq_radical]

theorem cmPartialXY_eval :
    mvEval cmU cmV
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P41)) tau163 =
      p41PartialXYAtCM := by
  unfold p41PartialXYAtCM p41PartialXY p41PartialX mvEval
  rw [cmU_tau163_eq_radical, cmV_tau163_eq_radical]

theorem cmPartialYY_eval :
    mvEval cmU cmV
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P41)) tau163 =
      p41PartialYYAtCM := by
  unfold p41PartialYYAtCM p41PartialYY p41PartialY mvEval
  rw [cmU_tau163_eq_radical, cmV_tau163_eq_radical]

theorem cmP41_first_derivative_equation :
    p41PartialXAtCM * D cmU tau163 +
      p41PartialYAtCM * D cmV tau163 = 0 := by
  have hchain := (mvEval_mdifferentiable_and_D cmU cmV
    cmU_mdifferentiable cmV_mdifferentiable P41).2
  have hzero := congrArg D cmP41_function_zero
  have hDzero : D (0 : ℍ → ℂ) = 0 := by
    change D (fun _ : ℍ => (0 : ℂ)) = 0
    exact Derivative.normalizedDerivOfComplex_const 0
  rw [hDzero] at hzero
  rw [hchain] at hzero
  have h := congrFun hzero tau163
  rw [cmPartialX_eval, cmPartialY_eval] at h
  exact h

theorem cmV_first_derivative :
    D cmV tau163 = guilleraVPrime * D cmU tau163 := by
  apply mul_left_cancel₀ p41PartialYAtCM_ne_zero
  have hactual := cmP41_first_derivative_equation
  have himplicit := guilleraVPrime_implicit_equation
  ring_nf at hactual himplicit ⊢
  linear_combination hactual - D cmU tau163 * himplicit

theorem cmP41_second_derivative_equation :
    p41PartialXXAtCM * (D cmU tau163) ^ 2 +
        2 * p41PartialXYAtCM * D cmU tau163 * D cmV tau163 +
      p41PartialYYAtCM * (D cmV tau163) ^ 2 +
      p41PartialXAtCM * D (D cmU) tau163 +
      p41PartialYAtCM * D (D cmV) tau163 = 0 := by
  have hchain := mvEval_D2 cmU cmV cmU_mdifferentiable
    cmV_mdifferentiable P41
  have hzero := congrArg D (congrArg D cmP41_function_zero)
  have hDzero : D (0 : ℍ → ℂ) = 0 := by
    change D (fun _ : ℍ => (0 : ℂ)) = 0
    exact Derivative.normalizedDerivOfComplex_const 0
  rw [hDzero, hDzero] at hzero
  rw [hchain] at hzero
  have h := congrFun hzero tau163
  rw [cmPartialXX_eval, cmPartialXY_eval, cmPartialYY_eval,
    cmPartialX_eval, cmPartialY_eval] at h
  exact h

theorem cmV_second_derivative :
    D (D cmV) tau163 =
      guilleraVSecond * (D cmU tau163) ^ 2 +
        guilleraVPrime * D (D cmU) tau163 := by
  apply mul_left_cancel₀ p41PartialYAtCM_ne_zero
  have hactual := cmP41_second_derivative_equation
  rw [cmV_first_derivative] at hactual
  have hfirst := guilleraVPrime_implicit_equation
  have hsecond := guilleraVSecond_implicit_equation
  ring_nf at hactual hfirst hsecond ⊢
  linear_combination hactual -
    (D cmU tau163) ^ 2 * hsecond -
    D (D cmU) tau163 * hfirst

end CM163Certificate
