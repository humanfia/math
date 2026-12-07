import Submission.CM163ImplicitKernel

set_option warningAsError false

noncomputable section

open MvPolynomial

namespace CM163Certificate

open Degree41Analytic Degree41Certificate

local notation "u₀" => (guilleraURadical : ℂ)
local notation "v₀" => guilleraVRadical

def p41PartialXAtCM : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable u₀ v₀)
    p41PartialX

def p41PartialYAtCM : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable u₀ v₀)
    p41PartialY

def p41PartialXXAtCM : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable u₀ v₀)
    p41PartialXX

def p41PartialXYAtCM : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable u₀ v₀)
    p41PartialXY

def p41PartialYYAtCM : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable u₀ v₀)
    p41PartialYY

theorem p41PartialXAtCM_eq_reduced :
    p41PartialXAtCM = pairEval u₀ v₀ pXReduced := by
  rw [p41PartialXAtCM, eval_p41PartialX guilleraVRadical_cubic
    guilleraRadical_pair_relation, p41PartialXVec_eq_reduced]

theorem p41PartialYAtCM_eq_reduced :
    p41PartialYAtCM = pairEval u₀ v₀ pYReduced := by
  rw [p41PartialYAtCM, eval_p41PartialY guilleraVRadical_cubic
    guilleraRadical_pair_relation, p41PartialYVec_eq_reduced]

theorem p41PartialXXAtCM_eq_reduced :
    p41PartialXXAtCM = pairEval u₀ v₀ pXXReduced := by
  rw [p41PartialXXAtCM, eval_p41PartialXX guilleraVRadical_cubic
    guilleraRadical_pair_relation, p41PartialXXVec_eq_reduced]

theorem p41PartialXYAtCM_eq_reduced :
    p41PartialXYAtCM = pairEval u₀ v₀ pXYReduced := by
  rw [p41PartialXYAtCM, eval_p41PartialXY guilleraVRadical_cubic
    guilleraRadical_pair_relation, p41PartialXYVec_eq_reduced]

theorem p41PartialYYAtCM_eq_reduced :
    p41PartialYYAtCM = pairEval u₀ v₀ pYYReduced := by
  rw [p41PartialYYAtCM, eval_p41PartialYY guilleraVRadical_cubic
    guilleraRadical_pair_relation, p41PartialYYVec_eq_reduced]

theorem p41PartialYAtCM_ne_zero : p41PartialYAtCM ≠ 0 := by
  rw [p41PartialYAtCM_eq_reduced]
  intro hzero
  have h := congrArg (pairEval u₀ v₀) pY_inverse_kernel
  rw [pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_scale] at h
  simp only [pairEval_one] at h
  rw [hzero, zero_mul] at h
  norm_num [pYInverseDenominator] at h

def guilleraVPrime : ℂ :=
  pairFractionEval u₀ v₀ vPrimeNumerator vPrimeDenominator

def guilleraVSecond : ℂ :=
  pairFractionEval u₀ v₀ vSecondNumerator vSecondDenominator

theorem guilleraVPrime_implicit_equation :
    p41PartialXAtCM + p41PartialYAtCM * guilleraVPrime = 0 := by
  rw [p41PartialXAtCM_eq_reduced, p41PartialYAtCM_eq_reduced]
  have h := congrArg (pairEval u₀ v₀) vPrimeEquationVec_eq_zero
  simp only [vPrimeEquationVec, pairEval_add, pairEval_scale,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_zero] at h
  unfold guilleraVPrime pairFractionEval
  have hden : (vPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [vPrimeDenominator]
  field_simp [hden]
  ring_nf at h ⊢
  exact h

theorem guilleraVPrime_unique (dv : ℂ)
    (h : p41PartialXAtCM + p41PartialYAtCM * dv = 0) :
    dv = guilleraVPrime := by
  apply (mul_left_cancel₀ p41PartialYAtCM_ne_zero)
  linear_combination h - guilleraVPrime_implicit_equation

theorem guilleraVPrime_eq_neg_partial_ratio :
    guilleraVPrime = -p41PartialXAtCM / p41PartialYAtCM := by
  symm
  apply guilleraVPrime_unique
  field_simp [p41PartialYAtCM_ne_zero]
  ring

theorem guilleraVSecond_implicit_equation :
    p41PartialXXAtCM +
      2 * p41PartialXYAtCM * guilleraVPrime +
      p41PartialYYAtCM * guilleraVPrime ^ 2 +
      p41PartialYAtCM * guilleraVSecond = 0 := by
  rw [p41PartialXXAtCM_eq_reduced, p41PartialXYAtCM_eq_reduced,
    p41PartialYYAtCM_eq_reduced, p41PartialYAtCM_eq_reduced]
  have h := congrArg (pairEval u₀ v₀) vSecondEquationVec_eq_zero
  simp only [vSecondEquationVec, pairEval_add, pairEval_scale,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_zero] at h
  unfold guilleraVPrime guilleraVSecond pairFractionEval
  have hdv : (vPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [vPrimeDenominator]
  have hddv : (vSecondDenominator : ℂ) ≠ 0 := by
    norm_num [vSecondDenominator]
  field_simp [hdv, hddv]
  push_cast at h ⊢
  ring_nf at h ⊢
  exact h

theorem guilleraVSecond_unique (ddv : ℂ)
    (h : p41PartialXXAtCM +
      2 * p41PartialXYAtCM * guilleraVPrime +
      p41PartialYYAtCM * guilleraVPrime ^ 2 +
      p41PartialYAtCM * ddv = 0) :
    ddv = guilleraVSecond := by
  apply (mul_left_cancel₀ p41PartialYAtCM_ne_zero)
  linear_combination h - guilleraVSecond_implicit_equation

end CM163Certificate
