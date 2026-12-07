import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.PolynomialCoefficientIntervals
import Submission.Obl.localized_attachment_neutral_data.PolynomialNeutralBounds
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics

-- v4.36 port: noncomputable section
noncomputable section


open Polynomial Function
open scoped BigOperators ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.localized_attachment_neutral_data
namespace ExactIntervals

def coefficientVariation (U : List ℤ) : ℚ :=
  ∑ j ∈ Finset.range 33,
    (if j = 0 then 0 else (U.getD (j + 2) 0 : ℚ) / 1000 * ((j : ℚ) + 2) * ((j : ℚ) + 1)) *
      (3 / 40 : ℚ) ^ j

def coefficientThird (U : List ℤ) : ℚ :=
  ∑ j ∈ Finset.range 33,
    (U.getD (j + 3) 0 : ℚ) / 1000 * ((j : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1) *
      (3 / 40 : ℚ) ^ j

structure CoefficientCertificate where
  boxes : List (List Rectangle)
  upper : List ℤ
  lower : ℤ

def CoefficientCertificate.stage (D : CoefficientCertificate) : ℕ → List Rectangle
  | 0 => [.int 0, .int 1]
  | n + 1 => D.boxes.getD n []

def CoefficientCertificate.check (D : CoefficientCertificate) (C : Rectangle) : Bool :=
  (List.range 5).all (fun n => 2 ^ (n + 1) < (D.stage (n + 1)).length &&
    polynomialCoefficientStepCheck C (D.stage n) (D.stage (n + 1))) &&
  (List.range 36).all (fun j =>
    ((D.stage 5).getD j (.int 0)).normUpperCheck (D.upper.getD j 0)) &&
  ((D.stage 5).getD 2 (.int 0)).normLowerCheck D.lower &&
  coefficientVariation D.upper ≤ 2 * (D.lower : ℚ) / 1000 - 22 &&
  coefficientThird D.upper ≤ 342

lemma CoefficientCertificate.encloses {D : CoefficientCertificate} {C : Rectangle} {c : ℂ}
    (hc : C.Mem c) (hD : D.check C = true) :
    CoefficientsEnclosed (D.stage 5) (antiIteratePolynomial c 5) := by
  have hstages : (List.range 5).all (fun n => 2 ^ (n + 1) < (D.stage (n + 1)).length &&
      polynomialCoefficientStepCheck C (D.stage n) (D.stage (n + 1))) = true := by
    simp only [CoefficientCertificate.check, Bool.and_eq_true] at hD
    exact hD.1.1.1.1
  have hi : ∀ n : ℕ, n ≤ 5 → CoefficientsEnclosed (D.stage n) (antiIteratePolynomial c n) := by
    intro n hn
    induction n with
    | zero => exact initial_coefficients_enclosed c
    | succ n ih =>
      have hh := List.all_eq_true.mp hstages n (List.mem_range.mpr (show n < 5 by omega))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact polynomialCoefficientStepCheck_sound hc (ih (by omega)) hh.1 hh.2
  exact hi 5 le_rfl

lemma polynomial_neutral_two_cycle_of_coefficient_bounds {P : ℂ[X]} {U : List ℤ} {L : ℤ}
    {p q : ℂ} (hdeg : P.natDegree < 33)
    (hcoeff : ∀ j < 36, ‖P.coeff j‖ ≤ (U.getD j 0 : ℝ) / 1000)
    (hlower : (L : ℝ) / 1000 ≤ ‖P.coeff 2‖)
    (hvar : coefficientVariation U ≤ 2 * (L : ℚ) / 1000 - 22)
    (hthird : coefficientThird U ≤ 342)
    (hp : ‖p‖ ≤ 3 / 40) (hq : ‖q‖ ≤ 3 / 40)
    (hPp : P.eval p = conj q) (hPq : P.eval q = conj p)
    (hneutral : P.derivative.eval p * conj (P.derivative.eval q) = 1) : p = q := by
  have hV : ∀ z : ℂ, ‖z‖ ≤ 3 / 40 →
      ‖P.derivative.derivative.eval z - P.derivative.derivative.eval 0‖ ≤
        2 * (L : ℝ) / 1000 - 22 := by
    intro z hz
    have hh := polynomial_second_variation_le_coeff_majorant hdeg (by norm_num) hz
      (fun j hj => hcoeff j (by omega))
    refine hh.trans ?_
    have hv := (Rat.cast_le (K := ℝ)).mpr hvar
    push_cast [coefficientVariation] at hv
    simp only [apply_ite] at hv
    push_cast at hv
    exact hv
  have hM : ∀ z : ℂ, ‖z‖ ≤ 3 / 40 → ‖P.derivative.derivative.derivative.eval z‖ ≤ 342 := by
    intro z hz
    have hh := polynomial_third_norm_le_coeff_majorant hdeg (by norm_num) hz hcoeff
    refine hh.trans ?_
    have ht := (Rat.cast_le (K := ℝ)).mpr hthird
    push_cast [coefficientThird] at ht
    exact ht
  have hzero : P.derivative.derivative.eval 0 = 2 * P.coeff 2 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative]
    norm_num
    ring
  apply polynomial_neutral_two_cycle_eq_of_derivative_bounds
    (A := P.derivative.derivative.eval 0) (m := 22) (V := 2 * (L : ℝ) / 1000 - 22)
    (M := 342) hp hq (by norm_num) (by norm_num) hPp hPq hneutral ?_ hV hM (by norm_num)
  rw [hzero, norm_mul, Complex.norm_ofNat]
  linarith

/-- All numerical input is a finite integer/rational certificate. -/
theorem CoefficientCertificate.neutral_two_cycle_eq {D : CoefficientCertificate}
    {C : Rectangle} {c p q : ℂ} (hc : C.Mem c) (hD : D.check C = true)
    (hp : ‖p‖ ≤ 3 / 40) (hq : ‖q‖ ≤ 3 / 40)
    (hpq : (Tantibar c)^[5] p = q) (hqp : (Tantibar c)^[5] q = p)
    (hd : deriv ((Tantibar c)^[10]) p = 1) : p = q := by
  have hB := D.encloses hc hD
  simp only [CoefficientCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at hD
  have hcoeff : ∀ j < 36, ‖(holomorphicFive c).coeff j‖ ≤ (D.upper.getD j 0 : ℝ) / 1000 := by
    intro j hj
    rw [holomorphicFive, coeff_map, Complex.norm_conj]
    exact Rectangle.norm_le_of_normUpperCheck (hB j)
      (List.all_eq_true.mp hD.1.1.1.2 j (List.mem_range.mpr hj))
  have hlower : (D.lower : ℝ) / 1000 ≤ ‖(holomorphicFive c).coeff 2‖ := by
    rw [holomorphicFive, coeff_map, Complex.norm_conj]
    exact Rectangle.le_norm_of_normLowerCheck (hB 2) hD.1.1.2
  have hneutral : (holomorphicFive c).derivative.eval p *
      conj ((holomorphicFive c).derivative.eval q) = 1 := by
    rw [deriv_ten, show (10 : ℕ) = 5 + 5 by rfl, jet_slope_add, jet_value, hpq] at hd
    simpa only [holomorphicFive_derivative, Function.iterate_succ_apply,
      Function.iterate_zero_apply, Complex.conj_conj, mul_comm] using hd
  exact polynomial_neutral_two_cycle_of_coefficient_bounds (holomorphicFive_degree_lt c)
    hcoeff hlower hD.1.2 hD.2 hp hq
    (by rw [holomorphicFive_eval, hpq]) (by rw [holomorphicFive_eval, hqp]) hneutral

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
