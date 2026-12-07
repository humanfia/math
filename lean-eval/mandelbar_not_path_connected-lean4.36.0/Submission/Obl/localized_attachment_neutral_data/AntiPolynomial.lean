import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.CubicJet
import Submission.Obl.localized_attachment_neutral_data.PolynomialSecant

/-! Polynomial families representing antiholomorphic iterates and their Taylor coefficients. -/

open Function Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.localized_attachment_neutral_data

noncomputable def antiIteratePolynomial (c : ℂ) : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => (antiIteratePolynomial c n).map (starRingEnd ℂ) ^ 2 + C c

lemma eval_conjugate_polynomial (p : ℂ[X]) (w : ℂ) :
    (p.map (starRingEnd ℂ)).eval w = conj (p.eval (conj w)) := by
  simpa only [Complex.conj_conj] using p.eval_map_apply (starRingEnd ℂ) (conj w)

lemma antiIteratePolynomial_eval (c : ℂ) (n : ℕ) (w : ℂ) :
    (antiIteratePolynomial c n).eval w = (holoJet c n w).v := by
  induction n generalizing w with
  | zero => simp [antiIteratePolynomial, holoJet, jet]
  | succ n ih =>
      simp only [antiIteratePolynomial, eval_add, eval_pow, eval_C,
        eval_conjugate_polynomial, ih, holoJet_succ]

lemma antiIteratePolynomial_derivative (c : ℂ) (n : ℕ) (w : ℂ) :
    (antiIteratePolynomial c n).derivative.eval w = (holoJet c n w).a := by
  have hf : (antiIteratePolynomial c n).eval = fun x => (holoJet c n x).v :=
    funext (antiIteratePolynomial_eval c n)
  rw [← Polynomial.deriv, hf]
  exact (holoJet_hasDerivAt c n w).1.deriv

lemma antiIteratePolynomial_second_derivative (c : ℂ) (n : ℕ) (w : ℂ) :
    (antiIteratePolynomial c n).derivative.derivative.eval w = 2 * (holoJet c n w).b := by
  have hf : (antiIteratePolynomial c n).derivative.eval = fun x => (holoJet c n x).a :=
    funext (antiIteratePolynomial_derivative c n)
  rw [← Polynomial.deriv, hf]
  exact (holoJet_hasDerivAt c n w).2.deriv

lemma antiIteratePolynomial_third_derivative (c : ℂ) (n : ℕ) (w : ℂ) :
    (antiIteratePolynomial c n).derivative.derivative.derivative.eval w =
      6 * cubicJet c ((conj : ℂ → ℂ)^[n] w) n := by
  have hf : (antiIteratePolynomial c n).derivative.derivative.eval =
      fun x => 2 * (holoJet c n x).b := funext (antiIteratePolynomial_second_derivative c n)
  rw [← Polynomial.deriv, hf]
  convert ((holoJet_quadratic_hasDerivAt c n w).const_mul 2).deriv using 1 <;> ring

lemma polynomial_second_derivative_taylor (p : ℂ[X]) (w : ℂ) :
    p.derivative.derivative.eval w = 2 * (taylor w p).coeff 2 := by
  have h := taylor_derivative_coeff p w 1
  rw [taylor_coeff_one] at h
  norm_num at h ⊢
  exact h

lemma polynomial_third_derivative_taylor (p : ℂ[X]) (w : ℂ) :
    p.derivative.derivative.derivative.eval w = 6 * (taylor w p).coeff 3 := by
  rw [polynomial_second_derivative_taylor, taylor_derivative_coeff]
  norm_num
  ring

lemma antiIteratePolynomial_taylor_two (c : ℂ) (n : ℕ) (w : ℂ) :
    (taylor w (antiIteratePolynomial c n)).coeff 2 = (holoJet c n w).b := by
  have h1 := polynomial_second_derivative_taylor (antiIteratePolynomial c n) w
  rw [antiIteratePolynomial_second_derivative] at h1
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1.symm

lemma antiIteratePolynomial_taylor_three (c : ℂ) (n : ℕ) (w : ℂ) :
    (taylor w (antiIteratePolynomial c n)).coeff 3 =
      cubicJet c ((conj : ℂ → ℂ)^[n] w) n := by
  have h1 := polynomial_third_derivative_taylor (antiIteratePolynomial c n) w
  rw [antiIteratePolynomial_third_derivative] at h1
  exact mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) h1.symm

lemma antiIteratePolynomial_natDegree_le (c : ℂ) (n : ℕ) :
    (antiIteratePolynomial c n).natDegree ≤ 2 ^ n := by
  induction n with
  | zero => simp [antiIteratePolynomial]
  | succ n ih =>
      apply (natDegree_add_le _ _).trans
      apply max_le
      · rw [natDegree_pow]
        have h := (natDegree_map_le (p := antiIteratePolynomial c n) (f := starRingEnd ℂ)).trans ih
        simpa [pow_succ, mul_comm] using Nat.mul_le_mul_left 2 h
      · simp

lemma continuous_coeff_polynomial_product {A : Type*} [TopologicalSpace A]
    (P Q : A → ℂ[X]) (hP : ∀ k, Continuous (fun a => (P a).coeff k))
    (hQ : ∀ k, Continuous (fun a => (Q a).coeff k)) (k : ℕ) :
    Continuous (fun a => (P a * Q a).coeff k) := by
  simp only [coeff_mul]
  exact continuous_finsetSum _ (fun ij _ => (hP ij.1).mul (hQ ij.2))

lemma continuous_antiIteratePolynomial_coeff (n k : ℕ) :
    Continuous (fun c : ℂ => (antiIteratePolynomial c n).coeff k) := by
  induction n generalizing k with
  | zero => simp [antiIteratePolynomial]; fun_prop
  | succ n ih =>
      have hmap : ∀ j, Continuous (fun c : ℂ =>
          ((antiIteratePolynomial c n).map (starRingEnd ℂ)).coeff j) := by
        intro j
        simp only [coeff_map]
        exact Complex.continuous_conj.comp (ih j)
      have hprod := continuous_coeff_polynomial_product
        (fun c => (antiIteratePolynomial c n).map (starRingEnd ℂ))
        (fun c => (antiIteratePolynomial c n).map (starRingEnd ℂ)) hmap hmap k
      simp only [antiIteratePolynomial, pow_two, coeff_add]
      exact hprod.add (by simp only [coeff_C]; split_ifs <;> fun_prop)

noncomputable def holomorphicFive (c : ℂ) : ℂ[X] :=
  (antiIteratePolynomial c 5).map (starRingEnd ℂ)

lemma holomorphicFive_eval (c w : ℂ) :
    (holomorphicFive c).eval w = conj ((Tantibar c)^[5] w) := by
  rw [holomorphicFive, eval_conjugate_polynomial, antiIteratePolynomial_eval]
  simp [holoJet, Function.iterate_succ_apply]

lemma continuous_holomorphicFive_coeff (k : ℕ) :
    Continuous (fun c => (holomorphicFive c).coeff k) := by
  simp only [holomorphicFive, coeff_map]
  exact Complex.continuous_conj.comp (continuous_antiIteratePolynomial_coeff 5 k)

lemma holomorphicFive_degree_lt (c : ℂ) : (holomorphicFive c).natDegree < 33 :=
  lt_of_le_of_lt (natDegree_map_le.trans (antiIteratePolynomial_natDegree_le c 5)) (by norm_num)

lemma conjugate_polynomial_taylor_coeff (p : ℂ[X]) (w : ℂ) (n : ℕ) :
    (taylor w (p.map (starRingEnd ℂ))).coeff n = conj ((taylor (conj w) p).coeff n) := by
  have h := Polynomial.map_taylor p (conj w) (starRingEnd ℂ)
  simp only [Complex.conj_conj] at h
  rw [← h, coeff_map]

lemma holomorphicFive_derivative (c w : ℂ) :
    (holomorphicFive c).derivative.eval w = conj (jet c w 5).a := by
  rw [← taylor_coeff_one, holomorphicFive, conjugate_polynomial_taylor_coeff,
    taylor_coeff_one, antiIteratePolynomial_derivative]
  simp [holoJet, Function.iterate_succ_apply]

lemma holomorphicFive_taylor_two (c w : ℂ) :
    (taylor w (holomorphicFive c)).coeff 2 = conj (jet c w 5).b := by
  rw [holomorphicFive, conjugate_polynomial_taylor_coeff, antiIteratePolynomial_taylor_two]
  simp [holoJet, Function.iterate_succ_apply]

lemma holomorphicFive_taylor_three (c w : ℂ) :
    (taylor w (holomorphicFive c)).coeff 3 = conj (cubicJet c w 5) := by
  rw [holomorphicFive, conjugate_polynomial_taylor_coeff, antiIteratePolynomial_taylor_three]
  simp [Function.iterate_succ_apply]

end Submission.Obl.localized_attachment_neutral_data
