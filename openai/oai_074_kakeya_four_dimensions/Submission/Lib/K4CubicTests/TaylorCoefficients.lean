/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Submission.Lib.K4CubicTests.PolynomialTaylor

open MvPolynomial

namespace Submission.Lib.K4CubicTests

/-- Taking the quadratic Taylor polynomial at zero preserves coefficient
control, up to a dimension-only factor. -/
theorem polynomialQuadraticTaylor_zero_coeff_abs_le {ι : Type*} [Fintype ι]
    (F : MvPolynomial ι ℝ) (M : ℝ) (hM : 0 ≤ M) (hcoeff : ∀ m, |F.coeff m| ≤ M)
    (m : ι →₀ ℕ) :
    |(polynomialQuadraticTaylor F (fun _ => 0)).coeff m| ≤
      (1 + (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) * M := by
  classical
  have hev (P : MvPolynomial ι ℝ) : MvPolynomial.eval (fun _ => 0) P = P.coeff 0 := by
    rw [eval_zero']; rfl
  have hfirst (i : ι) : |MvPolynomial.eval (fun _ => 0) (pderiv i F)| ≤ M := by
    simpa only [hev, coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] using
      hcoeff (Finsupp.single i 1)
  have hsecond (i j : ι) :
      |MvPolynomial.eval (fun _ => 0) (pderiv i (pderiv j F))| ≤ 2 * M := by
    rw [hev, coeff_pderiv, coeff_pderiv]
    simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one]
    have hfac : |((Finsupp.single i 1 : ι →₀ ℕ) j : ℝ) + 1| ≤ 2 := by
      by_cases hji : j = i
      · subst j; norm_num
      · simp [hji]
    rw [abs_mul]
    exact (mul_le_mul (hcoeff _) hfac (abs_nonneg _) hM).trans_eq (mul_comm _ _)
  have hc : |(C (MvPolynomial.eval (fun _ => 0) F) : MvPolynomial ι ℝ).coeff m| ≤ M := by
    rw [coeff_C]
    split_ifs
    · rw [hev]; exact hcoeff 0
    · simpa using hM
  have hl (i : ι) : |(C (MvPolynomial.eval (fun _ => 0) (pderiv i F)) * X i).coeff m| ≤ M := by
    rw [C_mul_X_eq_monomial, coeff_monomial]
    split_ifs
    · exact hfirst i
    · simpa using hM
  have hq (i j : ι) :
      |(C (MvPolynomial.eval (fun _ => 0) (pderiv i (pderiv j F))) * X i * X j).coeff m| ≤ 2 * M := by
    rw [C_mul_X_eq_monomial, X, monomial_mul_monomial, mul_one, coeff_monomial]
    split_ifs
    · exact hsecond i j
    · simp; positivity
  have hls : |(∑ i : ι, C (MvPolynomial.eval (fun _ => 0) (pderiv i F)) * X i).coeff m| ≤
      (Fintype.card ι : ℝ) * M := by
    rw [coeff_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hl i).trans_eq (by simp))
  have hqs : |(∑ i : ι, ∑ j : ι,
      C (MvPolynomial.eval (fun _ => 0) (pderiv i (pderiv j F))) * X i * X j).coeff m| ≤
      (Fintype.card ι : ℝ) ^ 2 * (2 * M) := by
    simp only [coeff_sum]
    let q (i j : ι) : ℝ :=
      (C (MvPolynomial.eval (fun _ => 0) (pderiv i (pderiv j F))) * X i * X j).coeff m
    change |∑ i : ι, ∑ j : ι, q i j| ≤ _
    have hrow (i : ι) : |∑ j : ι, q i j| ≤ (Fintype.card ι : ℝ) * (2 * M) := by
      calc
        _ ≤ ∑ j : ι, |q i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, 2 * M := Finset.sum_le_sum fun j _ => hq i j
        _ = _ := by simp
    calc
      _ ≤ ∑ i : ι, |∑ j : ι, q i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * (2 * M) := Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by simp [pow_two, mul_assoc]
  unfold polynomialQuadraticTaylor
  simp only [AddMonoidAlgebra.coeff_add]
  calc
    _ ≤ |(C (MvPolynomial.eval (fun _ => 0) F) : MvPolynomial ι ℝ).coeff m| +
      |(∑ i : ι, C (MvPolynomial.eval (fun _ => 0) (pderiv i F)) * X i).coeff m| +
      (1 / 2 : ℝ) * |(∑ i : ι, ∑ j : ι,
        C (MvPolynomial.eval (fun _ => 0) (pderiv i (pderiv j F))) * X i * X j).coeff m| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [coeff_C_mul, abs_mul]; norm_num))
    _ ≤ M + (Fintype.card ι : ℝ) * M + (1 / 2 : ℝ) * ((Fintype.card ι : ℝ) ^ 2 * (2 * M)) :=
      add_le_add (add_le_add hc hls) (mul_le_mul_of_nonneg_left hqs (by norm_num))
    _ = _ := by ring

end Submission.Lib.K4CubicTests
