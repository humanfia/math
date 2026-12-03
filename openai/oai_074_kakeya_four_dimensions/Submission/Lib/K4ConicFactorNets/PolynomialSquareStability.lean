/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/PolynomialSquareStability.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.BinarySquareStability
import Submission.Lib.K4ConicFactorNets.PolynomialCoefficientNorms

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial

def polynomialBinaryCoefficients (p : Polynomial ℝ) : Fin 3 → ℝ :=
  ![p.coeff 2,p.coeff 1,p.coeff 0]

def polynomialBinaryDisc (p : Polynomial ℝ) : ℝ :=
  p.coeff 1^2-4*p.coeff 0*p.coeff 2

lemma eval_binaryCoefficients (p : Polynomial ℝ) (hp : p.natDegree ≤ 2) (x : ℝ) :
    p.eval x = binaryQuad (polynomialBinaryCoefficients p) x 1 := by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ, binaryQuad, polynomialBinaryCoefficients]
  ring

lemma eval_linear_coefficients (p : Polynomial ℝ) (hp : p.natDegree ≤ 1) (x : ℝ) :
    p.eval x = p.coeff 1*x+p.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 2 by omega)]
  simp [Finset.sum_range_succ]
  ring

lemma squareDifference_polynomial (s d t : Polynomial ℝ)
    (hs : s.natDegree ≤ 2) (hd : d.natDegree ≤ 2) (ht : t.natDegree ≤ 1) :
    s^2-d*t^2 = quarticPolynomial (squareDifferenceCoefficients
      (polynomialBinaryCoefficients s) (polynomialBinaryCoefficients d) (t.coeff 1) (t.coeff 0)) := by
  apply Polynomial.funext
  intro x
  rw [eval_sub, eval_pow, eval_mul, eval_pow, eval_quarticPolynomial,
    squareDifference_identity, eval_binaryCoefficients s hs, eval_binaryCoefficients d hd,
    eval_linear_coefficients t ht]
  simp

lemma linear_supNorm_sq_le (p : Polynomial ℝ) (hp : p.natDegree ≤ 1) :
    p.supNorm^2 ≤ p.coeff 0^2+p.coeff 1^2 := by
  obtain ⟨i, hi⟩ := p.exists_eq_supNorm
  by_cases hi1 : i ≤ 1
  · interval_cases i <;> rw [hi, Real.norm_eq_abs, sq_abs] <;>
      nlinarith only [sq_nonneg (p.coeff 0),sq_nonneg (p.coeff 1)]
  · have hz : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hi,hz,norm_zero]
    nlinarith only [sq_nonneg (p.coeff 0),sq_nonneg (p.coeff 1)]

/-- Fixed-power quantitative separation of a nonsingular quadratic from
rational squares, directly in the coefficient norm used by resultants. -/
theorem exists_polynomial_nonsquare_stability :
    ∃ C : ℝ, 0 < C ∧ ∀ (s d t : Polynomial ℝ) (A : ℝ),
      s.natDegree ≤ 2 → d.natDegree ≤ 2 → t.natDegree ≤ 1 →
      1 ≤ A → s.supNorm ≤ A → d.supNorm ≤ A → t.supNorm ≤ A →
      (polynomialBinaryDisc d)^2*t.supNorm^24 ≤ C*A^46*(s^2-d*t^2).supNorm := by
  obtain ⟨C,hC,hstable⟩ := exists_binary_square_stability
  refine ⟨C,hC,?_⟩
  intro s d t A hs hd ht hA hsA hdA htA
  let sc := polynomialBinaryCoefficients s
  let dc := polynomialBinaryCoefficients d
  have hsc (i : Fin 3) : |sc i| ≤ A := by
    fin_cases i <;> exact (coeff_abs_le_supNorm s _).trans hsA
  have hdc (i : Fin 3) : |dc i| ≤ A := by
    fin_cases i <;> exact (coeff_abs_le_supNorm d _).trans hdA
  have hf : ∀ i, |squareDifferenceCoefficients sc dc (t.coeff 1) (t.coeff 0) i| ≤
      (s^2-d*t^2).supNorm := by
    intro i
    have hh := coeff_abs_le_supNorm (s^2-d*t^2) (4-i.val)
    rw [squareDifference_polynomial s d t hs hd ht, coeff_quarticPolynomial] at hh
    rw [← squareDifference_polynomial s d t hs hd ht] at hh
    exact hh
  have hh := hstable sc dc (t.coeff 0) (t.coeff 1) A (s^2-d*t^2).supNorm hA
    (s^2-d*t^2).supNorm_nonneg hsc hdc ((coeff_abs_le_supNorm t _).trans htA)
    ((coeff_abs_le_supNorm t _).trans htA) hf
  have hdisc : binaryDisc dc = polynomialBinaryDisc d := by
    simp [dc,polynomialBinaryCoefficients,binaryDisc,polynomialBinaryDisc]
    ring
  rw [hdisc] at hh
  have hpow : t.supNorm^24 ≤ (t.coeff 0^2+t.coeff 1^2)^12 := by
    have hp := pow_le_pow_left₀ (sq_nonneg t.supNorm) (linear_supNorm_sq_le t ht) 12
    simpa only [← pow_mul] using hp
  exact (mul_le_mul_of_nonneg_left hpow (sq_nonneg (polynomialBinaryDisc d))).trans hh

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
