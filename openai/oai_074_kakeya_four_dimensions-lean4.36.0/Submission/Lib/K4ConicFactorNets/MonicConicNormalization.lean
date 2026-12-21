/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/MonicConicNormalization.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.ConicResultantSeparation
import Submission.Lib.K4CubicTests.ConicMatrix

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial Matrix
open Submission.Lib.K4CubicTests

def monicConicB (Q : Matrix (Fin 3) (Fin 3) ℝ) : Polynomial ℝ :=
  C (2*Q 0 2/Q 2 2)+C (2*Q 1 2/Q 2 2)*X

def monicConicC (Q : Matrix (Fin 3) (Fin 3) ℝ) : Polynomial ℝ :=
  C (Q 0 0/Q 2 2)+C (2*Q 0 1/Q 2 2)*X+C (Q 1 1/Q 2 2)*X^2

lemma monicConicB_degree (Q : Matrix (Fin 3) (Fin 3) ℝ) : (monicConicB Q).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

lemma monicConicC_degree (Q : Matrix (Fin 3) (Fin 3) ℝ) : (monicConicC Q).natDegree ≤ 2 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  · exact (natDegree_C_mul_le _ _).trans (by simp)

/-- The normalized graph equation is exactly the original conic equation. -/
lemma monic_conic_equation (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsSymm)
    (h22 : Q 2 2 ≠ 0) (x y : ℝ) :
    y^2+(monicConicB Q).eval x*y+(monicConicC Q).eval x =
      MvPolynomial.eval ![1,x,y] (matrixQuadratic Q)/Q 2 2 := by
  have h10 := hQ.apply 0 1
  have h20 := hQ.apply 0 2
  have h21 := hQ.apply 1 2
  simp [monicConicB,monicConicC,eval_matrixQuadratic,Fin.sum_univ_succ,h10,h20,h21]
  field_simp
  ring

/-- Entry and pivot bounds give the actual coefficient norms needed by
the global conic net; normalization costs only the displayed ratio. -/
theorem monic_conic_norms (Q : Matrix (Fin 3) (Fin 3) ℝ) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hpivot : r ≤ |Q 2 2|)
    (hQ : ∀ i j, |Q i j| ≤ R) :
    (monicConicB Q).supNorm ≤ 2*R/r ∧ (monicConicC Q).supNorm ≤ 2*R/r := by
  have hquot (i j : Fin 3) : |Q i j/Q 2 2| ≤ R/r := by
    rw [abs_div]
    gcongr
    exact hQ i j
  have hquot2 (i j : Fin 3) : |2*Q i j/Q 2 2| ≤ 2*R/r := by
    calc
      _ = 2*|Q i j/Q 2 2| := by rw [mul_div_assoc,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2*(R/r) := mul_le_mul_of_nonneg_left (hquot i j) (by norm_num)
      _ = _ := by ring
  have hquot' (i j : Fin 3) : |Q i j/Q 2 2| ≤ 2*R/r := by
    have hn : 0 ≤ R/r := div_nonneg hR hr.le
    exact (hquot i j).trans (by calc
      _ ≤ 2*(R/r) := by linarith only [hn]
      _ = _ := by ring)
  constructor
  · apply supNorm_le_of_coeff_bound
    intro n
    by_cases hn : n ≤ 1
    · interval_cases n
      · simpa [monicConicB,coeff_C_mul,coeff_X_pow] using hquot2 0 2
      · simpa [monicConicB,coeff_C_mul,coeff_X_pow] using hquot2 1 2
    · rw [coeff_eq_zero_of_natDegree_lt ((monicConicB_degree Q).trans_lt (by omega)),abs_zero]
      positivity
  · apply supNorm_le_of_coeff_bound
    intro n
    by_cases hn : n ≤ 2
    · interval_cases n
      · simpa [monicConicC,coeff_C_mul,coeff_X_pow] using hquot' 0 0
      · simpa [monicConicC,coeff_C_mul,coeff_X_pow] using hquot2 0 1
      · simpa [monicConicC,coeff_C_mul,coeff_X_pow] using hquot' 1 1
    · rw [coeff_eq_zero_of_natDegree_lt ((monicConicC_degree Q).trans_lt (by omega)),abs_zero]
      positivity

/-- The binary discriminant of the monic conic is exactly its ternary
matrix determinant, with the actual pivot normalization charged cubically. -/
theorem monic_conic_discriminant (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsSymm)
    (h22 : Q 2 2 ≠ 0) :
    polynomialBinaryDisc (conicDiscriminant (monicConicB Q) (monicConicC Q)) =
      -64*Q.det/(Q 2 2)^3 := by
  have h10 := hQ.apply 0 1
  have h20 := hQ.apply 0 2
  have h21 := hQ.apply 1 2
  rw [Matrix.det_fin_three]
  simp [polynomialBinaryDisc,conicDiscriminant,monicConicB,monicConicC,pow_two,
    Polynomial.coeff_mul,Polynomial.coeff_X,Finset.Nat.antidiagonal_succ,
    h10,h20,h21]
  field_simp
  ring


/-- The genuine determinant floor survives normalization at the displayed
fixed-power cost, with no discriminant lower bound inserted separately. -/
theorem monic_conic_discriminant_floor (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsSymm)
    (h22 : Q 2 2 ≠ 0) {R delta : ℝ} (_hR : 0 < R) (hdelta : 0 ≤ delta)
    (hdet : delta ≤ |Q.det|) (hpivot : |Q 2 2| ≤ R) :
    64*delta/R^3 ≤ |polynomialBinaryDisc (conicDiscriminant (monicConicB Q) (monicConicC Q))| := by
  have hden0 : 0 < |Q 2 2|^3 := pow_pos (abs_pos.mpr h22) _
  have hden : |Q 2 2|^3 ≤ R^3 := pow_le_pow_left₀ (abs_nonneg _) hpivot 3
  calc
    _ ≤ 64*delta/(|Q 2 2|^3) := div_le_div_of_nonneg_left (by positivity) hden0 hden
    _ ≤ 64*|Q.det|/(|Q 2 2|^3) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdet (by norm_num)) hden0.le
    _ = _ := by rw [monic_conic_discriminant Q hQ h22,abs_div,abs_mul,abs_pow]; norm_num


end

end Submission.Lib.K4ConicFactorNets.ConicFactors
