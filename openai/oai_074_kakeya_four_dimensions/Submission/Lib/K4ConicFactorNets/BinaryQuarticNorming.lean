/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/BinaryQuarticNorming.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.BinaryQuadraticRotation
import Submission.Lib.K4PolynomialNorming.PolynomialRemezCoefficients

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial Set MeasureTheory

def quarticForm (f : Fin 5 → ℝ) (x y : ℝ) : ℝ := ∑ i, f i*x^(4-i.val)*y^i.val

def quarticPolynomial (f : Fin 5 → ℝ) : Polynomial ℝ :=
  ∑ i, C (f i)*X^(4-i.val)

lemma eval_quarticPolynomial (f : Fin 5 → ℝ) (x : ℝ) :
    (quarticPolynomial f).eval x = quarticForm f x 1 := by
  simp [quarticPolynomial, quarticForm, Fin.sum_univ_succ]

lemma natDegree_quarticPolynomial (f : Fin 5 → ℝ) :
    (quarticPolynomial f).natDegree ≤ 4 := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simp)

lemma coeff_quarticPolynomial (f : Fin 5 → ℝ) (i : Fin 5) :
    (quarticPolynomial f).coeff (4-i.val) = f i := by
  fin_cases i <;> simp [quarticPolynomial, Fin.sum_univ_succ, coeff_C_mul, coeff_X_pow]

lemma quarticForm_abs_le (f : Fin 5 → ℝ) {R eps : ℝ} (hR : 0 ≤ R) (heps : 0 ≤ eps)
    (hf : ∀ i, |f i| ≤ eps) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |quarticForm f x y| ≤ 5*eps*R^4 := by
  have hb (i : Fin 5) : |f i*x^(4-i.val)*y^i.val| ≤ eps*R^4 := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    calc
      _ ≤ eps*R^(4-i.val)*R^i.val := by gcongr; exact hf i
      _ = eps*R^4 := by rw [mul_assoc, ← pow_add]; congr 2; omega
  calc
    _ ≤ ∑ i : Fin 5, |f i*x^(4-i.val)*y^i.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 5, eps*R^4 := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp; ring

/-- Coefficients of `S²-D T²`, all in homogeneous binary coordinates. -/
def squareDifferenceCoefficients (s d : Fin 3 → ℝ) (v r : ℝ) : Fin 5 → ℝ :=
  ![s 0^2-d 0*v^2,
    2*s 0*s 1-d 1*v^2-2*d 0*v*r,
    s 1^2+2*s 0*s 2-d 2*v^2-2*d 1*v*r-d 0*r^2,
    2*s 1*s 2-d 1*r^2-2*d 2*v*r,
    s 2^2-d 2*r^2]

lemma squareDifference_identity (s d : Fin 3 → ℝ) (v r x y : ℝ) :
    quarticForm (squareDifferenceCoefficients s d v r) x y =
      (binaryQuad s x y)^2-binaryQuad d x y*(v*x+r*y)^2 := by
  simp [quarticForm, squareDifferenceCoefficients, binaryQuad, Fin.sum_univ_succ]
  ring

lemma binaryQuad_smul (s : Fin 3 → ℝ) (k x y : ℝ) :
    binaryQuad (k • s) x y = k*binaryQuad s x y := by
  simp [binaryQuad, smul_eq_mul]
  ring

lemma squareDifference_rotate (s d : Fin 3 → ℝ) (r v x y : ℝ) :
    quarticForm (squareDifferenceCoefficients (rotateBinary s r v)
      ((r^2+v^2)^2 • rotateBinary d r v) 0 1) x y =
      quarticForm (squareDifferenceCoefficients s d v r) (r*x+v*y) (-v*x+r*y) := by
  rw [squareDifference_identity, squareDifference_identity, binaryQuad_smul,
    binaryQuad_rotate, binaryQuad_rotate]
  ring

/-- The same bounded rotation controls all quartic errors by a degree-only
constant, with no division by a linear-factor coefficient. -/
theorem squareDifference_rotate_bound (s d : Fin 3 → ℝ) (r v A eps : ℝ)
    (hA : 0 ≤ A) (heps : 0 ≤ eps) (hr : |r| ≤ A) (hv : |v| ≤ A)
    (hf : ∀ i, |squareDifferenceCoefficients s d v r i| ≤ eps) :
    ∀ i, |squareDifferenceCoefficients (rotateBinary s r v)
      ((r^2+v^2)^2 • rotateBinary d r v) 0 1 i| ≤ (21 : ℝ)^4*80*eps*A^4 := by
  let g := squareDifferenceCoefficients (rotateBinary s r v)
    ((r^2+v^2)^2 • rotateBinary d r v) 0 1
  have hsmall (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      |(quarticPolynomial g).eval x| ≤ 80*eps*A^4 := by
    have hxabs : |x| ≤ 1 := abs_le.mpr hx
    have hX : |r*x+v*1| ≤ 2*A := by
      calc
        _ ≤ |r| * |x| + |v| := by simpa only [abs_mul, mul_one] using abs_add_le (r*x) (v*1)
        _ ≤ A*1+A := by gcongr
        _ = _ := by ring
    have hY : |(-v)*x+r*1| ≤ 2*A := by
      calc
        _ ≤ |v| * |x| + |r| := by simpa only [abs_mul, abs_neg, mul_one] using abs_add_le (-v*x) (r*1)
        _ ≤ A*1+A := by gcongr
        _ = _ := by ring
    rw [eval_quarticPolynomial]
    change |quarticForm (squareDifferenceCoefficients (rotateBinary s r v)
      ((r^2+v^2)^2 • rotateBinary d r v) 0 1) x 1| ≤ _
    rw [squareDifference_rotate]
    exact (quarticForm_abs_le _ (by positivity) heps hf hX hY).trans_eq (by ring)
  intro i
  have hb := Submission.Lib.K4PolynomialNorming.real_polynomial_coeff_le_of_small_values
    (quarticPolynomial g) 4 (natDegree_quarticPolynomial g) (Icc (-1 : ℝ) 1)
    2 1 (80*eps*A^4) (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (fun x hx => abs_le.mpr hx) hsmall (4-i.val)
  rw [coeff_quarticPolynomial] at hb
  convert hb using 1 <;> norm_num <;> ring

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
