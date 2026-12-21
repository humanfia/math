/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Submission.Lib.K4CubicTests.BinaryCubicConditioning
import Submission.Lib.K4CubicTests.PolynomialTaylor

open MvPolynomial

namespace Submission.Lib.K4CubicTests

-- The same original coefficient argument as Root.ConicHigherKernels,
-- adapted here to the binary variables of the scalar model.
private theorem binary_pderiv_comm (F : MvPolynomial (Fin 2) ℝ) (i j : Fin 2) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  by_cases hij : i = j
  · subst j
    rfl
  ext m
  simp [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, hij, Ne.symm hij,
    add_assoc, add_comm, add_left_comm] <;> ring

private noncomputable def displayedBinaryCubic (a : Fin 4 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (a 0) * X 0 ^ 3 + C (a 1) * X 0 ^ 2 * X 1 +
    C (a 2) * X 0 * X 1 ^ 2 + C (a 3) * X 1 ^ 3

private theorem displayedBinaryCubic_isHomogeneous (a : Fin 4 → ℝ) :
    (displayedBinaryCubic a).IsHomogeneous 3 := by
  exact (((((isHomogeneous_X ℝ 0).pow 3).C_mul _).add
    ((((isHomogeneous_X ℝ 0).pow 2).C_mul _).mul (isHomogeneous_X ℝ 1))).add
    (((isHomogeneous_X ℝ 0).C_mul _).mul ((isHomogeneous_X ℝ 1).pow 2))).add
    (((isHomogeneous_X ℝ 1).pow 3).C_mul _)

private noncomputable def binaryCubicExponent (k : Fin 4) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (3 - k.val) + Finsupp.single 1 k.val

set_option maxHeartbeats 800000 in
private theorem coeff_displayedBinaryCubic (a : Fin 4 → ℝ) (k : Fin 4) :
    (displayedBinaryCubic a).coeff (binaryCubicExponent k) = a k := by
  classical
  fin_cases k <;>
    simp [displayedBinaryCubic, binaryCubicExponent, C_mul_X_pow_eq_monomial, X,
      C_mul_monomial, monomial_mul_monomial, monomial_pow, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]

/-- The third directional derivative at a point, as a binary cubic in
its direction. -/
noncomputable def binaryThirdDirectionalCubic (F : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  displayedBinaryCubic ![
    MvPolynomial.eval x (pderiv 0 (pderiv 0 (pderiv 0 F))),
    3 * MvPolynomial.eval x (pderiv 0 (pderiv 0 (pderiv 1 F))),
    3 * MvPolynomial.eval x (pderiv 0 (pderiv 1 (pderiv 1 F))),
    MvPolynomial.eval x (pderiv 1 (pderiv 1 (pderiv 1 F)))]

theorem binaryThirdDirectionalCubic_isHomogeneous (F : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (binaryThirdDirectionalCubic F x).IsHomogeneous 3 := displayedBinaryCubic_isHomogeneous _

theorem eval_binaryThirdDirectionalCubic (F : MvPolynomial (Fin 2) ℝ) (x v : Fin 2 → ℝ) :
    MvPolynomial.eval v (binaryThirdDirectionalCubic F x) =
      MvPolynomial.eval x (polynomialDirectionalDerivative v (polynomialDirectionalDerivative v
        (polynomialDirectionalDerivative v F))) := by
  have h10 (P : MvPolynomial (Fin 2) ℝ) : pderiv 1 (pderiv 0 P) = pderiv 0 (pderiv 1 P) :=
    binary_pderiv_comm P 1 0
  simp only [binaryThirdDirectionalCubic, displayedBinaryCubic, polynomialDirectionalDerivative,
    Fin.sum_univ_two, map_add, pderiv_C_mul, map_mul, eval_C, eval_X, map_pow, h10,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
  ring

set_option maxHeartbeats 800000 in
/-- Four projectively separated directional tests control every coordinate
third derivative, point by point. -/
theorem binary_third_partials_le_of_four_direction_tests
    (F : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) (p : Fin 4 → Fin 2 → ℝ)
    (A ε : ℝ) (hA : 2 ≤ A) (hε : 0 ≤ ε) (hcoord : ∀ i j, |p i j| ≤ A)
    (hp : ∀ i j : Fin 4, i ≠ j → A⁻¹ ≤ |p i 0 * p j 1 - p i 1 * p j 0|)
    (hsmall : ∀ i : Fin 4, |MvPolynomial.eval x
      (polynomialDirectionalDerivative (p i) (polynomialDirectionalDerivative (p i)
        (polynomialDirectionalDerivative (p i) F)))| ≤ ε) :
    ∀ i j k : Fin 2, |MvPolynomial.eval x (pderiv i (pderiv j (pderiv k F)))| ≤ A ^ 11 * ε := by
  have hcoeff (k : Fin 4) := binary_cubic_coefficients_le_power p A ε hA hε hcoord hp
    (binaryThirdDirectionalCubic F x) (binaryThirdDirectionalCubic_isHomogeneous F x)
    (fun i => by rw [eval_binaryThirdDirectionalCubic]; exact hsmall i) (binaryCubicExponent k)
  simp only [binaryThirdDirectionalCubic, coeff_displayedBinaryCubic] at hcoeff
  have h000 : |MvPolynomial.eval x (pderiv 0 (pderiv 0 (pderiv 0 F)))| ≤ A ^ 11 * ε := by
    simpa using hcoeff 0
  have h001 : |MvPolynomial.eval x (pderiv 0 (pderiv 0 (pderiv 1 F)))| ≤ A ^ 11 * ε := by
    have h := hcoeff 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul] at h
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
    linarith [abs_nonneg (MvPolynomial.eval x (pderiv 0 (pderiv 0 (pderiv 1 F))))]
  have h011 : |MvPolynomial.eval x (pderiv 0 (pderiv 1 (pderiv 1 F)))| ≤ A ^ 11 * ε := by
    have h := hcoeff 2
    norm_num only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
    linarith [abs_nonneg (MvPolynomial.eval x (pderiv 0 (pderiv 1 (pderiv 1 F))))]
  have h111 : |MvPolynomial.eval x (pderiv 1 (pderiv 1 (pderiv 1 F)))| ≤ A ^ 11 * ε := by
    simpa using hcoeff 3
  have h10 (P : MvPolynomial (Fin 2) ℝ) : pderiv 1 (pderiv 0 P) = pderiv 0 (pderiv 1 P) :=
    binary_pderiv_comm P 1 0
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact h000
  · exact h001
  · change |MvPolynomial.eval x (pderiv 0 (pderiv 1 (pderiv 0 F)))| ≤ _
    simpa only [h10] using h001
  · exact h011
  · change |MvPolynomial.eval x (pderiv 1 (pderiv 0 (pderiv 0 F)))| ≤ _
    simpa only [h10] using h001
  · change |MvPolynomial.eval x (pderiv 1 (pderiv 0 (pderiv 1 F)))| ≤ _
    simpa only [h10] using h011
  · change |MvPolynomial.eval x (pderiv 1 (pderiv 1 (pderiv 0 F)))| ≤ _
    simpa only [h10] using h011
  · exact h111

/-- Four uniformly small directional third derivatives on a binary block
produce one quadratic fit on that whole block, with fixed power loss.
This is the final algebraic/calculus step of scalar degree restoration. -/
theorem binary_quadratic_taylor_error_of_four_direction_tests
    (F : MvPolynomial (Fin 2) ℝ) (c : Fin 2 → ℝ) (p : Fin 4 → Fin 2 → ℝ)
    (A B ε : ℝ) (hA : 2 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hcoord : ∀ i j, |p i j| ≤ A)
    (hp : ∀ i j : Fin 4, i ≠ j → A⁻¹ ≤ |p i 0 * p j 1 - p i 1 * p j 0|)
    (hsmall : ∀ v : Fin 2 → ℝ, (∀ j, |v j| ≤ B) → ∀ i : Fin 4,
      |MvPolynomial.eval (fun j => c j + v j)
        (polynomialDirectionalDerivative (p i) (polynomialDirectionalDerivative (p i)
          (polynomialDirectionalDerivative (p i) F)))| ≤ ε) :
    ∀ v : Fin 2 → ℝ, (∀ j, |v j| ≤ B) →
        |MvPolynomial.eval (fun j => c j + v j) F - MvPolynomial.eval v (polynomialQuadraticTaylor F c)| ≤
          8 * B ^ 3 * A ^ 11 * ε := by
  have hA0 : 0 ≤ A := by linarith
  intro v hv
  apply polynomial_quadratic_taylor_error_le F c v _ (by positivity)
  intro t ht
  have htv (j : Fin 2) : |t * v j| ≤ B := by
    calc
      _ = t * |v j| := by rw [abs_mul, abs_of_nonneg ht.1]
      _ ≤ 1 * B := mul_le_mul ht.2 (hv j) (abs_nonneg _) (by norm_num)
      _ = B := one_mul B
  have hpartial := binary_third_partials_le_of_four_direction_tests F
    (fun j => c j + t * v j) p A ε hA hε hcoord hp (hsmall (fun j => t * v j) htv)
  have h := third_directional_eval_abs_le_of_partial_bounds F
    (fun j => c j + t * v j) v B (A ^ 11 * ε) hB (by positivity) hv hpartial
  convert h using 1 <;> norm_num <;> ring

/-- The canonical Taylor fit also gives the existential whole-block interface. -/
theorem exists_binary_quadratic_fit_of_four_direction_tests
    (F : MvPolynomial (Fin 2) ℝ) (c : Fin 2 → ℝ) (p : Fin 4 → Fin 2 → ℝ)
    (A B ε : ℝ) (hA : 2 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hcoord : ∀ i j, |p i j| ≤ A)
    (hp : ∀ i j : Fin 4, i ≠ j → A⁻¹ ≤ |p i 0 * p j 1 - p i 1 * p j 0|)
    (hsmall : ∀ v : Fin 2 → ℝ, (∀ j, |v j| ≤ B) → ∀ i : Fin 4,
      |MvPolynomial.eval (fun j => c j + v j)
        (polynomialDirectionalDerivative (p i) (polynomialDirectionalDerivative (p i)
          (polynomialDirectionalDerivative (p i) F)))| ≤ ε) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 ∧
      ∀ v : Fin 2 → ℝ, (∀ j, |v j| ≤ B) →
        |MvPolynomial.eval (fun j => c j + v j) F - MvPolynomial.eval v Q| ≤
          8 * B ^ 3 * A ^ 11 * ε := by
  exact ⟨polynomialQuadraticTaylor F c, polynomialQuadraticTaylor_totalDegree_le F c,
    binary_quadratic_taylor_error_of_four_direction_tests F c p A B ε hA hB hε hcoord hp hsmall⟩

end Submission.Lib.K4CubicTests
