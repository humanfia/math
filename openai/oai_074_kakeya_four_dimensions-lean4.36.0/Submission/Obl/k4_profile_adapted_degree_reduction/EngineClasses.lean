import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Obl.k4_profile_adapted_degree_reduction.ClassSelection
import Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.ConicConditioning
import Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.ConicMatrix
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm

/-!
# Stage II of the broad engine: fixed conic classes with box-wide tests

At every source point the cleared rows define a quadratic form `ec_rowMat`. Where it is not
small ("curved" points), its normalized matrix is a conic through the point's witnesses, so the
conic cover `exists_conic_cover_with_matrix` puts it into one of poly(A) classes. Each class
carries 7 exact directions on its representative conic.

* At a curved point of a class, the row form at the class directions is at most
  `s · qmass ≤ 21 s Nmax`.
* The third directional derivatives of the potential at the class directions are
  `≲ A^C (η + s)`. The cubic form `ec_cubicForm` is small at the witnesses, hence (rank-three
  conic kernel `Kit.exists_cubic_conic_approximation`) small on the whole conic, hence at the
  restored class directions.
* `exists_class_remez` then gives one class with box-wide bounds.

At "flat" points the row form is small in every direction, but the potential's cubic form at
fixed directions cannot be controlled there. Hence two statements:
* `engine_classes` assumes every source point is curved.
* `engine_classes_dichotomy` returns either the class conclusion, or box-wide smallness of the
  row form in every direction.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set MeasureTheory
open Submission.Lib.K4CubicTests

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-! ## The row matrix -/

/-- The symmetric matrix of the cleared-row quadratic form at a base point. -/
def ec_rowMat (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    -(eval y b) ^ 2 * eval y (pderiv i (pderiv j g)) -
      2 * eval y g * eval y (pderiv i b) * eval y (pderiv j b) +
      eval y b * (eval y (pderiv i b) * eval y (pderiv j g) +
        eval y (pderiv j b) * eval y (pderiv i g)) +
      2 * a * (2 * eval y g * eval y (pderiv i (pderiv j g)) -
        eval y (pderiv i g) * eval y (pderiv j g))

theorem ec_rowMat_isSymm (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    (ec_rowMat a b g y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ec_rowMat]
  rw [Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.polynomial_pderiv_comm g i j]
  ring

theorem ec_eval_Dd (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    eval y (Dd d P) = ∑ i, d i * eval y (pderiv i P) := by
  simp [polynomialDirectionalDerivative, map_sum, eval_mul, eval_C]

theorem ec_eval_Dd_Dd (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    eval y (Dd d (Dd d P)) = ∑ i, ∑ j, d i * d j * eval y (pderiv i (pderiv j P)) := by
  rw [ec_eval_Dd]
  apply Finset.sum_congr rfl
  intro i _
  have h : pderiv i (Dd d P) = ∑ j, C (d j) * pderiv i (pderiv j P) := by
    simp [polynomialDirectionalDerivative, map_sum, pderiv_C_mul]
  rw [h]
  simp only [map_sum, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ec_eval_Dd_Dd_Dd (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    eval y (Dd d (Dd d (Dd d P))) =
      ∑ i, ∑ j, ∑ k, d i * d j * d k * eval y (pderiv i (pderiv j (pderiv k P))) := by
  rw [ec_eval_Dd_Dd]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : pderiv i (pderiv j (Dd d P)) = ∑ k, C (d k) * pderiv i (pderiv j (pderiv k P)) := by
    simp [polynomialDirectionalDerivative, map_sum, pderiv_C_mul]
  rw [h]
  simp only [map_sum, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The cleared row is the quadratic form of `ec_rowMat`. -/
theorem ec_eval_clearedRow (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (d y : Fin 3 → ℝ) :
    eval y (clearedRow a b g d) = qform (ec_rowMat a b g y) d := by
  simp only [clearedRow, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C,
    map_ofNat]
  rw [ec_eval_Dd_Dd d g y, ec_eval_Dd d b y, ec_eval_Dd d g y]
  simp only [qform, ec_rowMat, Fin.sum_univ_three]
  ring

/-- A quadratic form is bounded by its mass times the squared `ℓ¹` norm. -/
theorem ec_abs_qform_le (N : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    |qform N d| ≤ qmass N * (∑ i, |d i|) ^ 2 := by
  have hd (i : Fin 3) : |d i| ≤ ∑ i, |d i| :=
    Finset.single_le_sum (f := fun i => |d i|) (fun i _ => abs_nonneg (d i)) (Finset.mem_univ i)
  have hS : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ => abs_nonneg (d i)
  unfold qform qmass
  calc |∑ a, ∑ b, d a * N a b * d b| ≤ ∑ a, ∑ b, |d a * N a b * d b| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |N a b| * (∑ i, |d i|) ^ 2 := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        rw [abs_mul, abs_mul]
        have h1 := hd a
        have h2 := hd b
        have h3 := abs_nonneg (N a b)
        have h4 := abs_nonneg (d a)
        have h5 := abs_nonneg (d b)
        nlinarith [mul_le_mul h1 h2 h5 hS]
    _ = (∑ a, ∑ b, |N a b|) * (∑ i, |d i|) ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]

/-- A symmetric matrix whose quadratic form is at most `K (∑|d|)²` has mass at most `21 K`. -/
theorem ec_qmass_le_of_qform (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.IsSymm) (K : ℝ)
    (hK : ∀ d : Fin 3 → ℝ, |qform N d| ≤ K * (∑ i, |d i|) ^ 2) : qmass N ≤ 21 * K := by
  have hsym (i j : Fin 3) : N j i = N i j := by
    have := congrFun (congrFun hN i) j
    simpa [Matrix.transpose_apply] using this
  have hdiag (i : Fin 3) : |N i i| ≤ K := by
    have h := hK (Pi.single i 1)
    have hq : qform N (Pi.single i 1) = N i i := by
      fin_cases i <;> simp [qform, Fin.sum_univ_three, Pi.single_apply]
    have hs : (∑ k, |(Pi.single i (1 : ℝ) : Fin 3 → ℝ) k|) = 1 := by
      fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply]
    rw [hq, hs] at h
    simpa using h
  have hoff (i j : Fin 3) (hij : i ≠ j) : |N i j| ≤ 3 * K := by
    have h := hK (Pi.single i 1 + Pi.single j 1)
    have hq : qform N (Pi.single i 1 + Pi.single j 1) = N i i + N j j + 2 * N i j := by
      fin_cases i <;> fin_cases j <;> simp_all [qform, Fin.sum_univ_three, Pi.single_apply] <;>
        linarith [hsym 0 1, hsym 0 2, hsym 1 2]
    have hs : (∑ k, |(Pi.single i (1 : ℝ) + Pi.single j 1 : Fin 3 → ℝ) k|) = 2 := by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, Pi.single_apply] <;> norm_num
    rw [hq, hs] at h
    have hi := hdiag i
    have hj := hdiag j
    have e : N i j = ((N i i + N j j + 2 * N i j) - N i i - N j j) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_sub (N i i + N j j + 2 * N i j - N i i) (N j j)
    have := abs_sub (N i i + N j j + 2 * N i j) (N i i)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg (N i i), abs_nonneg (N j j)]
  unfold qmass
  simp only [Fin.sum_univ_three]
  have h01 := hoff 0 1 (by decide)
  have h02 := hoff 0 2 (by decide)
  have h10 := hoff 1 0 (by decide)
  have h12 := hoff 1 2 (by decide)
  have h20 := hoff 2 0 (by decide)
  have h21 := hoff 2 1 (by decide)
  linarith [hdiag 0, hdiag 1, hdiag 2]

/-! ## The cubic form of the potential at a point -/

/-- The cubic form `d ↦ D³P(y)[d,d,d]` as a homogeneous polynomial in `d`. -/
def ec_cubicForm (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    C (eval y (pderiv i (pderiv j (pderiv k P)))) * (X i * X j * X k)

theorem ec_eval_cubicForm (P : MvPolynomial (Fin 3) ℝ) (y d : Fin 3 → ℝ) :
    eval d (ec_cubicForm P y) = eval y (cubicJet d P) := by
  rw [cubicJet, ec_eval_Dd_Dd_Dd]
  simp only [ec_cubicForm, map_sum, eval_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

theorem ec_cubicForm_isHomogeneous (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    (ec_cubicForm P y).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
    IsHomogeneous.sum _ _ _ fun k _ => ?_
  have h : (X i * X j * X k : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 :=
    ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)).mul (isHomogeneous_X ℝ k)
  exact h.C_mul _

theorem ec_coeff_XXX_abs_le (i j k : Fin 3) (m : Fin 3 →₀ ℕ) :
    |(X i * X j * X k : MvPolynomial (Fin 3) ℝ).coeff m| ≤ 1 := by
  classical
  have h : (X i * X j * X k : MvPolynomial (Fin 3) ℝ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
  rw [h, coeff_monomial]
  split_ifs
  · norm_num
  · norm_num

theorem ec_coeff_cubicForm_le (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) (B : ℝ)
    (hB : ∀ i j k, |eval y (pderiv i (pderiv j (pderiv k P)))| ≤ B) (m : Fin 3 →₀ ℕ) :
    |(ec_cubicForm P y).coeff m| ≤ 27 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  have hterm (i j k : Fin 3) :
      |(C (eval y (pderiv i (pderiv j (pderiv k P)))) * (X i * X j * X k) :
        MvPolynomial (Fin 3) ℝ).coeff m| ≤ B := by
    rw [coeff_C_mul, abs_mul]
    calc _ ≤ B * 1 := mul_le_mul (hB i j k) (ec_coeff_XXX_abs_le i j k m) (abs_nonneg _) hB0
      _ = B := mul_one B
  unfold ec_cubicForm
  rw [coeff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      |(∑ j : Fin 3, ∑ k : Fin 3, C (eval y (pderiv i (pderiv j (pderiv k P)))) *
        (X i * X j * X k) : MvPolynomial (Fin 3) ℝ).coeff m| ≤ 9 * B := by
    intro i _
    rw [coeff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        |(∑ k : Fin 3, C (eval y (pderiv i (pderiv j (pderiv k P)))) *
          (X i * X j * X k) : MvPolynomial (Fin 3) ℝ).coeff m| ≤ 3 * B := by
      intro j _
      rw [coeff_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hterm i j k).trans ?_
      simp
    refine (Finset.sum_le_sum h2).trans ?_
    simp; ring_nf; rfl
  refine (Finset.sum_le_sum h1).trans ?_
  simp; ring_nf; rfl

/-! ## The cubic transfer at one curved point -/

theorem ec_euclid_coord_le (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at this

theorem ec_rows_matrix (x y z : EuclideanSpace ℝ (Fin 3)) :
    Matrix.of ![(⇑x : Fin 3 → ℝ), ⇑y, ⇑z] = Matrix.of fun r t : Fin 3 => (![x, y, z] r) t :=
  rows_eq_of x y z

theorem ec_numeric (A X Y E η ε₁ s L₁ L₂ E₂ : ℝ) (hA : 2 ≤ A) (hX1 : 1 ≤ X) (hYX : Y ≤ X ^ 2)
    (hE : 0 ≤ E) (hη : 0 ≤ η) (hε₁ : 0 ≤ ε₁) (hs : 0 ≤ s) (hY0 : 0 ≤ Y)
    (hE₂ : E₂ = 1512 * (2 * A) ^ 9 * (η + L₁ * (X * ε₁))) (hL₁ : L₁ = 4608 * A ^ 3 * E)
    (hL₂ : L₂ ≤ 15552 * A ^ 3 * E) :
    64 * (2 * A + 1) ^ 3 * E₂ + L₂ * (Y * s) ≤ 10 ^ 13 * A ^ 15 * X ^ 2 * (η + E * (ε₁ + s)) := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hX0 : 0 ≤ X := by linarith
  have h2A1 : 2 * A + 1 ≤ 3 * A := by linarith
  have hpow3 : (2 * A + 1) ^ 3 ≤ 27 * A ^ 3 := by
    have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2 * A + 1) h2A1 3
    nlinarith
  have hA3' : A ^ 3 ≤ A ^ 15 := pow_le_pow_right₀ hA1 (by norm_num)
  have hA12 : A ^ 12 ≤ A ^ 15 := pow_le_pow_right₀ hA1 (by norm_num)
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hA15 : 0 ≤ A ^ 15 := by positivity
  have hEε : 0 ≤ E * ε₁ := mul_nonneg hE hε₁
  have hEs : 0 ≤ E * s := mul_nonneg hE hs
  subst hE₂ hL₁
  have t1 : 64 * (2 * A + 1) ^ 3 * (1512 * (2 * A) ^ 9 * (η + 4608 * A ^ 3 * E * (X * ε₁))) ≤
      1337720832 * A ^ 12 * (η + 4608 * A ^ 3 * E * (X * ε₁)) := by
    have hp9 : (2 * A) ^ 9 = 512 * A ^ 9 := by ring
    rw [hp9]
    have hq : 0 ≤ 1512 * (512 * A ^ 9) * (η + 4608 * A ^ 3 * E * (X * ε₁)) := by positivity
    have := mul_le_mul_of_nonneg_right hpow3 hq
    nlinarith
  have t2 : L₂ * (Y * s) ≤ 15552 * A ^ 3 * E * (X ^ 2 * s) := by
    have hYs : Y * s ≤ X ^ 2 * s := mul_le_mul_of_nonneg_right hYX hs
    calc L₂ * (Y * s) ≤ 15552 * A ^ 3 * E * (Y * s) :=
          mul_le_mul_of_nonneg_right hL₂ (by positivity)
      _ ≤ 15552 * A ^ 3 * E * (X ^ 2 * s) := mul_le_mul_of_nonneg_left hYs (by positivity)
  have hW : 0 ≤ A ^ 15 * X ^ 2 := by positivity
  have k1 : 1337720832 * A ^ 12 * η ≤ 10 ^ 13 * (A ^ 15 * X ^ 2) * η := by
    have h1 : A ^ 12 ≤ A ^ 15 * X ^ 2 := by nlinarith
    have h2 : A ^ 12 * η ≤ A ^ 15 * X ^ 2 * η := mul_le_mul_of_nonneg_right h1 hη
    have h3 : 0 ≤ A ^ 15 * X ^ 2 * η := mul_nonneg hW hη
    calc 1337720832 * A ^ 12 * η = 1337720832 * (A ^ 12 * η) := by ring
      _ ≤ 1337720832 * (A ^ 15 * X ^ 2 * η) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 10 ^ 13 * (A ^ 15 * X ^ 2 * η) := mul_le_mul_of_nonneg_right (by norm_num) h3
      _ = 10 ^ 13 * (A ^ 15 * X ^ 2) * η := by ring
  have k2 : 1337720832 * A ^ 12 * (4608 * A ^ 3 * E * (X * ε₁)) ≤
      10 ^ 13 * (A ^ 15 * X ^ 2) * (E * ε₁) := by
    have h1 : A ^ 15 * X ≤ A ^ 15 * X ^ 2 := mul_le_mul_of_nonneg_left hXX hA15
    have h2 : A ^ 15 * X * (E * ε₁) ≤ A ^ 15 * X ^ 2 * (E * ε₁) :=
      mul_le_mul_of_nonneg_right h1 hEε
    have h3 : 0 ≤ A ^ 15 * X ^ 2 * (E * ε₁) := mul_nonneg hW hEε
    calc 1337720832 * A ^ 12 * (4608 * A ^ 3 * E * (X * ε₁)) =
          (1337720832 * 4608) * (A ^ 15 * X * (E * ε₁)) := by ring
      _ ≤ (1337720832 * 4608) * (A ^ 15 * X ^ 2 * (E * ε₁)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 10 ^ 13 * (A ^ 15 * X ^ 2 * (E * ε₁)) := mul_le_mul_of_nonneg_right (by norm_num) h3
      _ = 10 ^ 13 * (A ^ 15 * X ^ 2) * (E * ε₁) := by ring
  have k3 : 15552 * A ^ 3 * E * (X ^ 2 * s) ≤ 10 ^ 13 * (A ^ 15 * X ^ 2) * (E * s) := by
    have h1 : A ^ 3 * X ^ 2 ≤ A ^ 15 * X ^ 2 := mul_le_mul_of_nonneg_right hA3' (by positivity)
    have h2 : A ^ 3 * X ^ 2 * (E * s) ≤ A ^ 15 * X ^ 2 * (E * s) := mul_le_mul_of_nonneg_right h1 hEs
    have h3 : 0 ≤ A ^ 15 * X ^ 2 * (E * s) := mul_nonneg hW hEs
    calc 15552 * A ^ 3 * E * (X ^ 2 * s) = 15552 * (A ^ 3 * X ^ 2 * (E * s)) := by ring
      _ ≤ 15552 * (A ^ 15 * X ^ 2 * (E * s)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 10 ^ 13 * (A ^ 15 * X ^ 2 * (E * s)) := mul_le_mul_of_nonneg_right (by norm_num) h3
      _ = 10 ^ 13 * (A ^ 15 * X ^ 2) * (E * s) := by ring
  have e : 10 ^ 13 * A ^ 15 * X ^ 2 * (η + E * (ε₁ + s)) =
      10 ^ 13 * (A ^ 15 * X ^ 2) * η + 10 ^ 13 * (A ^ 15 * X ^ 2) * (E * ε₁) +
        10 ^ 13 * (A ^ 15 * X ^ 2) * (E * s) := by ring
  have e1 : 1337720832 * A ^ 12 * (η + 4608 * A ^ 3 * E * (X * ε₁)) =
      1337720832 * A ^ 12 * η + 1337720832 * A ^ 12 * (4608 * A ^ 3 * E * (X * ε₁)) := by ring
  rw [e]
  linarith [t1, t2, k1, k2, k3, e1]

set_option maxHeartbeats 1000000 in
/-- **Cubic transfer.** A homogeneous cubic small at seven spread witnesses that nearly lie on a
normalized conic is small at any seven spread points that nearly lie on the same conic. -/
theorem ec_state_cubic :
    ∃ Cr : ℝ, 1 ≤ Cr ∧ ∀ (A : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
      (d x : Fin 7 → EuclideanSpace ℝ (Fin 3)) (F : MvPolynomial (Fin 3) ℝ) (ε₁ s η E : ℝ),
      2 ≤ A → Q.IsSymm → qmass Q = 1 →
      (∀ i, d i 0 = 1 ∧ ‖d i‖ ≤ A) →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![d i, d j, d k] r) t)|) →
      (∀ i, |qform Q (d i)| ≤ ε₁) →
      F.IsHomogeneous 3 → 0 ≤ E → (∀ m, |F.coeff m| ≤ E) →
      0 ≤ η → (∀ i, |eval (⇑(d i)) F| ≤ η) →
      (∀ i, x i 0 = 1 ∧ ‖x i‖ ≤ 2 * A) →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![x i, x j, x k] r) t)|) →
      (∀ i, |qform Q (x i)| ≤ s) →
      0 ≤ ε₁ → ε₁ ≤ A ^ (-Cr) → 0 ≤ s → s ≤ (2 * A) ^ (-Cr) →
      ∀ i, |eval (⇑(x i)) F| ≤ 10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 * (η + E * (ε₁ + s)) := by
  obtain ⟨Cr, hCr, hrest⟩ := Submission.k4_real_conic_restoration
  refine ⟨Cr, hCr, ?_⟩
  intro A Q d x F ε₁ s η E hA hQ hQm hd hdet hqd hF hE hFc hη hFd hx hxdet hqx hε₁ hε₁A hs hs2A i
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h2A : (2:ℝ) ≤ 2 * A := by linarith
  have hX1 : 1 ≤ A ^ Cr := Real.one_le_rpow hA1 (by linarith)
  have hY1 : 1 ≤ (2 * A) ^ Cr := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : (2 * A) ^ Cr ≤ (A ^ Cr) ^ 2 := by
    have h1 : (2 * A) ^ Cr ≤ (A ^ 2) ^ Cr :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
    have h2 : (A ^ 2) ^ Cr = (A ^ Cr) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le,
        ← Real.rpow_mul hA0.le, mul_comm]
    linarith
  -- the witness restoration
  have hmass1 : A⁻¹ ≤ (∑ a : Fin 3, ∑ b : Fin 3, |Q a b|) := by
    change A⁻¹ ≤ qmass Q
    rw [hQm]
    exact inv_le_one_of_one_le₀ hA1
  have hmass2 : (∑ a : Fin 3, ∑ b : Fin 3, |Q a b|) ≤ A := by
    change qmass Q ≤ A
    rw [hQm]; exact hA1
  obtain ⟨hdetQ, p', hp', hp'det⟩ := hrest A hA d Q ε₁ hd hdet hQ hmass1 hmass2 hε₁ hε₁A hqd
  have hshift1 : A ^ Cr * ε₁ ≤ 1 := by
    calc A ^ Cr * ε₁ ≤ A ^ Cr * A ^ (-Cr) := mul_le_mul_of_nonneg_left hε₁A (by positivity)
      _ = 1 := by rw [← Real.rpow_add hA0]; simp
  have hp'norm (j : Fin 7) : ‖p' j‖ ≤ 2 * A := by
    have h := (hp' j).2.2
    have := norm_le_norm_add_norm_sub' (p' j) (d j)
    have hdj := (hd j).2
    have : ‖p' j‖ ≤ ‖d j‖ + ‖p' j - d j‖ := by
      have := norm_add_le (d j) (p' j - d j)
      simpa using this
    linarith
  -- the cubic is small at the restored witnesses
  set L₁ : ℝ := 3 * (((3 + 1 : ℕ) : ℝ) ^ 3 * (2 * A) ^ 3 * ((3 : ℕ) * E)) with hL₁
  have hL₁0 : 0 ≤ L₁ := by positivity
  have hFdeg : F.totalDegree ≤ 3 := hF.totalDegree_le
  have hFp' (j : Fin 7) : |eval (⇑(p' j)) F| ≤ η + L₁ * (A ^ Cr * ε₁) := by
    have hsub := abs_eval_sub_le 3 F hFdeg hE (by linarith : (1:ℝ) ≤ 2 * A) hFc (⇑(p' j)) (⇑(d j))
      ((supNorm_le_euclid _).trans (hp'norm j))
      ((supNorm_le_euclid _).trans ((hd j).2.trans (by linarith)))
    have hdiff : ‖(⇑(p' j) : Fin 3 → ℝ) - ⇑(d j)‖ ≤ A ^ Cr * ε₁ := by
      have : (⇑(p' j) : Fin 3 → ℝ) - ⇑(d j) = ⇑(p' j - d j) := rfl
      rw [this]
      exact (supNorm_le_euclid _).trans (hp' j).2.2
    have h1 := abs_sub_abs_le_abs_sub (eval (⇑(p' j)) F) (eval (⇑(d j)) F)
    have h2 := hFd j
    have h3 : L₁ * ‖(⇑(p' j) : Fin 3 → ℝ) - ⇑(d j)‖ ≤ L₁ * (A ^ Cr * ε₁) :=
      mul_le_mul_of_nonneg_left hdiff hL₁0
    rw [← hL₁] at hsub
    linarith
  -- the rank-three conic kernel
  have hdetQ0 : Q.det ≠ 0 := by
    intro h0
    have hpos : 0 < A ^ (-Cr) := Real.rpow_pos_of_pos hA0 _
    rw [h0, abs_zero] at hdetQ
    linarith
  set qQ := Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.matrixQuadratic Q with hqQ
  have hqhom : qQ.IsHomogeneous 2 :=
    Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.matrixQuadratic_isHomogeneous Q
  have hqne : qQ ≠ 0 :=
    Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.matrixQuadratic_ne_zero Q hQ hdetQ0
  have hqzero (j : Fin 7) : eval (⇑(p' j)) qQ = 0 := by
    rw [hqQ, Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.eval_matrixQuadratic]
    exact (hp' j).2.1
  have hcoord (j : Fin 7) (k : Fin 3) : |(⇑(p' j) : Fin 3 → ℝ) k| ≤ 2 * A :=
    (ec_euclid_coord_le (p' j) k).trans (hp'norm j)
  have hspread (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of ![(⇑(p' a) : Fin 3 → ℝ), ⇑(p' b), ⇑(p' c)])| := by
    rw [ec_rows_matrix]
    exact hp'det a b c hab hac hbc
  have hη₃ : 0 ≤ η + L₁ * (A ^ Cr * ε₁) := by positivity
  obtain ⟨Lf, hLf, hcoeffFL⟩ :=
    Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.exists_cubic_conic_approximation
      (fun j => ⇑(p' j)) (2 * A) (2 * A)⁻¹ (η + L₁ * (A ^ Cr * ε₁)) (by linarith)
      (by positivity) hη₃ hcoord hspread qQ hqhom hqne hqzero F hF hFp'
  -- the class restoration
  have hmass1' : (2 * A)⁻¹ ≤ (∑ a : Fin 3, ∑ b : Fin 3, |Q a b|) := by
    change (2 * A)⁻¹ ≤ qmass Q
    rw [hQm]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hmass2' : (∑ a : Fin 3, ∑ b : Fin 3, |Q a b|) ≤ 2 * A := by
    change qmass Q ≤ 2 * A
    rw [hQm]; linarith
  obtain ⟨_, y, hy, _⟩ := hrest (2 * A) h2A x Q s hx hxdet hQ hmass1' hmass2' hs hs2A hqx
  have hshift2 : (2 * A) ^ Cr * s ≤ 1 := by
    calc (2 * A) ^ Cr * s ≤ (2 * A) ^ Cr * (2 * A) ^ (-Cr) :=
          mul_le_mul_of_nonneg_left hs2A (by positivity)
      _ = 1 := by rw [← Real.rpow_add (by linarith)]; simp
  have hynorm : ‖y i‖ ≤ 2 * A + 1 := by
    have h := (hy i).2.2
    have : ‖y i‖ ≤ ‖x i‖ + ‖y i - x i‖ := by
      have := norm_add_le (x i) (y i - x i)
      simpa using this
    linarith [(hx i).2]
  -- the cubic at the restored class point
  set E₂ : ℝ := 1512 * (2 * A) ^ 6 / ((2 * A)⁻¹) ^ 3 * (η + L₁ * (A ^ Cr * ε₁)) with hE₂
  have hE₂0 : 0 ≤ E₂ := by positivity
  have hFL : (F - qQ * Lf).totalDegree ≤ 3 :=
    (hF.sub (by simpa using hqhom.mul hLf)).totalDegree_le
  have hyval : |eval (⇑(y i)) F| ≤ ((3 + 1 : ℕ) : ℝ) ^ 3 * (2 * A + 1) ^ 3 * E₂ := by
    have hq0 : eval (⇑(y i)) qQ = 0 := by
      rw [hqQ, Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.eval_matrixQuadratic]
      exact (hy i).2.1
    have he : eval (⇑(y i)) F = eval (⇑(y i)) (F - qQ * Lf) := by
      simp [hq0]
    rw [he]
    exact abs_eval_le_of_coeff 3 (F - qQ * Lf) hFL hE₂0 (by linarith)
      (fun m => by rw [hE₂]; exact hcoeffFL m)
      (⇑(y i)) (fun k => (ec_euclid_coord_le (y i) k).trans hynorm)
  set L₂ : ℝ := 3 * (((3 + 1 : ℕ) : ℝ) ^ 3 * (2 * A + 1) ^ 3 * ((3 : ℕ) * E)) with hL₂
  have hL₂0 : 0 ≤ L₂ := by positivity
  have hxy : |eval (⇑(x i)) F - eval (⇑(y i)) F| ≤ L₂ * ((2 * A) ^ Cr * s) := by
    have hsub := abs_eval_sub_le 3 F hFdeg hE (by linarith : (1:ℝ) ≤ 2 * A + 1) hFc
      (⇑(x i)) (⇑(y i)) ((supNorm_le_euclid _).trans ((hx i).2.trans (by linarith)))
      ((supNorm_le_euclid _).trans hynorm)
    have hdiff : ‖(⇑(x i) : Fin 3 → ℝ) - ⇑(y i)‖ ≤ (2 * A) ^ Cr * s := by
      have : (⇑(x i) : Fin 3 → ℝ) - ⇑(y i) = ⇑(x i - y i) := rfl
      rw [this]
      refine (supNorm_le_euclid _).trans ?_
      rw [norm_sub_rev]
      exact (hy i).2.2
    rw [← hL₂] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left hdiff hL₂0)
  -- assemble
  have hfinal : |eval (⇑(x i)) F| ≤
      ((3 + 1 : ℕ) : ℝ) ^ 3 * (2 * A + 1) ^ 3 * E₂ + L₂ * ((2 * A) ^ Cr * s) := by
    have := abs_sub_abs_le_abs_sub (eval (⇑(x i)) F) (eval (⇑(y i)) F)
    linarith
  refine hfinal.trans ?_
  -- numerics
  have hL₁' : L₁ = 4608 * A ^ 3 * E := by
    rw [hL₁]; push_cast; ring
  have hL₂le : L₂ ≤ 15552 * A ^ 3 * E := by
    have h2A1 : 2 * A + 1 ≤ 3 * A := by linarith
    have hpow3 : (2 * A + 1) ^ 3 ≤ 27 * A ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2 * A + 1) h2A1 3
      nlinarith
    rw [hL₂]; push_cast
    nlinarith [hpow3, hE]
  have hE₂' : E₂ = 1512 * (2 * A) ^ 9 * (η + L₁ * (A ^ Cr * ε₁)) := by
    rw [hE₂, inv_pow, div_inv_eq_mul]; ring
  have h64 : ((3 + 1 : ℕ) : ℝ) ^ 3 = 64 := by norm_num
  rw [h64]
  exact ec_numeric A (A ^ Cr) ((2 * A) ^ Cr) E η ε₁ s L₁ L₂ E₂ hA hX1 hYX hE hη hε₁ hs
    (by positivity) hE₂' hL₁' hL₂le

/-! ## Degree and size bounds -/

theorem ec_totalDegree_pderiv_le (i : Fin 3) (P : MvPolynomial (Fin 3) ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree :=
  (Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le P i).trans (Nat.sub_le _ _)

theorem ec_totalDegree_Dd_le (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (Dd d P).totalDegree ≤ P.totalDegree := by
  unfold polynomialDirectionalDerivative
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact ec_totalDegree_pderiv_le i P

theorem ec_totalDegree_clearedRow (q : ℕ) (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (hg : g.totalDegree ≤ q) (d : Fin 3 → ℝ) :
    (clearedRow a b g d).totalDegree ≤ 2 * q + 2 := by
  have hDb : (Dd d b).totalDegree ≤ 1 := (ec_totalDegree_Dd_le d b).trans hb
  have hDg : (Dd d g).totalDegree ≤ q := (ec_totalDegree_Dd_le d g).trans hg
  have hDDg : (Dd d (Dd d g)).totalDegree ≤ q := (ec_totalDegree_Dd_le d _).trans hDg
  have h2 : ((2 : MvPolynomial (Fin 3) ℝ)).totalDegree = 0 := by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 by rw [map_ofNat]]
    exact totalDegree_C 2
  have t1 : (b ^ 2 * Dd d (Dd d g)).totalDegree ≤ 2 * q + 2 := by
    refine (totalDegree_mul _ _).trans ?_
    have := (totalDegree_pow b 2).trans (Nat.mul_le_mul_left 2 hb)
    omega
  have t2 : (2 * g * (Dd d b) ^ 2).totalDegree ≤ 2 * q + 2 := by
    refine (totalDegree_mul _ _).trans ?_
    have h := (totalDegree_mul (2 : MvPolynomial (Fin 3) ℝ) g)
    have := (totalDegree_pow (Dd d b) 2).trans (Nat.mul_le_mul_left 2 hDb)
    omega
  have t3 : (2 * b * Dd d b * Dd d g).totalDegree ≤ 2 * q + 2 := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_mul (2 * b) (Dd d b)
    have h0 := totalDegree_mul (2 : MvPolynomial (Fin 3) ℝ) b
    omega
  have t4 : (C (2 * a) * (2 * g * Dd d (Dd d g) - (Dd d g) ^ 2)).totalDegree ≤ 2 * q + 2 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h0 := totalDegree_mul (2 : MvPolynomial (Fin 3) ℝ) g
      omega
    · have := (totalDegree_pow (Dd d g) 2).trans (Nat.mul_le_mul_left 2 hDg)
      omega
  unfold clearedRow
  refine (totalDegree_add _ _).trans (max_le ?_ t4)
  refine (totalDegree_add _ _).trans (max_le ?_ t3)
  refine (totalDegree_sub _ _).trans (max_le ?_ t2)
  rw [totalDegree_neg]
  exact t1

theorem ec_totalDegree_cubicJet (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (d : Fin 3 → ℝ) : (cubicJet d P).totalDegree ≤ 2 * q + 2 := by
  unfold cubicJet
  have := (ec_totalDegree_Dd_le d _).trans ((ec_totalDegree_Dd_le d _).trans
    ((ec_totalDegree_Dd_le d P).trans hP))
  omega

/-- The third partials of a polynomial bounded by `A` on the unit cube are at most
`B₀ A` on the cube, with `B₀ = (q+1)³ q³ Cu`. -/
theorem ec_third_partial_le (q : ℕ) (Cu : ℝ) (hCu : 0 < Cu)
    (hunit : ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q → ∀ E : ℝ, 0 ≤ E →
      (∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x P| ≤ E) → ∀ d, |P.coeff d| ≤ Cu * E)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q) (A : ℝ) (hA : 0 ≤ A)
    (hPA : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A)
    (y : Fin 3 → ℝ) (hy : y ∈ Icc (0 : Fin 3 → ℝ) 1) (i j k : Fin 3) :
    |eval y (pderiv i (pderiv j (pderiv k P)))| ≤
      ((q + 1 : ℕ) : ℝ) ^ 3 * ((q : ℝ) ^ 3 * Cu) * A := by
  have hc0 : ∀ m, |P.coeff m| ≤ Cu * A := hunit P hP A hA hPA
  have hdk : (pderiv k P).totalDegree ≤ q :=
    (ec_totalDegree_pderiv_le k P).trans hP
  have hdj : (pderiv j (pderiv k P)).totalDegree ≤ q :=
    (ec_totalDegree_pderiv_le j _).trans hdk
  have hdi : (pderiv i (pderiv j (pderiv k P))).totalDegree ≤ q :=
    (ec_totalDegree_pderiv_le i _).trans hdj
  have hCA : 0 ≤ Cu * A := mul_nonneg hCu.le hA
  have c1 : ∀ m, |(pderiv k P).coeff m| ≤ q * (Cu * A) := coeff_pderiv_le q P hP hCA hc0 k
  have c2 : ∀ m, |(pderiv j (pderiv k P)).coeff m| ≤ q * (q * (Cu * A)) :=
    coeff_pderiv_le q _ hdk (by positivity) c1 j
  have c3 : ∀ m, |(pderiv i (pderiv j (pderiv k P))).coeff m| ≤ q * (q * (q * (Cu * A))) :=
    coeff_pderiv_le q _ hdj (by positivity) c2 i
  have hy1 : ∀ l, |y l| ≤ 1 := by
    intro l
    have h0 := hy.1 l
    have h1 := hy.2 l
    rw [abs_le]
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    constructor <;> linarith
  have h := abs_eval_le_of_coeff q _ hdi (by positivity) le_rfl c3 y hy1
  rw [one_pow, mul_one] at h
  calc _ ≤ ((q + 1 : ℕ) : ℝ) ^ 3 * (q * (q * (q * (Cu * A)))) := h
    _ = ((q + 1 : ℕ) : ℝ) ^ 3 * ((q : ℝ) ^ 3 * Cu) * A := by ring

/-! ## Normalized row conics -/

/-- The normalized row conic at a base point. -/
def ec_rowConic (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (qmass (ec_rowMat a b g y))⁻¹ • ec_rowMat a b g y

theorem ec_qmass_smul (c : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) : qmass (c • N) = |c| * qmass N := by
  unfold qmass
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

theorem ec_qform_smul (c : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    qform (c • N) d = c * qform N d := by
  unfold qform
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem ec_rowConic_isSymm (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    (ec_rowConic a b g y).IsSymm :=
  (ec_rowMat_isSymm a b g y).smul _

theorem ec_rowConic_qmass (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ)
    (h : 0 < qmass (ec_rowMat a b g y)) : qmass (ec_rowConic a b g y) = 1 := by
  rw [ec_rowConic, ec_qmass_smul, abs_inv, abs_of_pos h, inv_mul_cancel₀ h.ne']

theorem ec_qform_rowConic (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (y d : Fin 3 → ℝ) :
    qform (ec_rowConic a b g y) d = (qmass (ec_rowMat a b g y))⁻¹ * eval y (clearedRow a b g d) := by
  rw [ec_rowConic, ec_qform_smul, ec_eval_clearedRow]

/-! ## Numerics of the smallness hypothesis -/

theorem ec_small_consequences {Ce c A s X : ℝ} (hCe : 1 ≤ Ce) (hc : 0 ≤ c) (hcCe : c ≤ Ce)
    (hA : 2 ≤ A) (hs : 0 < s) (hs1 : s ≤ 1) (hX : 0 ≤ X) (h : Ce * (A / s) ^ Ce * X ≤ 1) :
    c * (A / s) ^ c * X ≤ 1 ∧ X ≤ A ^ (-c) ∧ X ≤ s := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hAs : A ≤ A / s := by
    rw [le_div_iff₀ hs]; nlinarith
  have hAs1 : 1 ≤ A / s := by linarith
  have hpowc : (A / s) ^ c ≤ (A / s) ^ Ce := Real.rpow_le_rpow_of_exponent_le hAs1 hcCe
  have hpos : 0 < (A / s) ^ Ce := Real.rpow_pos_of_pos (by positivity) _
  have hXY : X * (A / s) ^ Ce ≤ 1 := by
    have : X * (A / s) ^ Ce ≤ Ce * (A / s) ^ Ce * X := by
      have h1 : X * (A / s) ^ Ce = 1 * (A / s) ^ Ce * X := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe hpos.le) hX
    linarith
  have hXinv : X ≤ 1 / (A / s) ^ Ce := (le_div_iff₀ hpos).mpr hXY
  refine ⟨?_, ?_, ?_⟩
  · calc c * (A / s) ^ c * X ≤ Ce * (A / s) ^ Ce * X := by
          apply mul_le_mul_of_nonneg_right _ hX
          exact mul_le_mul hcCe hpowc (by positivity) (by linarith)
      _ ≤ 1 := h
  · have h1 : A ^ Ce ≤ (A / s) ^ Ce := Real.rpow_le_rpow hA0.le hAs (by linarith)
    have h2 : A ^ c ≤ A ^ Ce := Real.rpow_le_rpow_of_exponent_le hA1 hcCe
    have h3 : 0 < A ^ c := Real.rpow_pos_of_pos hA0 _
    calc X ≤ 1 / (A / s) ^ Ce := hXinv
      _ ≤ 1 / A ^ Ce := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hA0 _) h1
      _ ≤ 1 / A ^ c := one_div_le_one_div_of_le h3 h2
      _ = A ^ (-c) := by rw [Real.rpow_neg hA0.le, one_div]
  · have h1 : (A / s) ^ (1 : ℝ) ≤ (A / s) ^ Ce := Real.rpow_le_rpow_of_exponent_le hAs1 hCe
    rw [Real.rpow_one] at h1
    calc X ≤ 1 / (A / s) ^ Ce := hXinv
      _ ≤ 1 / (A / s) := one_div_le_one_div_of_le (by positivity) h1
      _ = s / A := by field_simp
      _ ≤ s := div_le_self hs.le hA1

/-! ## Numerics of the final constants -/

theorem ec_pow_le_rpow {A : ℝ} (hA : 1 ≤ A) {n : ℕ} {c : ℝ} (hn : (n : ℝ) ≤ c) :
    A ^ n ≤ A ^ c := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hA hn

theorem ec_rpow_le_pow_ceil {A : ℝ} (hA : 1 ≤ A) (c : ℝ) : A ^ c ≤ A ^ (⌈c⌉₊ : ℕ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hA (Nat.le_ceil c)

theorem ec_remez_le {D nc : ℕ} {Λ c Ccov A : ℝ} (hΛ : 0 ≤ Λ) (hΛA : Λ ≤ 2 * A) (hc : 0 ≤ c)
    (hcC : c ≤ Ccov * A ^ (nc : ℕ)) (hCcov : 1 ≤ Ccov) (hA : 2 ≤ A) :
    (32 * ((D : ℝ) + 1) * (Λ * c + 1)) ^ (3 * D) ≤
      (32 * ((D : ℝ) + 1) * (3 * Ccov)) ^ (3 * D) * A ^ ((nc + 1) * (3 * D)) := by
  have hA1 : 1 ≤ A := by linarith
  have hAn : 1 ≤ A ^ nc := one_le_pow₀ hA1
  have hAn1 : A ^ (nc + 1) = A ^ nc * A := pow_succ A nc
  have h1 : Λ * c + 1 ≤ 3 * Ccov * A ^ (nc + 1) := by
    rw [hAn1]
    have e1 : Λ * c ≤ 2 * A * (Ccov * A ^ nc) := mul_le_mul hΛA hcC hc (by linarith)
    have e2 : (1 : ℝ) ≤ Ccov * (A ^ nc * A) := by
      have : (1:ℝ) ≤ A ^ nc * A := by nlinarith
      nlinarith
    nlinarith
  have h0 : 0 ≤ 32 * ((D : ℝ) + 1) * (Λ * c + 1) := by positivity
  calc (32 * ((D : ℝ) + 1) * (Λ * c + 1)) ^ (3 * D) ≤
        (32 * ((D : ℝ) + 1) * (3 * Ccov * A ^ (nc + 1))) ^ (3 * D) := by
        apply pow_le_pow_left₀ h0
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (32 * ((D : ℝ) + 1) * (3 * Ccov)) ^ (3 * D) * A ^ ((nc + 1) * (3 * D)) := by
        rw [pow_mul A (nc + 1) (3 * D), ← mul_pow]; ring

theorem ec_cubic_const_le {A Cr η θ s B₀ : ℝ} {nr : ℕ} (hA : 2 ≤ A) (hCr : 1 ≤ Cr)
    (hnr : Cr ≤ (nr : ℝ)) (hη : 0 ≤ η) (hθs : η / θ ≤ s) (hθη : 0 ≤ η / θ) (hs : 0 ≤ s)
    (hB₀ : 0 ≤ B₀) :
    10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 * (η + 27 * (B₀ * A) * (η / θ + s)) +
        64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * ((2 * A) ^ Cr * s) ≤
      (10 ^ 13 * (1 + 54 * B₀) + 13824 * B₀) * A ^ (16 + 2 * nr) * (η + s) := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hX : A ^ Cr ≤ A ^ nr := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA1 hnr
  have hX0 : 0 ≤ A ^ Cr := by positivity
  have hX2 : (A ^ Cr) ^ 2 ≤ A ^ (2 * nr) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hX0 hX 2
  have hY : (2 * A) ^ Cr ≤ A ^ (2 * nr) := by
    have h1 : (2 * A) ^ Cr ≤ (A ^ 2) ^ Cr :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
    have h2 : (A ^ 2) ^ Cr = (A ^ Cr) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le,
        ← Real.rpow_mul hA0.le, mul_comm]
    linarith
  have hP : 0 ≤ A ^ (2 * nr) := by positivity
  have hA15 : A ^ 15 * A ^ (2 * nr) * A = A ^ (16 + 2 * nr) := by ring
  have hA4 : A ^ 3 * A * A ^ (2 * nr) ≤ A ^ (16 + 2 * nr) := by
    have : A ^ 3 * A * A ^ (2 * nr) = A ^ (4 + 2 * nr) := by ring
    rw [this]
    exact pow_le_pow_right₀ hA1 (by omega)
  have t1 : 10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 * (η + 27 * (B₀ * A) * (η / θ + s)) ≤
      10 ^ 13 * (1 + 54 * B₀) * A ^ (16 + 2 * nr) * (η + s) := by
    have hin : η + 27 * (B₀ * A) * (η / θ + s) ≤ (1 + 54 * B₀) * A * (η + s) := by
      have h1 : 27 * (B₀ * A) * (η / θ + s) ≤ 27 * (B₀ * A) * (2 * s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : η ≤ A * η := by nlinarith
      nlinarith [mul_nonneg hB₀ hA0.le, mul_nonneg (mul_nonneg hB₀ hA0.le) hη]
    have hin0 : 0 ≤ η + 27 * (B₀ * A) * (η / θ + s) := by positivity
    calc 10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 * (η + 27 * (B₀ * A) * (η / θ + s)) ≤
          10 ^ 13 * A ^ 15 * A ^ (2 * nr) * (η + 27 * (B₀ * A) * (η / θ + s)) := by
          apply mul_le_mul_of_nonneg_right _ hin0
          exact mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ ≤ 10 ^ 13 * A ^ 15 * A ^ (2 * nr) * ((1 + 54 * B₀) * A * (η + s)) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 10 ^ 13 * (1 + 54 * B₀) * (A ^ 15 * A ^ (2 * nr) * A) * (η + s) := by ring
      _ = 10 ^ 13 * (1 + 54 * B₀) * A ^ (16 + 2 * nr) * (η + s) := by rw [hA15]
  have t2 : 64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * ((2 * A) ^ Cr * s) ≤
      13824 * B₀ * A ^ (16 + 2 * nr) * (η + s) := by
    have e : 64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * ((2 * A) ^ Cr * s) =
        13824 * B₀ * (A ^ 3 * A * (2 * A) ^ Cr) * s := by ring
    rw [e]
    have h1 : A ^ 3 * A * (2 * A) ^ Cr ≤ A ^ 3 * A * A ^ (2 * nr) :=
      mul_le_mul_of_nonneg_left hY (by positivity)
    have h2 : A ^ 3 * A * (2 * A) ^ Cr ≤ A ^ (16 + 2 * nr) := h1.trans hA4
    have h3 : s ≤ η + s := by linarith
    have h4 : 0 ≤ A ^ 3 * A * (2 * A) ^ Cr := by positivity
    calc 13824 * B₀ * (A ^ 3 * A * (2 * A) ^ Cr) * s ≤ 13824 * B₀ * A ^ (16 + 2 * nr) * s := by
          apply mul_le_mul_of_nonneg_right _ hs
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 13824 * B₀ * A ^ (16 + 2 * nr) * (η + s) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  calc _ ≤ 10 ^ 13 * (1 + 54 * B₀) * A ^ (16 + 2 * nr) * (η + s) +
        13824 * B₀ * A ^ (16 + 2 * nr) * (η + s) := add_le_add t1 t2
    _ = _ := by ring

/-! ## The core: all source points curved -/

theorem ec_castLE_ne {n : ℕ} (h : 7 ≤ n) {i j : Fin 7} (hij : i ≠ j) :
    Fin.castLE h i ≠ Fin.castLE h j := fun e => hij (Fin.castLE_injective h e)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- **Stage II core.** If every source point is curved (`θ ≤ qmass` of its row matrix), one
conic class carries box-wide row and cubic tests. -/
theorem ec_core (q : ℕ) (hq : 3 ≤ q) :
    ∃ Ce : ℝ, 1 ≤ Ce ∧ ∀ (a : ℝ) (b g P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η θ s Nmax Λ : ℝ),
      b.totalDegree ≤ 1 → g.totalDegree ≤ q → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → 0 ≤ η → 0 < θ → 0 < s → s ≤ 1 → 0 ≤ Nmax → 0 < Λ → Λ ≤ 2 * A →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal Λ * μ S * volume E) →
      (∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b g (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        (∀ d : Fin 3 → ℝ, |eval (Z ω) (clearedRow a b g d)| ≤ Nmax * (∑ i, |d i|) ^ 2)) →
      (∀ ω ∈ S, θ ≤ qmass (ec_rowMat a b g (Z ω))) →
      Ce * (A / s) ^ Ce * (η / θ + η) ≤ 1 →
      ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        M.IsSymm ∧ qmass M = 1 ∧ (A ^ 760)⁻¹ ≤ |M.det| ∧
        (∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ 2 * A ∧ qform M (fun k => P7 i k) = 0) ∧
        (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
          (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) ∧
        ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
          |eval z (clearedRow a b g (fun k => P7 i k))| ≤ Ce * A ^ Ce * (s * Nmax + θ) ∧
          |eval z (cubicJet (fun k => P7 i k) P)| ≤ Ce * A ^ Ce * (η + s) := by
  obtain ⟨Ccov, hCcov, hcover⟩ := exists_conic_cover_with_matrix q hq
  obtain ⟨Cr, hCr, hstate⟩ := ec_state_cubic
  obtain ⟨Cu, hCu, hunit⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 q
  -- constants
  set nc : ℕ := ⌈Ccov⌉₊ with hnc
  set nr : ℕ := ⌈Cr⌉₊ with hnr
  set B₀ : ℝ := ((q + 1 : ℕ) : ℝ) ^ 3 * ((q : ℝ) ^ 3 * Cu) with hB₀
  set D : ℕ := 2 * q + 2 with hD
  set Kr : ℝ := (32 * ((D : ℝ) + 1) * (3 * Ccov)) ^ (3 * D) with hKr
  set Kc : ℝ := 10 ^ 13 * (1 + 54 * B₀) + 13824 * B₀ with hKc
  set nfin : ℕ := (nc + 1) * (3 * D) + 16 + 2 * nr with hnfin
  have hB₀0 : 0 ≤ B₀ := by positivity
  have hKr1 : 1 ≤ Kr := by
    apply one_le_pow₀
    have : (1:ℝ) ≤ 3 * Ccov := by linarith
    have h2 : (1:ℝ) ≤ 32 * ((D : ℝ) + 1) := by
      have : (0:ℝ) ≤ D := Nat.cast_nonneg D
      linarith
    nlinarith
  have hKc1 : 1 ≤ Kc := by
    have : (0:ℝ) ≤ 54 * B₀ := by positivity
    have : (0:ℝ) ≤ 13824 * B₀ := by positivity
    nlinarith
  refine ⟨Kr * (Kc + 21) + nfin + Ccov + Cr + 1, ?_, ?_⟩
  · have : 0 ≤ Kr * (Kc + 21) := by positivity
    have : (0:ℝ) ≤ nfin := Nat.cast_nonneg _
    linarith
  intro a b g P Pk Ω _ μ _ S Z wit A η θ s Nmax Λ hb hg hP hPk hA hη hθ hs hs1 hNmax hΛ hΛA
    hPA hPkc hPk1 hpos hcap hbox hwit hcurved hsmall
  set Ce : ℝ := Kr * (Kc + 21) + nfin + Ccov + Cr + 1 with hCe
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hCe1 : 1 ≤ Ce := by
    have : 0 ≤ Kr * (Kc + 21) := by positivity
    have : (0:ℝ) ≤ nfin := Nat.cast_nonneg _
    linarith
  have hCcovCe : Ccov ≤ Ce := by
    have : 0 ≤ Kr * (Kc + 21) := by positivity
    have : (0:ℝ) ≤ nfin := Nat.cast_nonneg _
    linarith
  have hCrCe : Cr ≤ Ce := by
    have : 0 ≤ Kr * (Kc + 21) := by positivity
    have : (0:ℝ) ≤ nfin := Nat.cast_nonneg _
    linarith
  have hηθ : 0 ≤ η / θ := div_nonneg hη hθ.le
  have hX : 0 ≤ η / θ + η := by positivity
  obtain ⟨hsmallcov, -, -⟩ :=
    ec_small_consequences hCe1 (by linarith) hCcovCe hA hs hs1 hX hsmall
  obtain ⟨-, hX_Cr, hX_s⟩ :=
    ec_small_consequences hCe1 (by linarith) hCrCe hA hs hs1 hX hsmall
  have hε₁A : η / θ ≤ A ^ (-Cr) := by linarith
  have hε₁s : η / θ ≤ s := by linarith
  -- the conic cover
  obtain ⟨T, hTcard, hTprop, hTcov⟩ := hcover Pk A s (η / θ + η) hPk hPkc hA hs hs1 hX hPk1
    hsmallcov
  -- the class of a source point
  let good : Ω → (Matrix (Fin 3) (Fin 3) ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 3))) → Prop :=
    fun ω x => x ∈ T ∧ ∀ i, |qform (ec_rowConic a b g (Z ω)) (x.2 i)| ≤ s
  have hgood : ∀ ω ∈ S, ∃ x, good ω x := by
    intro ω hω
    obtain ⟨hw1, hw2, hw3, -, hw5, -⟩ := hwit ω hω
    have hm : 0 < qmass (ec_rowMat a b g (Z ω)) := hθ.trans_le (hcurved ω hω)
    obtain ⟨x, hxT, hx⟩ := hTcov (ec_rowConic a b g (Z ω)) (wit ω)
      (ec_rowConic_isSymm a b g (Z ω)) (ec_rowConic_qmass a b g (Z ω) hm) hw1 hw2
      (fun j => by
        rw [ec_qform_rowConic, abs_mul, abs_inv, abs_of_pos hm]
        have h1 := hw3 j
        have h2 : (qmass (ec_rowMat a b g (Z ω)))⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ (hcurved ω hω)
        calc _ ≤ θ⁻¹ * η := mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.mpr hθ.le)
          _ = η / θ := by ring
          _ ≤ η / θ + η := by linarith)
      (fun j => (hw5 j).trans (by linarith))
    exact ⟨x, hxT, hx⟩
  let cls : Ω → (Matrix (Fin 3) (Fin 3) ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 3))) :=
    fun ω => Classical.epsilon (good ω)
  have hcls : ∀ ω ∈ S, good ω (cls ω) := fun ω hω => Classical.epsilon_spec (hgood ω hω)
  -- the normalized test polynomials
  set ηr : ℝ := 21 * Nmax * s + θ with hηr
  set ηc : ℝ := 10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 * (η + 27 * (B₀ * A) * (η / θ + s)) +
      64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * ((2 * A) ^ Cr * s) with hηc
  have hηr0 : 0 < ηr := by positivity
  have hB₀pos : 0 < B₀ := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hηc0 : 0 < ηc := by
    have h1 : 0 ≤ 10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 * (η + 27 * (B₀ * A) * (η / θ + s)) := by
      positivity
    have h2 : 0 < 64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * ((2 * A) ^ Cr * s) := by positivity
    linarith
  let Φ : (Matrix (Fin 3) (Fin 3) ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 3))) → Fin 14 →
      MvPolynomial (Fin 3) ℝ := fun x i =>
    if h : (i : ℕ) < 7 then C ηr⁻¹ * clearedRow a b g (fun k => x.2 ⟨i, h⟩ k)
    else C ηc⁻¹ * cubicJet (fun k => x.2 ⟨(i : ℕ) - 7, by omega⟩ k) P
  have hΦ : ∀ x i, (Φ x i).totalDegree ≤ D := by
    intro x i
    simp only [Φ]
    split_ifs with h
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact ec_totalDegree_clearedRow q a b g hb hg _
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact ec_totalDegree_cubicJet q P hP _
  -- the tests at every source point
  have htest : ∀ ω ∈ S, ∀ i, |eval (Z ω) (Φ (cls ω) i)| ≤ 1 := by
    intro ω hω i
    obtain ⟨hxT, hxq⟩ := hcls ω hω
    obtain ⟨hw1, hw2, hw3, hw4, -, hw6⟩ := hwit ω hω
    obtain ⟨-, -, -, hxnorm, hxdet⟩ := hTprop _ hxT
    have hm : 0 < qmass (ec_rowMat a b g (Z ω)) := hθ.trans_le (hcurved ω hω)
    have hNle : qmass (ec_rowMat a b g (Z ω)) ≤ 21 * Nmax := by
      apply ec_qmass_le_of_qform _ (ec_rowMat_isSymm a b g (Z ω))
      intro d
      rw [← ec_eval_clearedRow]
      exact hw6 d
    simp only [Φ]
    split_ifs with h
    · -- row test
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hηr0, inv_mul_le_iff₀ hηr0, mul_one]
      rw [ec_eval_clearedRow]
      have hq1 := hxq ⟨i, h⟩
      have e : qform (ec_rowMat a b g (Z ω)) (fun k => (cls ω).2 ⟨i, h⟩ k) =
          qmass (ec_rowMat a b g (Z ω)) *
            qform (ec_rowConic a b g (Z ω)) ((cls ω).2 ⟨i, h⟩) := by
        rw [ec_rowConic, ec_qform_smul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
      rw [e, abs_mul, abs_of_pos hm]
      calc qmass (ec_rowMat a b g (Z ω)) * |qform (ec_rowConic a b g (Z ω)) ((cls ω).2 ⟨i, h⟩)|
          ≤ (21 * Nmax) * s := mul_le_mul hNle hq1 (abs_nonneg _) (by positivity)
        _ ≤ ηr := by rw [hηr]; nlinarith
    · -- cubic test
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hηc0, inv_mul_le_iff₀ hηc0, mul_one]
      set j : Fin 7 := ⟨(i : ℕ) - 7, by omega⟩ with hj
      set y := Z ω with hy
      have hyb : y ∈ Icc (0 : Fin 3 → ℝ) 1 := hbox ω hω
      set F := ec_cubicForm P y with hF
      have hFhom : F.IsHomogeneous 3 := ec_cubicForm_isHomogeneous P y
      have hB : ∀ i' j' k', |eval y (pderiv i' (pderiv j' (pderiv k' P)))| ≤ B₀ * A := by
        intro i' j' k'
        have := ec_third_partial_le q Cu hCu hunit P hP A hA0.le hPA y hyb i' j' k'
        calc _ ≤ ((q + 1 : ℕ) : ℝ) ^ 3 * ((q : ℝ) ^ 3 * Cu) * A := this
          _ = B₀ * A := by rw [hB₀]
      have hFc : ∀ m, |F.coeff m| ≤ 27 * (B₀ * A) := ec_coeff_cubicForm_le P y _ hB
      have hE0 : 0 ≤ 27 * (B₀ * A) := by positivity
      rw [← ec_eval_cubicForm]
      by_cases hsc : s ≤ (2 * A) ^ (-Cr)
      · -- small class resolution: transfer along the conic
        have h7 : 7 ≤ 2 * q + 2 := by omega
        let d7 : Fin 7 → EuclideanSpace ℝ (Fin 3) := fun i => wit ω (Fin.castLE h7 i)
        have hd7 : ∀ i, d7 i 0 = 1 ∧ ‖d7 i‖ ≤ A := fun i => hw1 _
        have hd7det : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
            A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![d7 i, d7 j, d7 k] r) t)| :=
          fun i j k hij hik hjk => hw2 _ _ _ (ec_castLE_ne h7 hij) (ec_castLE_ne h7 hik)
            (ec_castLE_ne h7 hjk)
        have hqd7 : ∀ i, |qform (ec_rowConic a b g y) (d7 i)| ≤ η / θ := by
          intro i'
          rw [ec_qform_rowConic, abs_mul, abs_inv, abs_of_pos hm]
          have h1 := hw3 (Fin.castLE h7 i')
          have h2 : (qmass (ec_rowMat a b g (Z ω)))⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ (hcurved ω hω)
          calc _ ≤ θ⁻¹ * η := mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.mpr hθ.le)
            _ = η / θ := by ring
        have hFd7 : ∀ i, |eval (⇑(d7 i)) F| ≤ η := by
          intro i'
          rw [hF, ec_eval_cubicForm]
          exact hw4 _
        have hxd : ∀ i, (cls ω).2 i 0 = 1 ∧ ‖(cls ω).2 i‖ ≤ 2 * A :=
          fun i' => ⟨(hxnorm i').1, (hxnorm i').2.1⟩
        have hres := hstate A (ec_rowConic a b g y) d7 (cls ω).2 F (η / θ) s η (27 * (B₀ * A))
          hA (ec_rowConic_isSymm a b g y) (ec_rowConic_qmass a b g y hm) hd7 hd7det hqd7 hFhom
          hE0 hFc hη hFd7 hxd hxdet hxq hηθ hε₁A hs.le hsc j
        have h2 : 0 ≤ 64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * ((2 * A) ^ Cr * s) := by positivity
        calc |eval (⇑((cls ω).2 j)) F| ≤ 10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 *
              (η + 27 * (B₀ * A) * (η / θ + s)) := hres
          _ ≤ ηc := by rw [hηc]; linarith
      · -- large class resolution: the direct coefficient bound suffices
        replace hsc := lt_of_not_ge hsc
        have hFdeg : F.totalDegree ≤ 3 := hFhom.totalDegree_le
        have hxj : ∀ k, |(⇑((cls ω).2 j) : Fin 3 → ℝ) k| ≤ 2 * A :=
          fun k => (ec_euclid_coord_le _ k).trans (hxnorm j).2.1
        have hdir := abs_eval_le_of_coeff 3 F hFdeg hE0 (by linarith) hFc _ hxj
        have hYs : 1 ≤ (2 * A) ^ Cr * s := by
          have hpos2 : 0 < (2 * A) ^ Cr := Real.rpow_pos_of_pos (by linarith) _
          have := mul_lt_mul_of_pos_left hsc hpos2
          rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero] at this
          linarith
        have h1 : 0 ≤ 10 ^ 13 * A ^ 15 * (A ^ Cr) ^ 2 * (η + 27 * (B₀ * A) * (η / θ + s)) := by
          positivity
        have h64 : ((3 + 1 : ℕ) : ℝ) ^ 3 = 64 := by norm_num
        rw [h64] at hdir
        calc |eval (⇑((cls ω).2 j)) F| ≤ 64 * (2 * A) ^ 3 * (27 * (B₀ * A)) := hdir
          _ = 64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * 1 := by ring
          _ ≤ 64 * (2 * A) ^ 3 * (27 * (B₀ * A)) * ((2 * A) ^ Cr * s) :=
              mul_le_mul_of_nonneg_left hYs (by positivity)
          _ ≤ ηc := by rw [hηc]; linarith
  -- the class Remez step
  obtain ⟨t, htT, -, hbound⟩ := exists_class_remez μ S hpos Z Λ hΛ hcap hbox T cls
    (fun ω hω => (hcls ω hω).1) D 14 Φ hΦ 1 zero_le_one htest
  obtain ⟨hM1, hM2, hM3, hM4, hM5⟩ := hTprop t htT
  refine ⟨t.1, t.2, hM1, hM2, hM3, fun i => hM4 i, hM5, ?_⟩
  -- numerics
  have hcard0 : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  have hcardle : (T.card : ℝ) ≤ Ccov * A ^ nc :=
    hTcard.trans (mul_le_mul_of_nonneg_left (ec_rpow_le_pow_ceil hA1 Ccov) (by linarith))
  have hRm := ec_remez_le (D := D) (nc := nc) hΛ.le hΛA hcard0 hcardle hCcov hA
  set Rm : ℝ := (32 * ((D : ℝ) + 1) * (Λ * T.card + 1)) ^ (3 * D) with hRmdef
  have hRm0 : 0 ≤ Rm := by positivity
  have hpowCe : A ^ nfin ≤ A ^ Ce := by
    apply ec_pow_le_rpow hA1
    have : 0 ≤ Kr * (Kc + 21) := by positivity
    linarith
  have hpowCe' : A ^ ((nc + 1) * (3 * D)) ≤ A ^ nfin := pow_le_pow_right₀ hA1 (by omega)
  have hKCe : Kr * (Kc + 21) ≤ Ce := by
    have : (0:ℝ) ≤ nfin := Nat.cast_nonneg _
    linarith
  have hACe0 : 0 ≤ A ^ Ce := by positivity
  intro z hz i
  constructor
  · have hb1 := hbound ⟨i, by omega⟩ z hz
    simp only [Φ, show ((⟨i, by omega⟩ : Fin 14) : ℕ) < 7 from i.isLt, dite_true] at hb1
    rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hηr0, inv_mul_le_iff₀ hηr0, mul_one] at hb1
    have e7 : (⟨((⟨i, by omega⟩ : Fin 14) : ℕ), i.isLt⟩ : Fin 7) = i := Fin.ext rfl
    rw [e7] at hb1
    calc |eval z (clearedRow a b g (fun k => t.2 i k))| ≤ ηr * Rm := hb1
      _ ≤ (21 * (s * Nmax + θ)) * (Kr * A ^ ((nc + 1) * (3 * D))) := by
          apply mul_le_mul _ hRm hRm0 (by positivity)
          rw [hηr]; linarith only [hθ]
      _ ≤ (21 * (s * Nmax + θ)) * (Kr * A ^ Ce) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (hpowCe'.trans hpowCe) (by linarith)
      _ = (21 * Kr) * A ^ Ce * (s * Nmax + θ) := by ring
      _ ≤ Ce * A ^ Ce * (s * Nmax + θ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hACe0
          rw [mul_comm (21 : ℝ) Kr]
          refine le_trans ?_ hKCe
          exact mul_le_mul_of_nonneg_left (by linarith only [hKc1]) (zero_le_one.trans hKr1)
  · have hb2 := hbound ⟨i + 7, by omega⟩ z hz
    have hn7 : ¬ (((⟨i + 7, by omega⟩ : Fin 14) : ℕ) < 7) := by simp
    simp only [Φ, hn7, dite_false] at hb2
    rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hηc0, inv_mul_le_iff₀ hηc0, mul_one] at hb2
    have e7 : (⟨((⟨i + 7, by omega⟩ : Fin 14) : ℕ) - 7, by simp⟩ : Fin 7) = i := by
      ext; simp
    rw [e7] at hb2
    have hηcle := ec_cubic_const_le (A := A) (Cr := Cr) (η := η) (θ := θ) (s := s) (B₀ := B₀)
      (nr := nr) hA hCr (Nat.le_ceil Cr) hη hε₁s hηθ hs.le hB₀0
    rw [← hηc] at hηcle
    calc |eval z (cubicJet (fun k => t.2 i k) P)| ≤ ηc * Rm := hb2
      _ ≤ (Kc * A ^ (16 + 2 * nr) * (η + s)) * (Kr * A ^ ((nc + 1) * (3 * D))) :=
          mul_le_mul hηcle hRm hRm0 (by positivity)
      _ = (Kr * Kc) * A ^ nfin * (η + s) := by rw [hnfin]; ring
      _ ≤ Ce * A ^ Ce * (η + s) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul _ hpowCe (by positivity) (by linarith)
          refine le_trans ?_ hKCe
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (zero_le_one.trans hKr1)

/-- **Stage II (`engine_classes`)**, under the curvature hypothesis: at every source point the
cleared-row quadratic form reaches `θ` on some `ℓ¹`-unit direction. -/
theorem engine_classes (q : ℕ) (hq : 3 ≤ q) :
    ∃ Ce : ℝ, 1 ≤ Ce ∧ ∀ (a : ℝ) (b g P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η θ s Nmax : ℝ),
      b.totalDegree ≤ 1 → g.totalDegree ≤ q → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 ≤ η → 0 < θ → 0 < s → s ≤ 1 → 0 ≤ Nmax →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b g (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        (∀ d : Fin 3 → ℝ, |eval (Z ω) (clearedRow a b g d)| ≤ Nmax * (∑ i, |d i|) ^ 2)) →
      (∀ ω ∈ S, ∃ d : Fin 3 → ℝ, (∑ i, |d i|) = 1 ∧
        θ ≤ |eval (Z ω) (clearedRow a b g d)|) →
      Ce * (A / s) ^ Ce * (η / θ + η) ≤ 1 →
      ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        M.IsSymm ∧ qmass M = 1 ∧ (A ^ 760)⁻¹ ≤ |M.det| ∧
        (∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ 2 * A ∧ qform M (fun k => P7 i k) = 0) ∧
        (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
          (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) ∧
        ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
          |eval z (clearedRow a b g (fun k => P7 i k))| ≤ Ce * A ^ Ce * (s * Nmax + θ) ∧
          |eval z (cubicJet (fun k => P7 i k) P)| ≤ Ce * A ^ Ce * (η + s) := by
  obtain ⟨Ce, hCe, hcore⟩ := ec_core q hq
  refine ⟨Ce, hCe, ?_⟩
  intro a b g P Pk Ω _ μ _ S Z wit A η θ s Nmax hb hg hP hPk hA _ hη hθ hs hs1 hNmax hPA hPkc
    hPk1 hpos hcap hbox hwit hcurv hsmall
  refine hcore a b g P Pk μ S Z wit A η θ s Nmax A hb hg hP hPk hA hη hθ hs hs1 hNmax
    (by linarith) (by linarith) hPA hPkc hPk1 hpos hcap hbox hwit ?_ hsmall
  intro ω hω
  obtain ⟨d, hd1, hdθ⟩ := hcurv ω hω
  have h := ec_abs_qform_le (ec_rowMat a b g (Z ω)) d
  rw [← ec_eval_clearedRow, hd1, one_pow, mul_one] at h
  linarith

/-! ## The dichotomy: curved class or flat rows -/

/-- The six test directions `e₀, e₁, e₂, e₀+e₁, e₀+e₂, e₁+e₂`. -/
def ec_sixDir : Fin 6 → Fin 3 → ℝ :=
  ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1,
    Pi.single 0 1 + Pi.single 1 1, Pi.single 0 1 + Pi.single 2 1,
    Pi.single 1 1 + Pi.single 2 1]

theorem ec_sixDir_l1 (i : Fin 6) : (∑ k, |ec_sixDir i k|) ≤ 2 := by
  fin_cases i <;> simp [ec_sixDir, Fin.sum_univ_three, Pi.single_apply] <;> norm_num

/-- A symmetric matrix whose quadratic form is at most `K` on the six test directions has mass
at most `12 K`. -/
theorem ec_qmass_le_of_six (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.IsSymm) (K : ℝ)
    (hK : ∀ i, |qform N (ec_sixDir i)| ≤ K) : qmass N ≤ 12 * K := by
  have hsym (i j : Fin 3) : N j i = N i j := by
    have := congrFun (congrFun hN i) j
    simpa [Matrix.transpose_apply] using this
  have q0 : qform N (ec_sixDir 0) = N 0 0 := by
    simp [qform, ec_sixDir, Fin.sum_univ_three, Pi.single_apply]
  have q1 : qform N (ec_sixDir 1) = N 1 1 := by
    simp [qform, ec_sixDir, Fin.sum_univ_three, Pi.single_apply]
  have q2 : qform N (ec_sixDir 2) = N 2 2 := by
    simp [qform, ec_sixDir, Fin.sum_univ_three, Pi.single_apply]
  have q3 : qform N (ec_sixDir 3) = N 0 0 + N 1 1 + 2 * N 0 1 := by
    simp [qform, ec_sixDir, Fin.sum_univ_three, Pi.single_apply]
    linarith [hsym 0 1]
  have q4 : qform N (ec_sixDir 4) = N 0 0 + N 2 2 + 2 * N 0 2 := by
    simp [qform, ec_sixDir, Fin.sum_univ_three, Pi.single_apply]
    linarith [hsym 0 2]
  have q5 : qform N (ec_sixDir 5) = N 1 1 + N 2 2 + 2 * N 1 2 := by
    simp [qform, ec_sixDir, Fin.sum_univ_three, Pi.single_apply]
    linarith [hsym 1 2]
  have h0 := hK 0
  have h1 := hK 1
  have h2 := hK 2
  have h3 := hK 3
  have h4 := hK 4
  have h5 := hK 5
  rw [q0] at h0
  rw [q1] at h1
  rw [q2] at h2
  rw [q3] at h3
  rw [q4] at h4
  rw [q5] at h5
  have off (x y z : ℝ) (hx : |x| ≤ K) (hy : |y| ≤ K) (hz : |x + y + 2 * z| ≤ K) :
      |z| ≤ 3 / 2 * K := by
    rw [abs_le] at hx hy hz ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  have a01 := off _ _ _ h0 h1 h3
  have a02 := off _ _ _ h0 h2 h4
  have a12 := off _ _ _ h1 h2 h5
  unfold qmass
  simp only [Fin.sum_univ_three]
  rw [hsym 0 1, hsym 0 2, hsym 1 2]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Stage II, dichotomy form.** Without any curvature hypothesis: either one conic class
carries the box-wide row and cubic tests, or the cleared-row quadratic form is small in every
direction on the whole box. -/
theorem engine_classes_dichotomy (q : ℕ) (hq : 3 ≤ q) :
    ∃ Ce : ℝ, 1 ≤ Ce ∧ ∀ (a : ℝ) (b g P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η θ s Nmax : ℝ),
      b.totalDegree ≤ 1 → g.totalDegree ≤ q → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 ≤ η → 0 < θ → 0 < s → s ≤ 1 → 0 ≤ Nmax →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b g (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        (∀ d : Fin 3 → ℝ, |eval (Z ω) (clearedRow a b g d)| ≤ Nmax * (∑ i, |d i|) ^ 2)) →
      Ce * (A / s) ^ Ce * (η / θ + η) ≤ 1 →
      (∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        M.IsSymm ∧ qmass M = 1 ∧ (A ^ 760)⁻¹ ≤ |M.det| ∧
        (∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ 2 * A ∧ qform M (fun k => P7 i k) = 0) ∧
        (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
          (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) ∧
        ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
          |eval z (clearedRow a b g (fun k => P7 i k))| ≤ Ce * A ^ Ce * (s * Nmax + θ) ∧
          |eval z (cubicJet (fun k => P7 i k) P)| ≤ Ce * A ^ Ce * (η + s)) ∨
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ d : Fin 3 → ℝ,
        |eval z (clearedRow a b g d)| ≤ Ce * A ^ Ce * θ * (∑ i, |d i|) ^ 2) := by
  obtain ⟨Ce₀, hCe₀, hcore⟩ := ec_core q hq
  set D : ℕ := 2 * q + 2 with hD
  set Kf : ℝ := 48 * (96 * ((D : ℝ) + 1)) ^ (3 * D) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  refine ⟨Ce₀ + Kf + (3 * D : ℕ), by
    have : (0:ℝ) ≤ ((3 * D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith, ?_⟩
  intro a b g P Pk Ω _ μ _ S Z wit A η θ s Nmax hb hg hP hPk hA ha hη hθ hs hs1 hNmax hPA hPkc
    hPk1 hpos hcap hbox hwit hsmall
  set Ce : ℝ := Ce₀ + Kf + (3 * D : ℕ) with hCe
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hD0 : (0:ℝ) ≤ ((3 * D : ℕ) : ℝ) := Nat.cast_nonneg _
  have hCe1 : 1 ≤ Ce := by linarith
  have hX : 0 ≤ η / θ + η := by positivity
  have hsmall₀ : Ce₀ * (A / s) ^ Ce₀ * (η / θ + η) ≤ 1 :=
    (ec_small_consequences hCe1 (by linarith) (by linarith) hA hs hs1 hX hsmall).1
  have hpowmono : A ^ Ce₀ ≤ A ^ Ce := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  -- split the source into curved and flat points
  set Sc : Set Ω := {ω | ω ∈ S ∧ θ ≤ qmass (ec_rowMat a b g (Z ω))} with hSc
  set Sf : Set Ω := {ω | ω ∈ S ∧ qmass (ec_rowMat a b g (Z ω)) < θ} with hSf
  have hScS : Sc ⊆ S := fun ω h => h.1
  have hSfS : Sf ⊆ S := fun ω h => h.1
  have hsplit : μ S ≤ μ Sc + μ Sf := by
    have hsub : S ⊆ Sc ∪ Sf := by
      intro ω hω
      by_cases h : θ ≤ qmass (ec_rowMat a b g (Z ω))
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr ⟨hω, lt_of_not_ge h⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hcapsub (S' : Set Ω) (hS' : S' ⊆ S) (h2 : μ S ≤ 2 * μ S') :
      ∀ E, MeasurableSet E → μ (S' ∩ Z ⁻¹' E) ≤ ENNReal.ofReal (2 * A) * μ S' * volume E := by
    intro E hE
    calc μ (S' ∩ Z ⁻¹' E) ≤ μ (S ∩ Z ⁻¹' E) := measure_mono (inter_subset_inter_left _ hS')
      _ ≤ ENNReal.ofReal A * μ S * volume E := hcap E hE
      _ ≤ ENNReal.ofReal A * (2 * μ S') * volume E := by gcongr
      _ = ENNReal.ofReal (2 * A) * μ S' * volume E := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
          simp only [ENNReal.ofReal_ofNat]
          ring
  have hpossub (S' : Set Ω) (h2 : μ S ≤ 2 * μ S') : μ S' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact hpos (nonpos_iff_eq_zero.mp h2)
  by_cases hc : μ S ≤ 2 * μ Sc
  · -- curved points carry half the mass
    left
    obtain ⟨M, P7, h1, h2, h3, h4, h5, h6⟩ := hcore a b g P Pk μ Sc Z wit A η θ s Nmax (2 * A)
      hb hg hP hPk hA hη hθ hs hs1 hNmax (by linarith) le_rfl hPA hPkc hPk1 (hpossub Sc hc)
      (hcapsub Sc hScS hc) (fun ω hω => hbox ω hω.1) (fun ω hω => hwit ω hω.1)
      (fun ω hω => hω.2) hsmall₀
    refine ⟨M, P7, h1, h2, h3, h4, h5, fun z hz i => ⟨?_, ?_⟩⟩
    · refine (h6 z hz i).1.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith) hpowmono (by positivity) (by linarith)
    · refine (h6 z hz i).2.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith) hpowmono (by positivity) (by linarith)
  · -- flat points carry half the mass
    right
    have hf : μ S ≤ 2 * μ Sf := by
      by_contra h3
      have h2 : 2 * μ Sc < μ S := lt_of_not_ge hc
      have h3' : 2 * μ Sf < μ S := lt_of_not_ge h3
      have hlt : 2 * μ Sc + 2 * μ Sf < μ S + μ S := ENNReal.add_lt_add h2 h3'
      have hle : μ S + μ S ≤ 2 * μ Sc + 2 * μ Sf := by
        rw [← two_mul, ← mul_add]
        gcongr
      exact lt_irrefl _ (hle.trans_lt hlt)
    set ηf : ℝ := 4 * θ with hηf
    have hηf0 : 0 < ηf := by positivity
    let Φ : Unit → Fin 6 → MvPolynomial (Fin 3) ℝ := fun _ i =>
      C ηf⁻¹ * clearedRow a b g (ec_sixDir i)
    have hΦ : ∀ x i, (Φ x i).totalDegree ≤ D := by
      intro x i
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact ec_totalDegree_clearedRow q a b g hb hg _
    have htest : ∀ ω ∈ Sf, ∀ i, |eval (Z ω) (Φ () i)| ≤ 1 := by
      intro ω hω i
      simp only [Φ]
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hηf0, inv_mul_le_iff₀ hηf0, mul_one,
        ec_eval_clearedRow]
      have hq1 := ec_abs_qform_le (ec_rowMat a b g (Z ω)) (ec_sixDir i)
      have hl := ec_sixDir_l1 i
      have hl0 : 0 ≤ ∑ k, |ec_sixDir i k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      have hsq : (∑ k, |ec_sixDir i k|) ^ 2 ≤ 4 := by nlinarith
      have hm0 : 0 ≤ qmass (ec_rowMat a b g (Z ω)) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
      calc _ ≤ qmass (ec_rowMat a b g (Z ω)) * (∑ k, |ec_sixDir i k|) ^ 2 := hq1
        _ ≤ θ * 4 := mul_le_mul hω.2.le hsq (by positivity) hθ.le
        _ = ηf := by rw [hηf]; ring
    obtain ⟨t, -, -, hbound⟩ := exists_class_remez μ Sf (hpossub Sf hf) Z (2 * A) (by linarith)
      (hcapsub Sf hSfS hf) (fun ω hω => hbox ω hω.1) ({()} : Finset Unit) (fun _ => ())
      (fun _ _ => Finset.mem_singleton_self _) D 6 Φ hΦ 1 zero_le_one htest
    -- the Remez constant
    have hcard : (({()} : Finset Unit).card : ℝ) = 1 := by simp
    rw [hcard] at hbound
    set Rm : ℝ := (32 * ((D : ℝ) + 1) * (2 * A * 1 + 1)) ^ (3 * D) with hRm
    have hRmle : Rm ≤ (96 * ((D : ℝ) + 1)) ^ (3 * D) * A ^ (3 * D) := by
      rw [hRm, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have : (2 * A * 1 + 1) ≤ 3 * A := by linarith
      have h0 : (0:ℝ) ≤ 32 * ((D : ℝ) + 1) := by positivity
      nlinarith
    intro z hz d
    have hrow : ∀ i, |qform (ec_rowMat a b g z) (ec_sixDir i)| ≤ ηf * Rm := by
      intro i
      have h := hbound i z hz
      simp only [Φ, mul_one] at h
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hηf0, inv_mul_le_iff₀ hηf0,
        ec_eval_clearedRow] at h
      exact h
    have hmass := ec_qmass_le_of_six (ec_rowMat a b g z) (ec_rowMat_isSymm a b g z) _ hrow
    have hq := ec_abs_qform_le (ec_rowMat a b g z) d
    rw [← ec_eval_clearedRow] at hq
    have hd0 : 0 ≤ (∑ i, |d i|) ^ 2 := by positivity
    have hpowD : A ^ (3 * D) ≤ A ^ Ce := by
      apply ec_pow_le_rpow hA1
      have : (0:ℝ) ≤ Kf := hKf0
      linarith
    calc |eval z (clearedRow a b g d)| ≤ qmass (ec_rowMat a b g z) * (∑ i, |d i|) ^ 2 := hq
      _ ≤ (12 * (ηf * Rm)) * (∑ i, |d i|) ^ 2 := mul_le_mul_of_nonneg_right hmass hd0
      _ = 48 * Rm * θ * (∑ i, |d i|) ^ 2 := by rw [hηf]; ring
      _ ≤ 48 * ((96 * ((D : ℝ) + 1)) ^ (3 * D) * A ^ (3 * D)) * θ * (∑ i, |d i|) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hd0
          apply mul_le_mul_of_nonneg_right _ hθ.le
          linarith
      _ = Kf * A ^ (3 * D) * θ * (∑ i, |d i|) ^ 2 := by rw [hKf]; ring
      _ ≤ Ce * A ^ Ce * θ * (∑ i, |d i|) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hd0
          apply mul_le_mul_of_nonneg_right _ hθ.le
          apply mul_le_mul _ hpowD (by positivity) (by linarith)
          linarith

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
