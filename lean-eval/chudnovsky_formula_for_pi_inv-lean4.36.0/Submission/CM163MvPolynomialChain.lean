import Submission.CM163ModularAction

set_option warningAsError false

noncomputable section

open Complex Function MvPolynomial UpperHalfPlane
open scoped Manifold

namespace CM163Certificate

local notation "D" => Derivative.normalizedDerivOfComplex

def mvEval (x y : ℍ → ℂ) (p : MvPolynomial (Fin 2) Int) : ℍ → ℂ :=
  fun z ↦ MvPolynomial.eval₂ (Int.castRingHom ℂ)
    (Degree41Analytic.complexVariable (x z) (y z)) p

@[simp] theorem mvEval_C (x y : ℍ → ℂ) (a : Int) :
    mvEval x y (MvPolynomial.C a) = fun _ ↦ (a : ℂ) := by
  ext z
  rw [mvEval, MvPolynomial.eval₂_C]
  rfl

@[simp] theorem mvEval_zero (x y : ℍ → ℂ) :
    mvEval x y 0 = 0 := by
  ext z
  simp [mvEval]

@[simp] theorem mvEval_add (x y : ℍ → ℂ)
    (p q : MvPolynomial (Fin 2) Int) :
    mvEval x y (p + q) = mvEval x y p + mvEval x y q := by
  ext z
  simp [mvEval]

@[simp] theorem mvEval_mul_X (x y : ℍ → ℂ)
    (p : MvPolynomial (Fin 2) Int) (i : Fin 2) :
    mvEval x y (p * MvPolynomial.X i) =
      mvEval x y p * (if i = 0 then x else y) := by
  ext z
  fin_cases i <;>
    simp [mvEval, Degree41Analytic.complexVariable]

@[simp] theorem mvEval_mul_X_zero (x y : ℍ → ℂ)
    (p : MvPolynomial (Fin 2) Int) :
    mvEval x y (p * MvPolynomial.X 0) = mvEval x y p * x := by
  simp [mvEval_mul_X]

@[simp] theorem mvEval_mul_X_one (x y : ℍ → ℂ)
    (p : MvPolynomial (Fin 2) Int) :
    mvEval x y (p * MvPolynomial.X 1) = mvEval x y p * y := by
  simp [mvEval_mul_X]

theorem pderiv_zero_one_comm (p : MvPolynomial (Fin 2) Int) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      fin_cases i <;>
        simp [MvPolynomial.pderiv_X, hp] <;> ring

/-- Chain rule for a two-variable integer polynomial under the normalized
upper-half-plane derivative. -/
theorem mvEval_mdifferentiable_and_D (x y : ℍ → ℂ)
    (hx : MDiff x) (hy : MDiff y) (p : MvPolynomial (Fin 2) Int) :
    MDiff (mvEval x y p) ∧
      D (mvEval x y p) = fun z ↦
        mvEval x y (MvPolynomial.pderiv 0 p) z * D x z +
          mvEval x y (MvPolynomial.pderiv 1 p) z * D y z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      constructor
      · rw [mvEval_C]
        exact mdifferentiable_const
      · ext z
        rw [mvEval_C]
        simp
  | add p q hp hq =>
      rcases hp with ⟨hpDiff, hpD⟩
      rcases hq with ⟨hqDiff, hqD⟩
      constructor
      · rw [mvEval_add]
        exact hpDiff.add hqDiff
      · rw [mvEval_add,
          Derivative.normalizedDerivOfComplex_add _ _ hpDiff hqDiff,
          hpD, hqD]
        ext z
        simp [map_add]
        ring
  | mul_X p i hp =>
      rcases hp with ⟨hpDiff, hpD⟩
      fin_cases i <;> simp only at *
      · constructor
        · rw [mvEval_mul_X]
          simp only [Fin.isValue, Fin.zero_eta, ite_eq_left]
          exact hpDiff.mul hx
        · rw [mvEval_mul_X]
          simp only [Fin.isValue, Fin.zero_eta, ite_eq_left]
          rw [Derivative.normalizedDerivOfComplex_mul _ _ hpDiff hx, hpD]
          ext z
          simp [MvPolynomial.pderiv_X, mvEval,
            Degree41Analytic.complexVariable]
          ring
      · constructor
        · rw [mvEval_mul_X]
          exact hpDiff.mul hy
        · rw [mvEval_mul_X]
          rw [ite_eq_right (by decide)]
          rw [Derivative.normalizedDerivOfComplex_mul _ _ hpDiff hy, hpD]
          ext z
          simp [MvPolynomial.pderiv_X, mvEval,
            Degree41Analytic.complexVariable]
          ring

/-- The twice-differentiated two-variable chain rule. -/
theorem mvEval_D2 (x y : ℍ → ℂ) (hx : MDiff x) (hy : MDiff y)
    (p : MvPolynomial (Fin 2) Int) :
    D (D (mvEval x y p)) = fun z ↦
      mvEval x y (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) z *
          (D x z) ^ 2 +
        2 * mvEval x y (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p)) z *
          D x z * D y z +
        mvEval x y (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p)) z *
          (D y z) ^ 2 +
        mvEval x y (MvPolynomial.pderiv 0 p) z * D (D x) z +
        mvEval x y (MvPolynomial.pderiv 1 p) z * D (D y) z := by
  have hp := mvEval_mdifferentiable_and_D x y hx hy p
  have hpx := mvEval_mdifferentiable_and_D x y hx hy
    (MvPolynomial.pderiv 0 p)
  have hpy := mvEval_mdifferentiable_and_D x y hx hy
    (MvPolynomial.pderiv 1 p)
  have hDx := Derivative.normalizedDerivOfComplex_mdifferentiable hx
  have hDy := Derivative.normalizedDerivOfComplex_mdifferentiable hy
  have hfirst := hp.2
  change D (mvEval x y p) =
      mvEval x y (MvPolynomial.pderiv 0 p) * D x +
        mvEval x y (MvPolynomial.pderiv 1 p) * D y at hfirst
  have h := congrArg D hfirst
  rw [Derivative.normalizedDerivOfComplex_add _ _
      (hpx.1.mul hDx) (hpy.1.mul hDy),
    Derivative.normalizedDerivOfComplex_mul _ _ hpx.1 hDx,
    Derivative.normalizedDerivOfComplex_mul _ _ hpy.1 hDy,
    hpx.2, hpy.2] at h
  rw [h]
  ext z
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [pderiv_zero_one_comm]
  ring

end CM163Certificate
