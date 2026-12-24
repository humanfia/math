module

public import CrouzeixConjecture.Spectrum

@[expose] public section

noncomputable section

open scoped Matrix

namespace CrouzeixConjecture

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation by a unit, regarded as an algebra automorphism.  This is the
matrix change-of-basis map used in the manuscript. -/
def innerConjugation (u : (SquareMatrix n)ˣ) :
    SquareMatrix n ≃ₐ[ℂ] SquareMatrix n where
  toFun A := u.val * A * u.inv
  invFun A := u.inv * A * u.val
  left_inv A := by
    simp only [mul_assoc]
    rw [u.inv_val, mul_one, ← mul_assoc, u.inv_val, one_mul]
  right_inv A := by
    simp only [mul_assoc]
    rw [u.val_inv, mul_one, ← mul_assoc, u.val_inv, one_mul]
  map_add' A B := by rw [mul_add, add_mul]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc u.inv u.val (B * u.inv), u.inv_val, one_mul]
  commutes' z := by
    rw [← Algebra.commutes z (u : SquareMatrix n), mul_assoc, u.val_inv, mul_one]

/-- Explicit simple-spectrum diagonalization data: the matrix is similar to a
diagonal matrix whose diagonal entries are pairwise distinct. -/
structure SimpleDiagonalization (B : SquareMatrix n) where
  eigenvalues : n → ℂ
  changeBasis : (SquareMatrix n)ˣ
  eq_conjugate : B = innerConjugation changeBasis (Matrix.diagonal eigenvalues)
  eigenvalues_injective : Function.Injective eigenvalues

/-- Every diagonal entry in an explicit diagonalization belongs to the matrix spectrum. -/
theorem SimpleDiagonalization.eigenvalue_mem_matrixSpectrum
    {B : SquareMatrix n} (hB : SimpleDiagonalization B) (i : n) :
    hB.eigenvalues i ∈ matrixSpectrum B := (by
  let D := Matrix.diagonal hB.eigenvalues
  have hchar : B.charpoly = D.charpoly := by
    calc
      B.charpoly = (innerConjugation hB.changeBasis D).charpoly :=
        congrArg Matrix.charpoly hB.eq_conjugate
      _ = (hB.changeBasis.val * D * hB.changeBasis.inv).charpoly := rfl
      _ = (hB.changeBasis.val * (D * hB.changeBasis.inv)).charpoly := by
        rw [mul_assoc]
      _ = ((D * hB.changeBasis.inv) * hB.changeBasis.val).charpoly :=
        Matrix.charpoly_mul_comm _ _
      _ = (D * (hB.changeBasis.inv * hB.changeBasis.val)).charpoly := by
        rw [mul_assoc]
      _ = D.charpoly := by
        rw [hB.changeBasis.inv_val, mul_one]
  have hroot : D.charpoly.IsRoot (hB.eigenvalues i) := by
    rw [Matrix.charpoly_diagonal]
    exact (Polynomial.isRoot_prod Finset.univ
      (fun j ↦ Polynomial.X - Polynomial.C (hB.eigenvalues j))
      (hB.eigenvalues i)).mpr ⟨i, Finset.mem_univ i, by simp⟩
  have hBroot : B.charpoly.IsRoot (hB.eigenvalues i) := by
    rw [hchar]
    exact hroot
  unfold matrixSpectrum
  rw [spectrum.mem_iff]
  intro hunit
  rw [Matrix.isUnit_iff_isUnit_det] at hunit
  have hAlg : algebraMap ℂ (SquareMatrix n) (hB.eigenvalues i) =
      Matrix.scalar n (hB.eigenvalues i) := by
    rw [Matrix.algebraMap_eq_diagonal]
    ext j k
    simp [Matrix.scalar, Matrix.diagonal]
  have hzero : (Matrix.scalar n (hB.eigenvalues i) - B).det = 0 := by
    rw [← Matrix.eval_charpoly B (hB.eigenvalues i)]
    exact hBroot
  have hdetzero : (algebraMap ℂ (SquareMatrix n) (hB.eigenvalues i) - B).det = 0 := by
    rw [hAlg]
    exact hzero
  rw [hdetzero] at hunit
  exact not_isUnit_zero hunit
  )
theorem polynomialEval_diagonal (p : Polynomial ℂ) (nodes : n → ℂ) :
    polynomialEval p (Matrix.diagonal nodes) =
      Matrix.diagonal (fun i ↦ Polynomial.eval (nodes i) p) := (by
  calc
    polynomialEval p (Matrix.diagonal nodes) =
        Matrix.diagonal (Polynomial.aeval nodes p) := by
      exact Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℂ) nodes p
    _ = Matrix.diagonal (fun i ↦ Polynomial.eval (nodes i) p) := by
      congr 1
      funext i
      rw [Polynomial.aeval_pi_apply₂]
      exact Polynomial.coe_aeval_eq_eval (nodes i) ▸ rfl
  )
theorem SimpleDiagonalization.polynomialEval_eq_innerConjugation_diagonal
    {B : SquareMatrix n} (hB : SimpleDiagonalization B) (p : Polynomial ℂ) :
    polynomialEval p B =
      innerConjugation hB.changeBasis
        (Matrix.diagonal fun i ↦ Polynomial.eval (hB.eigenvalues i) p) := (by
  calc
    polynomialEval p B =
        polynomialEval p
          (innerConjugation hB.changeBasis (Matrix.diagonal hB.eigenvalues)) := by
      exact congrArg (polynomialEval p) hB.eq_conjugate
    _ = innerConjugation hB.changeBasis
          (polynomialEval p (Matrix.diagonal hB.eigenvalues)) := by
      exact Polynomial.aeval_algHom_apply
        (innerConjugation hB.changeBasis) (Matrix.diagonal hB.eigenvalues) p
    _ = innerConjugation hB.changeBasis
          (Matrix.diagonal fun i ↦ Polynomial.eval (hB.eigenvalues i) p) := by
      exact congrArg (innerConjugation hB.changeBasis)
        (polynomialEval_diagonal p hB.eigenvalues)
  )

end CrouzeixConjecture
