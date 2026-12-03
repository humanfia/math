/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Mathlib

namespace Submission.Lib.K4CubicTests

/-- A Mathlib-only statement of the concrete tensor-kernel conditioning step.
Its body can be used verbatim as a frozen leaf statement. -/
def TensorConditioningProp : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (d : ℕ) (A ε : ℝ), 2 ≤ A → 0 ≤ ε →
    ∀ p : Fin 7 → Fin 3 → ℝ,
      (∀ i j, |p i j| ≤ A) →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        A⁻¹ ≤ |Matrix.det (Matrix.of ![p i, p j, p k])|) →
      (∀ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ,
        (∀ x y z, T x y z = T y x z) → (∀ x y z, T x y z = T x z y) →
        (∀ i : Fin 7, ∀ j : Fin 3, |T (p i) (p i) (Pi.single j 1)| ≤ ε) →
        ∀ i j k : Fin 3, |T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)| ≤ A ^ C * ε) ∧
      (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.IsSymm →
        (∀ i j, |Q i j| ≤ A ^ d) → (A ^ d)⁻¹ ≤ |Q.det| →
        let q : MvPolynomial (Fin 3) ℝ :=
          ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j
        (∀ i, MvPolynomial.eval (p i) q = 0) →
        (∀ F : MvPolynomial (Fin 3) ℝ, F.IsHomogeneous 3 →
          (∀ i, |MvPolynomial.eval (p i) F| ≤ ε) →
          ∃ L : MvPolynomial (Fin 3) ℝ, L.IsHomogeneous 1 ∧
            ∀ m : Fin 3 →₀ ℕ, |(F - q * L).coeff m| ≤ A ^ (C * (d + 1)) * ε) ∧
        (∀ F : MvPolynomial (Fin 3) ℝ, F.IsHomogeneous 4 →
          (∀ i j, |MvPolynomial.eval (p i) (MvPolynomial.pderiv j F)| ≤ ε) →
          ∃ r : ℝ, ∀ m : Fin 3 →₀ ℕ,
            |(F - MvPolynomial.C r * q ^ 2).coeff m| ≤ A ^ (C * (d + 1)) * ε) ∧
        (∀ F : MvPolynomial (Fin 3) ℝ, F.IsHomogeneous 5 →
          (∀ i j k, |MvPolynomial.eval (p i) (MvPolynomial.pderiv j (MvPolynomial.pderiv k F))| ≤ ε) →
          ∀ m : Fin 3 →₀ ℕ, |F.coeff m| ≤ A ^ (C * (d + 1)) * ε))

end Submission.Lib.K4CubicTests
