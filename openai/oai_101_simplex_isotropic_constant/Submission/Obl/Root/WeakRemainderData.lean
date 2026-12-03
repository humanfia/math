import Submission.Lib.EntropyRemainder.Interfaces
import Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.Scalar
import Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.MatrixLp
import Submission.Obl.Root.GaussianWeakGradient
import Submission.Obl.Root.MeasurableMatrixCalculus

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__gaussian_weak_remainder_witnesses (MatrixLp)

variable {m : ℕ}

/-- The analytic input for the weak remainder calculation. The three derivative
fields are respectively those of k(A), b(A), and f₀(A). -/
structure Regularity (A : E m → Mat m) (K Db Df : Fin m → E m → Mat m) : Prop where
  hermitian : ∀ x, (A x).IsHermitian
  measurable : ∀ i j, Measurable (fun x => A x i j)
  bounded : ∃ R : ℝ, ∀ᵐ x ∂stdGaussian (E m), ∀ i j, |A x i j| ≤ R
  K_memLp : ∀ r, SquareIntegrable (K r)
  Db_memLp : ∀ r, SquareIntegrable (Db r)
  Df_memLp : ∀ r, SquareIntegrable (Df r)
  K_hermitian : ∀ r x, (K r x).IsHermitian
  K_weak : ∀ i j, GaussianH1Duality.HasWeakGradient
    (fun x => cfc multiplier (A x) i j) (fun r x => K r x i j)
  Db_weak : ∀ i j, GaussianH1Duality.HasWeakGradient
    (fun x => cfc scalarB (A x) i j) (fun r x => Db r x i j)
  Df_weak : ∀ i j, GaussianH1Duality.HasWeakGradient
    (fun x => cfc scalarF (A x) i j) (fun r x => Df r x i j)

noncomputable def derivativeResidual (A : E m → Mat m) (K : Fin m → E m → Mat m)
    (r : Fin m) (x : E m) : Mat m := K r x - firstCoeff A r * cfc scalarB (A x)

noncomputable def secondResidual (A : E m → Mat m) (Db : Fin m → E m → Mat m)
    (r : Fin m) (x : E m) : Mat m := Db r x - firstCoeff A r * cfc scalarL (A x)

noncomputable def mixedResidual (A : E m → Mat m) (K Db Df g : Fin m → E m → Mat m)
    (r : Fin m) (x : E m) : Mat m :=
  Df r x - firstCoeff A r * cfc (deriv scalarF) (A x) -
    2 • (derivativeResidual A K r x * cfc scalarB (A x)) -
    (80/3 : ℝ) • (secondResidual A Db r x * cfc scalarL (A x)) +
    (3/2 : ℝ) • (g r x * cfc scalarB (A x))

noncomputable def witnessV (A : E m → Mat m) (K g : Fin m → E m → Mat m)
    (r : Fin m) (x : E m) : Mat m := derivativeResidual A K r x - (7/25 : ℝ) • g r x

noncomputable def witnessW (A : E m → Mat m) (K g : Fin m → E m → Mat m)
    (r : Fin m) (x : E m) : Mat m := derivativeResidual A K r x - (3/4 : ℝ) • g r x

noncomputable def witnessF (A : E m → Mat m) (Db : Fin m → E m → Mat m)
    (x : E m) : Mat m :=
  nonlinearPart A x * (cfc scalarB (A x) - (7/25 : ℝ) • 1) +
    ∑ r, firstCoeff A r * secondResidual A Db r x

noncomputable def witnessU (A : E m → Mat m) (Db : Fin m → E m → Mat m)
    (x : E m) : Mat m := witnessF A Db x + (firstGram A - 1) * cfc scalarL (A x)

noncomputable def weightedM (A : E m → Mat m) (K Db Df g : Fin m → E m → Mat m)
    (r : Fin m) (x : E m) : Mat m :=
  mixedResidual A K Db Df g r x * cfc (fun a => (Real.sqrt (scalarP a))⁻¹) (A x)

noncomputable def covarianceRemainder (A : E m → Mat m) (K : Fin m → E m → Mat m)
    (x : E m) : Mat m :=
  2 • cfc tailPotential (A x) - cfc multiplier (A x) * cfc multiplier (A x) -
    ∑ r, K r x * K r x

noncomputable def core (A : E m → Mat m) (K Db Df g : Fin m → E m → Mat m)
    (x : E m) : ℝ :=
  -Matrix.trace (dualH (firstGram A) * cfc scalarP (A x)) +
    Matrix.trace (dualT (firstGram A) * (nonlinearPart A x * cfc scalarH (A x) +
      ∑ r, firstCoeff A r * mixedResidual A K Db Df g r x)) +
    Matrix.trace ((witnessF A Db x).transpose * dualS (firstGram A) * witnessF A Db x) +
    (∑ r, Matrix.trace ((witnessV A K g r x).transpose * dualS (firstGram A) * witnessV A K g r x)) +
    (9/16 : ℝ) * Matrix.trace (dualT (firstGram A) * ∑ r, g r x * g r x)

noncomputable def commutator (A : E m → Mat m) (K g : Fin m → E m → Mat m)
    (x : E m) : ℝ :=
  -Matrix.trace (dualT (firstGram A) * cfc scalarB (A x) * firstGram A * cfc scalarB (A x) -
    dualT (firstGram A) * firstGram A * cfc scalarB (A x) * cfc scalarB (A x)) -
    2 * Matrix.trace ((dualT (firstGram A) * cfc scalarB (A x) -
      cfc scalarB (A x) * dualT (firstGram A)) * ∑ r, firstCoeff A r * witnessW A K g r x) -
    Matrix.trace (dualT (firstGram A) * ∑ r, (witnessW A K g r x).transpose * witnessW A K g r x)

noncomputable def squareSum (Q : Mat m) : ℝ := ∑ i, ∑ j, (Q i j)^2

noncomputable def budget (A : E m → Mat m) (K Db Df g : Fin m → E m → Mat m)
    (x : E m) : ℝ :=
  ∑ r, ((40/37 : ℝ) * squareSum (witnessV A K g r x) +
    (42/37 : ℝ) * squareSum (witnessW A K g r x) +
    (27/592 : ℝ) * squareSum (g r x) + (40/3 : ℝ) * squareSum (secondResidual A Db r x) +
    (5/17 : ℝ) * squareSum (weightedM A K Db Df g r x))

noncomputable def residualBudget (A : E m → Mat m) (K Db Df g : Fin m → E m → Mat m) : ℝ :=
  ∑ r, ((40/37 : ℝ) * fieldEnergy (witnessV A K g r) +
    (42/37 : ℝ) * fieldEnergy (witnessW A K g r) + (27/592 : ℝ) * fieldEnergy (g r) +
    (40/3 : ℝ) * fieldEnergy (secondResidual A Db r) +
    (5/17 : ℝ) * fieldEnergy (weightedM A K Db Df g r))

noncomputable def rightSide (A : E m → Mat m) (K Db Df g : Fin m → E m → Mat m)
    (x : E m) : ℝ :=
  -Matrix.trace (dualH (firstGram A) * dualRho (firstGram A) * cfc scalarP (A x)) +
    Matrix.trace (nonlinearPart A x * nonlinearPart A x * cfc absorptionWeight (A x)) +
    budget A K Db Df g x

end Submission.Obl.Root.WeakRemainder
