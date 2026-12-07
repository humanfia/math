import Submission.Obl.Root.WeakRemainderData
import Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.FieldBudget

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__two_eigenvalue_matrix_bridge (rotate)

variable {m : ℕ}

/-- The Gaussian chaos cost with an explicitly supplied weak derivative. -/
noncomputable def chaosBudget (A : E m → Mat m) (Z g : Fin m → E m → Mat m) : ℝ :=
  expectation (fun x => ∑ r, ∑ i, ∑ j,
    Submission.Lib.EntropyTools.chaosQuadratic ((Z r x - firstCoeff A r) i j)
      (g r x i j - (Z r x - firstCoeff A r) i j / 2))

/-- The spectral separation energy with an explicitly supplied weak derivative. -/
noncomputable def separationSurplus (A : E m → Mat m)
    (hA : ∀ x, (A x).IsHermitian) (Z : Fin m → E m → Mat m) : ℝ :=
  expectation (fun x => ∑ r, ∑ i, ∑ j,
    separationWeight ((hA x).eigenvalues i) ((hA x).eigenvalues j) *
      (rotate (hA x).eigenvectorUnitary (Z r x)) i j ^ 2)

/-- The coordinate form of the spectral derivative, independent of any
choice of differentiable representative for the matrix field. -/
def HasSpectralDerivative {A : Mat m} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (Z D : Mat m) : Prop :=
  ∀ i j, rotate hA.eigenvectorUnitary D i j =
    dslope f (hA.eigenvalues i) (hA.eigenvalues j) *
      rotate hA.eigenvectorUnitary Z i j

/-- Simultaneous spectral chain rules for the three remainder coefficients. -/
def SpectralChain (A : E m → Mat m) (hA : ∀ x, (A x).IsHermitian)
    (Z K Db Df : Fin m → E m → Mat m) : Prop :=
  ∀ᵐ x ∂stdGaussian (E m), ∀ r,
    HasSpectralDerivative (hA x) multiplier (Z r x) (K r x) ∧
    HasSpectralDerivative (hA x) scalarB (Z r x) (Db r x) ∧
    HasSpectralDerivative (hA x) scalarF (Z r x) (Df r x)

end Submission.Obl.Root.WeakRemainder
