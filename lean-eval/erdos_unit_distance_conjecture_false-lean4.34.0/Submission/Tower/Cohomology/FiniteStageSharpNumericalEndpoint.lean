import Submission.Tower.Cohomology.DegreeTwoFiniteQuotientRank
import Submission.Tower.CoreMainReduction

/-!
# Exact-target reduction to finite degree-two inflation images

The sole global Wingberg endpoint may be replaced by a uniform rank-two
bound on the images of finite-quotient inflation.  The common finite-family
descent theorem proves the passage from that stagewise assertion to the
global endpoint.
-/

namespace Submission.Tower.FiniteStageSharpNumericalEndpoint

open NumberField
open DegreeTwoFiniteQuotientRank
open SharpNumericalEndpointBounds

/-- Finite-stage form of the degree-two arithmetic input for totally real
cubic fields. -/
def CubicRatModIntDegreeTwoInflationRankBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ _hcubic : Module.finrank ℚ F = 3,
      FiniteQuotientDegreeTwoInflationRankBound
        (MaxUnramifiedProPGaloisGroup F 3) 2

/-- Uniform rank-two bounds for finite inflation images imply the exact
global numerical Wingberg endpoint. -/
theorem cubicRatModIntDegreeTwoNumericalBounds_of_inflationRankBounds
    (h : CubicRatModIntDegreeTwoInflationRankBounds) :
    CubicRatModIntDegreeTwoNumericalBounds := by
  intro F _ _ _ hcubic
  let G := MaxUnramifiedProPGaloisGroup F 3
  have hglobal := dual_global_threeTorsion_bounds G 2 (h F hcubic)
  exact ⟨⟨hglobal.1, hglobal.2⟩⟩

/-- The exact challenge follows from the finite-stage inflation-image form
of the sole arithmetic input. -/
theorem erdos_unit_distance_of_cubic_degreeTwo_inflationRankBounds
    (h : CubicRatModIntDegreeTwoInflationRankBounds) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_ratModInt_degreeTwo_numerical_bounds
    (cubicRatModIntDegreeTwoNumericalBounds_of_inflationRankBounds h)

end Submission.Tower.FiniteStageSharpNumericalEndpoint
