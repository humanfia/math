import Submission.Tower.Cohomology.RationalEndpointCoordinates
import Submission.Tower.Cohomology.WingbergEndpointBounds

/-!
# Numerical Wingberg bounds in `ℚ/ℤ` character coordinates

The degree-two endpoint remains an injection into universal unit norms.  At
degree one, only finite-dimensionality and the class-number logarithm bound
are retained.  The checked dimension shifts transport this weaker datum to
the integral Bockstein endpoints.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Submission.Tower.RationalEndpointBounds

open NumberField
open scoped NumberField
open RationalCoefficientSequence
open RationalEndpointCoordinates
open IntegralCoefficientSequence
open WingbergNumericalBridge

variable (F : Type) [Field F] [NumberField F]

/-- The weakest currently used arithmetic interface in concrete character
coordinates. -/
structure RatModIntCharacterEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwoToUniversalNorm :
    Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeTwo_injective : Function.Injective degreeTwoToUniversalNorm
  degreeOne_finite :
    FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (ModN
          (RatModIntCharacter (MaxUnramifiedProPGaloisGroup F 3)) 3))
  degreeOne_finrank_le :
    Module.finrank (ZMod 3)
        (Module.Dual (ZMod 3)
          (ModN
            (RatModIntCharacter (MaxUnramifiedProPGaloisGroup F 3)) 3)) ≤
      Nat.clog 3 (NumberField.classNumber F)

namespace RatModIntCharacterEndpointBounds

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Transport the concrete bounds through the checked coefficient dimension
shifts to the integral Bockstein endpoint interface. -/
noncomputable def toWingbergEndpointBounds
    (D : RatModIntCharacterEndpointBounds F hcubic) :
    WingbergEndpointBounds F hcubic := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  let e₀ := dualDimensionShiftTwoThreeTorsion G
  let e₁ :=
    (dualDimensionShiftOneModThree G).trans
      (dualRatModIntHOneCharacterModThree G)
  exact
    { degreeZeroToUniversalNorm :=
        D.degreeTwoToUniversalNorm.comp e₀.toLinearMap
      degreeZero_injective := D.degreeTwo_injective.comp e₀.injective
      degreeOne_finite := by
        letI : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3)
              (ModN (RatModIntCharacter G) 3)) := D.degreeOne_finite
        exact FiniteDimensional.of_injective e₁.toLinearMap e₁.injective
      degreeOne_finrank_le := by
        letI : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3)
              (ModN (RatModIntCharacter G) 3)) := D.degreeOne_finite
        letI : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
          FiniteDimensional.of_injective e₁.toLinearMap e₁.injective
        rw [e₁.finrank_eq]
        exact D.degreeOne_finrank_le }

end RatModIntCharacterEndpointBounds

/-- Cubic specialization of the concrete numerical endpoint bounds. -/
def CubicRatModIntCharacterEndpointBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntCharacterEndpointBounds F hcubic)

theorem cubicWingbergEndpointBounds_of_ratModIntCharacter
    (h : CubicRatModIntCharacterEndpointBounds) :
    CubicWingbergEndpointBounds := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toWingbergEndpointBounds⟩

end Submission.Tower.RationalEndpointBounds
