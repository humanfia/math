import Submission.Tower.Cohomology.RationalFiniteQuotientEndpointBounds
import Submission.Tower.Cohomology.WingbergEndpointDimensionBounds

/-!
# Dimension-only endpoints in rational-mod-integer coordinates

This file transports numerical bounds for the two concrete `ℚ/ℤ` endpoints
through the checked coefficient dimension shifts.  It also combines the
degree-one field-theoretic Hilbert-class bound with finite character descent,
leaving degree two as a numerical finiteness-and-dimension assertion.
-/

set_option linter.style.haveILetI false

namespace Submission.Tower.RationalNumericalEndpointBounds

open NumberField
open scoped NumberField
open RationalCoefficientSequence
open RationalEndpointCoordinates
open IntegralCoefficientSequence
open WingbergNumericalBridge
open CharacterFiniteQuotientRank
open FiniteQuotientCharacterCardinality
open FiniteAbelianQuotientStage

variable (F : Type) [Field F] [NumberField F]

/-- The exact dimension-only endpoint data in concrete `ℚ/ℤ` character
coordinates. -/
structure RatModIntNumericalEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwo_finite :
    FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2))
  degreeTwo_finrank_le_two :
    Module.finrank (ZMod 3)
        (Module.Dual (ZMod 3)
          (RatModIntCohomologyThreeTorsion
            (MaxUnramifiedProPGaloisGroup F 3) 2)) ≤ 2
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

namespace RatModIntNumericalEndpointBounds

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Transport both numerical bounds through the checked rational/integral
dimension shifts. -/
theorem toWingbergEndpointDimensionBounds
    (D : RatModIntNumericalEndpointBounds F hcubic) :
    WingbergEndpointDimensionBounds F hcubic := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  let e₀ := dualDimensionShiftTwoThreeTorsion G
  let e₁ :=
    (dualDimensionShiftOneModThree G).trans
      (dualRatModIntHOneCharacterModThree G)
  exact
    { degreeZero_finite := by
        let _ : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3)
              (RatModIntCohomologyThreeTorsion G 2)) :=
          D.degreeTwo_finite
        exact FiniteDimensional.of_injective e₀.toLinearMap e₀.injective
      degreeZero_finrank_le_two := by
        let _ : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3)
              (RatModIntCohomologyThreeTorsion G 2)) :=
          D.degreeTwo_finite
        let _ : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3)
              (IntegralCohomologyThreeTorsion G 3)) :=
          FiniteDimensional.of_injective e₀.toLinearMap e₀.injective
        rw [e₀.finrank_eq]
        exact D.degreeTwo_finrank_le_two
      degreeOne_finite := by
        let _ : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3)
              (ModN (RatModIntCharacter G) 3)) := D.degreeOne_finite
        exact FiniteDimensional.of_injective e₁.toLinearMap e₁.injective
      degreeOne_finrank_le := by
        let _ : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3)
              (ModN (RatModIntCharacter G) 3)) := D.degreeOne_finite
        let _ : FiniteDimensional (ZMod 3)
            (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
          FiniteDimensional.of_injective e₁.toLinearMap e₁.injective
        rw [e₁.finrank_eq]
        exact D.degreeOne_finrank_le }

end RatModIntNumericalEndpointBounds

/-- The weakest arithmetic-facing interface currently used: a numerical
degree-two bound and the standard unramified abelian class-number theorem. -/
structure RatModIntClassFieldNumericalEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwo_finite :
    FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2))
  degreeTwo_finrank_le_two :
    Module.finrank (ZMod 3)
        (Module.Dual (ZMod 3)
          (RatModIntCohomologyThreeTorsion
            (MaxUnramifiedProPGaloisGroup F 3) 2)) ≤ 2
  degreeOne_unramifiedAbelian_classNumber :
    UnramifiedAbelianClassNumberBound F

namespace RatModIntClassFieldNumericalEndpointBounds

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Fixed-field realization, finite abelian duality, and common-stage descent
supply the complete degree-one numerical endpoint. -/
theorem toNumericalEndpointBounds
    (D : RatModIntClassFieldNumericalEndpointBounds F hcubic) :
    RatModIntNumericalEndpointBounds F hcubic := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  have hfiniteQuotient :
      FiniteQuotientModThreeRankBound G
        (Nat.clog 3 (NumberField.classNumber F)) := by
    intro N
    letI : Finite (G ⧸ (N : Subgroup G)) :=
      Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
    exact
      modThree_character_rank_le_clog_of_abelianization_card_le
        (G ⧸ (N : Subgroup G))
        (abelianization_card_le_of_unramifiedAbelianClassNumberBound
          F 3 D.degreeOne_unramifiedAbelian_classNumber N)
  have hdegreeOne :=
    dual_global_modThree_character_bounds G
      (Nat.clog 3 (NumberField.classNumber F)) hfiniteQuotient
  exact
    { degreeTwo_finite := D.degreeTwo_finite
      degreeTwo_finrank_le_two := D.degreeTwo_finrank_le_two
      degreeOne_finite := hdegreeOne.1
      degreeOne_finrank_le := hdegreeOne.2 }

end RatModIntClassFieldNumericalEndpointBounds

/-- Cubic specialization of the numerical rational endpoints. -/
def CubicRatModIntNumericalEndpointBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntNumericalEndpointBounds F hcubic)

/-- Cubic specialization of the weakest field-theoretic numerical input. -/
def CubicRatModIntClassFieldNumericalEndpointBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntClassFieldNumericalEndpointBounds F hcubic)

theorem cubicWingbergEndpointDimensionBounds_of_ratModIntNumerical
    (h : CubicRatModIntNumericalEndpointBounds) :
    CubicWingbergEndpointDimensionBounds := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toWingbergEndpointDimensionBounds⟩

theorem cubicRatModIntNumericalEndpointBounds_of_classField
    (h : CubicRatModIntClassFieldNumericalEndpointBounds) :
    CubicRatModIntNumericalEndpointBounds := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toNumericalEndpointBounds⟩

end Submission.Tower.RationalNumericalEndpointBounds
