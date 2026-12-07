import Submission.Tower.Cohomology.CharacterFiniteQuotientRank
import Submission.Tower.Cohomology.FiniteQuotientCharacterCardinality
import Submission.Tower.Cohomology.RationalEndpointBounds
import Submission.Tower.FiniteAbelianQuotientStage

/-!
# Numerical endpoints from finite-quotient character ranks

The degree-one global character bound follows from a uniform rank bound on
the corresponding spaces for every finite quotient.  This file combines
that checked finite-family descent with the remaining degree-two arithmetic
endpoint.
-/

set_option linter.style.haveILetI false

namespace Submission.Tower.RationalFiniteQuotientEndpointBounds

open NumberField
open scoped NumberField
open RationalCoefficientSequence
open RationalEndpointCoordinates
open RationalEndpointBounds
open CharacterFiniteQuotientRank
open FiniteQuotientCharacterCardinality
open IntegralCoefficientSequence
open WingbergNumericalBridge
open FiniteAbelianQuotientStage

variable (F : Type) [Field F] [NumberField F]

/-- The degree-two universal-norm injection together with a uniform
finite-quotient rank bound for characters modulo three. -/
structure RatModIntFiniteQuotientEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwoToUniversalNorm :
    Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeTwo_injective : Function.Injective degreeTwoToUniversalNorm
  degreeOne_finiteQuotient_rank_le :
    FiniteQuotientModThreeRankBound
      (MaxUnramifiedProPGaloisGroup F 3)
      (Nat.clog 3 (NumberField.classNumber F))

/-- An even more arithmetic-facing interface: every finite unramified
quotient has abelianization cardinality at most the class number. -/
structure RatModIntFiniteAbelianizationEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwoToUniversalNorm :
    Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeTwo_injective : Function.Injective degreeTwoToUniversalNorm
  degreeOne_abelianization_card_le :
    ∀ N : OpenNormalSubgroup (MaxUnramifiedProPGaloisGroup F 3),
      Nat.card
          (Group.Abelianization
            (MaxUnramifiedProPGaloisGroup F 3 ⧸ (N : Subgroup _))) ≤
        NumberField.classNumber F

/-- The arithmetic-facing interface in standard field language: the
degree-two Wingberg injection and the Hilbert-class-field cardinal bound for
every finite everywhere-unramified abelian extension. -/
structure RatModIntClassFieldEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwoToUniversalNorm :
    Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeTwo_injective : Function.Injective degreeTwoToUniversalNorm
  degreeOne_unramifiedAbelian_classNumber :
    UnramifiedAbelianClassNumberBound F

namespace RatModIntFiniteQuotientEndpointBounds

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Convert the uniform finite-stage character estimate into the global
finite-dimensional endpoint bound. -/
noncomputable def toCharacterEndpointBounds
    (D : RatModIntFiniteQuotientEndpointBounds F hcubic) :
    RatModIntCharacterEndpointBounds F hcubic := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  have hdegreeOne :=
    dual_global_modThree_character_bounds G
      (Nat.clog 3 (NumberField.classNumber F))
      D.degreeOne_finiteQuotient_rank_le
  exact
    { degreeTwoToUniversalNorm := D.degreeTwoToUniversalNorm
      degreeTwo_injective := D.degreeTwo_injective
      degreeOne_finite := hdegreeOne.1
      degreeOne_finrank_le := hdegreeOne.2 }

end RatModIntFiniteQuotientEndpointBounds

namespace RatModIntFiniteAbelianizationEndpointBounds

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Finite abelian duality turns the abelianization cardinal bound into the
uniform finite-quotient character-rank bound. -/
noncomputable def toFiniteQuotientEndpointBounds
    (D : RatModIntFiniteAbelianizationEndpointBounds F hcubic) :
    RatModIntFiniteQuotientEndpointBounds F hcubic := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  exact
    { degreeTwoToUniversalNorm := D.degreeTwoToUniversalNorm
      degreeTwo_injective := D.degreeTwo_injective
      degreeOne_finiteQuotient_rank_le := by
        intro N
        letI : Finite (G ⧸ (N : Subgroup G)) :=
          Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
        exact
          modThree_character_rank_le_clog_of_abelianization_card_le
            (G ⧸ (N : Subgroup G))
            (D.degreeOne_abelianization_card_le N) }

end RatModIntFiniteAbelianizationEndpointBounds

namespace RatModIntClassFieldEndpointBounds

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Galois correspondence realizes each finite quotient abelianization as the
Galois group of an everywhere-unramified abelian field stage. -/
noncomputable def toFiniteAbelianizationEndpointBounds
    (D : RatModIntClassFieldEndpointBounds F hcubic) :
    RatModIntFiniteAbelianizationEndpointBounds F hcubic :=
  { degreeTwoToUniversalNorm := D.degreeTwoToUniversalNorm
    degreeTwo_injective := D.degreeTwo_injective
    degreeOne_abelianization_card_le := fun N ↦
      abelianization_card_le_of_unramifiedAbelianClassNumberBound
        F 3 D.degreeOne_unramifiedAbelian_classNumber N }

end RatModIntClassFieldEndpointBounds

/-- Cubic specialization of the finite-quotient numerical endpoints. -/
def CubicRatModIntFiniteQuotientEndpointBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntFiniteQuotientEndpointBounds F hcubic)

/-- Cubic specialization with the degree-one input stated only as a finite
abelianization cardinal bound. -/
def CubicRatModIntFiniteAbelianizationEndpointBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntFiniteAbelianizationEndpointBounds F hcubic)

/-- Cubic specialization with degree one stated as the standard
field-theoretic unramified abelian class-number theorem. -/
def CubicRatModIntClassFieldEndpointBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntClassFieldEndpointBounds F hcubic)

/-- Uniform finite-quotient rank bounds supply the previously checked
global character endpoint bounds. -/
theorem cubicCharacterEndpointBounds_of_finiteQuotient
    (h : CubicRatModIntFiniteQuotientEndpointBounds) :
    CubicRatModIntCharacterEndpointBounds := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toCharacterEndpointBounds⟩

/-- The finite abelianization bounds imply the finite-quotient endpoint
bounds used by the global descent. -/
theorem cubicFiniteQuotientEndpointBounds_of_finiteAbelianization
    (h : CubicRatModIntFiniteAbelianizationEndpointBounds) :
    CubicRatModIntFiniteQuotientEndpointBounds := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toFiniteQuotientEndpointBounds⟩

/-- The standard field-theoretic class-number bound supplies the quotient
abelianization bound through the checked fixed-field construction. -/
theorem cubicFiniteAbelianizationEndpointBounds_of_classField
    (h : CubicRatModIntClassFieldEndpointBounds) :
    CubicRatModIntFiniteAbelianizationEndpointBounds := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toFiniteAbelianizationEndpointBounds⟩

end Submission.Tower.RationalFiniteQuotientEndpointBounds
