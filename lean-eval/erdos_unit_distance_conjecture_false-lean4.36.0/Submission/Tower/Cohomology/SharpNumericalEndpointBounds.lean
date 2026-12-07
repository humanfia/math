import Submission.Tower.Cohomology.CharacterGeneratorRankBound
import Submission.Tower.Cohomology.WingbergEndpointDimensionBounds
import Submission.Tower.FiniteTopologicalRank

/-!
# A sharp relation bound from the degree-two rational endpoint

The degree-one rational endpoint is bounded by generator rank for formal
group-theoretic reasons.  Consequently the only arithmetic datum needed for
the sharp Shafarevich relation estimate is the numerical degree-two
Wingberg endpoint.
-/

set_option linter.style.haveILetI false

namespace Submission.Tower.SharpNumericalEndpointBounds

open NumberField
open scoped NumberField
open RationalCoefficientSequence
open RationalEndpointCoordinates
open IntegralCoefficientSequence
open ShafarevichKummerBound
open CharacterFiniteQuotientRank
open CharacterGeneratorRankBound
open WingbergNumericalBridge

variable (F : Type) [Field F] [NumberField F]

/-- The sole arithmetic endpoint used by the refined argument. -/
structure RatModIntDegreeTwoNumericalBound where
  finite :
    FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2))
  finrank_le_two :
    Module.finrank (ZMod 3)
        (Module.Dual (ZMod 3)
          (RatModIntCohomologyThreeTorsion
            (MaxUnramifiedProPGaloisGroup F 3) 2)) ≤ 2

/-- The numerical degree-two endpoint, together with the universal
degree-one generator-rank estimate, gives the sharp relation bound. -/
theorem relation_bound_of_ratModIntDegreeTwoNumericalBound
    (D : RatModIntDegreeTwoNumericalBound F) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        generatorRank (MaxUnramifiedProPGaloisGroup F 3) + 2 := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  let hG : IsFinitelyGeneratedProPGroup 3 G :=
    FiniteTopologicalRank.hyp_FiniteTopologicalRank_proved F 3
  have hstage : FiniteQuotientModThreeRankBound G (generatorRank G) :=
    finiteQuotientModThreeRankBound_generatorRank G hG
  have hdegreeOne :=
    dual_global_modThree_character_bounds G (generatorRank G) hstage
  let e₀ := dualDimensionShiftTwoThreeTorsion G
  let e₁ :=
    (dualDimensionShiftOneModThree G).trans
      (dualRatModIntHOneCharacterModThree G)
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion G 2)) := D.finite
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion G 3)) :=
    FiniteDimensional.of_injective e₀.toLinearMap e₀.injective
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (ModN (RatModIntCharacter G) 3)) := hdegreeOne.1
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
    FiniteDimensional.of_injective e₁.toLinearMap e₁.injective
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3) (ModThreeCohomology G 2)) :=
    finiteDimensional_middle_of_exact_surjective
      (dualBocksteinFromIntegralThreeTorsion G 2)
      (dualReductionToIntegralModThree G 2)
      (exact_dualBockstein_dualReduction G 2)
      (dualReductionToIntegralModThree_surjective G 2)
  let e := dualModThreeCohomologyContinuousLinearEquiv G 2
  let _ : FiniteDimensional (ZMod 3) (RelationDual G) :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hrelationsFinite : FiniteDimensional (ZMod 3) (Relations G) :=
    (Module.finite_dual_iff (ZMod 3)).mp inferInstance
  let _ : FiniteDimensional (ZMod 3) (Relations G) := hrelationsFinite
  constructor
  · exact hrelationsFinite
  · change Module.finrank (ZMod 3) (Relations G) ≤ generatorRank G + 2
    calc
      Module.finrank (ZMod 3) (Relations G) =
          Module.finrank (ZMod 3) (RelationDual G) :=
        (Subspace.dual_finrank_eq
          (K := ZMod 3) (V := Relations G)).symm
      _ = Module.finrank (ZMod 3)
          (Module.Dual (ZMod 3) (ModThreeCohomology G 2)) :=
        e.finrank_eq.symm
      _ ≤ Module.finrank (ZMod 3)
            (Module.Dual (ZMod 3)
              (IntegralCohomologyThreeTorsion G 3)) +
          Module.finrank (ZMod 3)
            (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
        finrank_middle_le_of_exact_surjective
          (dualBocksteinFromIntegralThreeTorsion G 2)
          (dualReductionToIntegralModThree G 2)
          (exact_dualBockstein_dualReduction G 2)
          (dualReductionToIntegralModThree_surjective G 2)
      _ ≤ 2 + Module.finrank (ZMod 3)
          (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) := by
        apply Nat.add_le_add_right
        rw [e₀.finrank_eq]
        exact D.finrank_le_two
      _ ≤ 2 + generatorRank G := by
        apply Nat.add_le_add_left
        rw [e₁.finrank_eq]
        exact hdegreeOne.2
      _ = generatorRank G + 2 := Nat.add_comm _ _

/-- Cubic specialization of the sole arithmetic endpoint. -/
def CubicRatModIntDegreeTwoNumericalBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ _hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntDegreeTwoNumericalBound F)

theorem relation_bound_of_cubicRatModIntDegreeTwoNumericalBounds
    (h : CubicRatModIntDegreeTwoNumericalBounds)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        generatorRank (MaxUnramifiedProPGaloisGroup F 3) + 2 := by
  obtain ⟨D⟩ := h F hcubic
  exact relation_bound_of_ratModIntDegreeTwoNumericalBound F D

end Submission.Tower.SharpNumericalEndpointBounds
