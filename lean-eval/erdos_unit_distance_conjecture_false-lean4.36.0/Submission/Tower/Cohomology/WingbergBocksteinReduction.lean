import Submission.Tower.Cohomology.BocksteinShortExact

/-!
# Reduction of the numerical Wingberg input to two endpoint equivalences

The mod-three middle term is identified linearly with Mathlib continuous
cohomology.  Consequently the two arithmetic endpoint equivalences alone
transport the dual Bockstein short exact sequence to the concrete numerical
sequence used by `WingbergNumericalBridge`.
-/

open NumberField
open scoped NumberField

namespace Submission.Tower.IntegralCoefficientSequence

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Linear refinement of the already-checked additive comparison with
Mathlib continuous cohomology. -/
noncomputable def modThreeCohomologyContinuousLinearEquiv
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    (ModThreeCohomology G n : Type) ≃ₗ[ZMod 3]
      (continuousCohomology n (trivialZModpRep 3 G) : Type) :=
  (modThreeCohomologyRestrictionLinearEquiv G n).trans
    (_root_.Submission.Tower.InhomogeneousHomogeneousIsoInternal.inhomogComplexHomology_cohomologyIso
      3 G n)

/-- Dual form of the mod-three comparison, in the orientation used by the
dual Bockstein sequence. -/
noncomputable def dualModThreeCohomologyContinuousLinearEquiv
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    Module.Dual (ZMod 3) (ModThreeCohomology G n) ≃ₗ[ZMod 3]
      Module.Dual (ZMod 3)
        (continuousCohomology n (trivialZModpRep 3 G)) :=
  (modThreeCohomologyContinuousLinearEquiv G n).symm.dualMap

end Submission.Tower.IntegralCoefficientSequence

namespace Submission.Tower.WingbergNumericalBridge

open ShafarevichKummerBound
open FiniteStageUnitNorms
open TowerUnits
open IntegralCoefficientSequence

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- The two arithmetic endpoint identifications left after the Bockstein
sequence and its dual have been constructed formally. -/
structure WingbergEndpointData
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeZero :
    UniversalNormQuotientAdd F ≃ₗ[ZMod 3]
      Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 3)
  degreeOne :
    ContinuousUnitH1ThreeTorsionAdd F hcubic ≃ₗ[ZMod 3]
      Module.Dual (ZMod 3)
        (IntegralCohomologyModThree
          (MaxUnramifiedProPGaloisGroup F 3) 2)

namespace WingbergEndpointData

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

noncomputable def unitToRelationDual (D : WingbergEndpointData F hcubic) :
    UniversalNormQuotientAdd F →ₗ[ZMod 3]
      RelationDual (MaxUnramifiedProPGaloisGroup F 3) :=
  (dualModThreeCohomologyContinuousLinearEquiv
      (MaxUnramifiedProPGaloisGroup F 3) 2).toLinearMap.comp
    ((dualBocksteinFromIntegralThreeTorsion
      (MaxUnramifiedProPGaloisGroup F 3) 2).comp
        D.degreeZero.toLinearMap)

noncomputable def relationDualToUnitH1 (D : WingbergEndpointData F hcubic) :
    RelationDual (MaxUnramifiedProPGaloisGroup F 3) →ₗ[ZMod 3]
      ContinuousUnitH1ThreeTorsionAdd F hcubic :=
  D.degreeOne.symm.toLinearMap.comp
    ((dualReductionToIntegralModThree
      (MaxUnramifiedProPGaloisGroup F 3) 2).comp
        (dualModThreeCohomologyContinuousLinearEquiv
          (MaxUnramifiedProPGaloisGroup F 3) 2).symm.toLinearMap)

theorem unitToRelationDual_injective (D : WingbergEndpointData F hcubic) :
    Function.Injective D.unitToRelationDual :=
  (dualModThreeCohomologyContinuousLinearEquiv
      (MaxUnramifiedProPGaloisGroup F 3) 2).injective.comp
    ((dualBocksteinFromIntegralThreeTorsion_injective
      (MaxUnramifiedProPGaloisGroup F 3) 2).comp D.degreeZero.injective)

theorem relationDualToUnitH1_surjective
    (D : WingbergEndpointData F hcubic) :
    Function.Surjective D.relationDualToUnitH1 :=
  D.degreeOne.symm.surjective.comp
    ((dualReductionToIntegralModThree_surjective
      (MaxUnramifiedProPGaloisGroup F 3) 2).comp
        (dualModThreeCohomologyContinuousLinearEquiv
          (MaxUnramifiedProPGaloisGroup F 3) 2).symm.surjective)

theorem exact_unitToRelationDual_relationDualToUnitH1
    (D : WingbergEndpointData F hcubic) :
    Function.Exact D.unitToRelationDual D.relationDualToUnitH1 := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  let f := dualBocksteinFromIntegralThreeTorsion G 2
  let g := dualReductionToIntegralModThree G 2
  let e₁ := D.degreeZero.symm
  let e₂ := dualModThreeCohomologyContinuousLinearEquiv G 2
  let e₃ := D.degreeOne.symm
  apply Function.Exact.of_ladder_linearEquiv_of_exact
      (f₁₂ := f) (f₂₃ := g)
      (g₁₂ := D.unitToRelationDual)
      (g₂₃ := D.relationDualToUnitH1)
      (e₁ := e₁) (e₂ := e₂) (e₃ := e₃)
  · ext x
    simp [unitToRelationDual, e₁, e₂, f, G]
  · ext x
    simp [relationDualToUnitH1, e₂, e₃, g, G]
  · exact exact_dualBockstein_dualReduction G 2

noncomputable def toWingbergBocksteinData
    (D : WingbergEndpointData F hcubic) :
    WingbergBocksteinData F hcubic where
  unitToRelationDual := D.unitToRelationDual
  relationDualToUnitH1 := D.relationDualToUnitH1
  unitToRelationDual_injective := D.unitToRelationDual_injective
  exact := D.exact_unitToRelationDual_relationDualToUnitH1
  relationDualToUnitH1_surjective := D.relationDualToUnitH1_surjective

end WingbergEndpointData

/-- Cubic specialization of the two remaining Wingberg endpoint
identifications. -/
def CubicWingbergEndpoints : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (WingbergEndpointData F hcubic)

theorem cubicWingbergBocksteinExact_of_endpoints
    (h : CubicWingbergEndpoints) : CubicWingbergBocksteinExact := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toWingbergBocksteinData⟩

end Submission.Tower.WingbergNumericalBridge
