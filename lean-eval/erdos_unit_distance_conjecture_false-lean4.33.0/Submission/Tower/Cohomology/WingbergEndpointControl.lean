import Submission.Tower.Cohomology.WingbergBocksteinReduction

open NumberField
open scoped NumberField

namespace Submission.Tower.WingbergNumericalBridge

open ShafarevichKummerBound
open FiniteStageUnitNorms
open TowerUnits
open IntegralCoefficientSequence

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- The weakest two endpoint maps needed for the numerical relation bound.
No surjectivity, compatibility square, or arithmetic exactness is included. -/
structure WingbergEndpointControl
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeZeroToUniversalNorm :
    Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 3) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeZero_injective : Function.Injective degreeZeroToUniversalNorm
  degreeOneToClass :
    Module.Dual (ZMod 3)
        (IntegralCohomologyModThree
          (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
      UnramifiedKummer.classThreeTorsionAdd (𝓞 F)
  degreeOne_injective : Function.Injective degreeOneToClass

namespace WingbergEndpointData

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Full Wingberg endpoint equivalences imply the weaker endpoint control. -/
noncomputable def toEndpointControl (D : WingbergEndpointData F hcubic) :
    WingbergEndpointControl F hcubic where
  degreeZeroToUniversalNorm := D.degreeZero.symm.toLinearMap
  degreeZero_injective := D.degreeZero.symm.injective
  degreeOneToClass :=
    (continuousUnitH1ThreeTorsionToClassThreeTorsionLinear F hcubic).comp
      D.degreeOne.symm.toLinearMap
  degreeOne_injective :=
    (continuousUnitH1ThreeTorsionToClassThreeTorsionLinear_injective
      F hcubic).comp D.degreeOne.symm.injective

end WingbergEndpointData

theorem relation_bound_of_wingbergEndpointControl
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (D : WingbergEndpointControl F hcubic) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        Nat.clog 3 (NumberField.classNumber F) + 2 := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) :=
    unitsModCube_finite_of_odd_finrank F hodd
  let _ : Finite (UniversalNormQuotient F) := inferInstance
  let _ : FiniteDimensional (ZMod 3) (UniversalNormQuotientAdd F) :=
    Module.Finite.of_finite
  let _ : FiniteDimensional (ZMod 3)
      (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) :=
    Module.Finite.of_finite
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion G 3)) :=
    FiniteDimensional.of_injective D.degreeZeroToUniversalNorm
      D.degreeZero_injective
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
    FiniteDimensional.of_injective D.degreeOneToClass
      D.degreeOne_injective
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
  · change Module.finrank (ZMod 3) (Relations G) ≤
      Nat.clog 3 (NumberField.classNumber F) + 2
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
      _ ≤ Module.finrank (ZMod 3) (UniversalNormQuotientAdd F) +
          Module.finrank (ZMod 3)
            (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) :=
        Nat.add_le_add
          (LinearMap.finrank_le_finrank_of_injective D.degreeZero_injective)
          (LinearMap.finrank_le_finrank_of_injective D.degreeOne_injective)
      _ ≤ 2 + Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) :=
        Nat.add_le_add_right
          (universalNormQuotientAdd_finrank_le_two F hcubic) _
      _ ≤ 2 + Nat.clog 3 (NumberField.classNumber F) :=
        Nat.add_le_add_left
          (classThreeTorsion_finrank_le_clog_classNumber F) 2
      _ = Nat.clog 3 (NumberField.classNumber F) + 2 := Nat.add_comm _ _

/-- Cubic specialization of the weakest two endpoint injections. -/
def CubicWingbergEndpointControl : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (WingbergEndpointControl F hcubic)

theorem cubicWingbergEndpointControl_of_endpoints
    (h : CubicWingbergEndpoints) : CubicWingbergEndpointControl := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toEndpointControl⟩

theorem relation_bound_of_cubicWingbergEndpointControl
    (h : CubicWingbergEndpointControl)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        Nat.clog 3 (NumberField.classNumber F) + 2 := by
  obtain ⟨D⟩ := h F hcubic
  exact relation_bound_of_wingbergEndpointControl F hcubic D

end Submission.Tower.WingbergNumericalBridge
