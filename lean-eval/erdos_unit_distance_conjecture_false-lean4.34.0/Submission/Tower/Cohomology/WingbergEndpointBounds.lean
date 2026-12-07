import Submission.Tower.Cohomology.WingbergEndpointControl

/-!
# Numerical Wingberg endpoint bounds

The final Golod--Shafarevich estimate does not need the degree-one endpoint
to inject into class-group three-torsion.  Finite-dimensionality and the
class-number logarithm bound on its dimension are enough.  This file records
that strictly weaker interface.
-/

open NumberField
open scoped NumberField

namespace Submission.Tower.WingbergNumericalBridge

open ShafarevichKummerBound
open FiniteStageUnitNorms
open IntegralCoefficientSequence

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- The degree-zero endpoint injection together with only a numerical bound
on the degree-one endpoint. -/
structure WingbergEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeZeroToUniversalNorm :
    Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 3) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeZero_injective : Function.Injective degreeZeroToUniversalNorm
  degreeOne_finite :
    FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (IntegralCohomologyModThree
          (MaxUnramifiedProPGaloisGroup F 3) 2))
  degreeOne_finrank_le :
    Module.finrank (ZMod 3)
        (Module.Dual (ZMod 3)
          (IntegralCohomologyModThree
            (MaxUnramifiedProPGaloisGroup F 3) 2)) ≤
      Nat.clog 3 (NumberField.classNumber F)

/-- The weaker endpoint bounds still give the exact relation-rank estimate. -/
theorem relation_bound_of_wingbergEndpointBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (D : WingbergEndpointBounds F hcubic) :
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
      (Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion G 3)) :=
    FiniteDimensional.of_injective D.degreeZeroToUniversalNorm
      D.degreeZero_injective
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
    D.degreeOne_finite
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
            (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
        Nat.add_le_add_right
          (LinearMap.finrank_le_finrank_of_injective D.degreeZero_injective) _
      _ ≤ 2 + Module.finrank (ZMod 3)
          (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
        Nat.add_le_add_right
          (universalNormQuotientAdd_finrank_le_two F hcubic) _
      _ ≤ 2 + Nat.clog 3 (NumberField.classNumber F) :=
        Nat.add_le_add_left D.degreeOne_finrank_le 2
      _ = Nat.clog 3 (NumberField.classNumber F) + 2 := Nat.add_comm _ _

/-- Cubic specialization of the numerical endpoint bounds. -/
def CubicWingbergEndpointBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (WingbergEndpointBounds F hcubic)

theorem relation_bound_of_cubicWingbergEndpointBounds
    (h : CubicWingbergEndpointBounds)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        Nat.clog 3 (NumberField.classNumber F) + 2 := by
  obtain ⟨D⟩ := h F hcubic
  exact relation_bound_of_wingbergEndpointBounds F hcubic D

end Submission.Tower.WingbergNumericalBridge
