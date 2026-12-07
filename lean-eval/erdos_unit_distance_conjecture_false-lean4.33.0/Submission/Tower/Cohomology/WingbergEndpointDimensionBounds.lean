import Submission.Tower.Cohomology.WingbergEndpointBounds

/-!
# Dimension-only cohomological endpoint bounds

The relation-rank calculation needs only finite-dimensionality and numerical
bounds for the two endpoint duals in the integral Bockstein sequence.  No map
from either endpoint to an arithmetic target is needed once those bounds are
known.
-/

open NumberField
open scoped NumberField

namespace Submission.Tower.WingbergNumericalBridge

open ShafarevichKummerBound
open IntegralCoefficientSequence

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- The exact numerical endpoint data consumed by the final relation-rank
calculation. -/
structure WingbergEndpointDimensionBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeZero_finite :
    FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 3))
  degreeZero_finrank_le_two :
    Module.finrank (ZMod 3)
        (Module.Dual (ZMod 3)
          (IntegralCohomologyThreeTorsion
            (MaxUnramifiedProPGaloisGroup F 3) 3)) ≤ 2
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

/-- Numerical bounds on the two endpoint duals suffice for the exact
relation-rank estimate. -/
theorem relation_bound_of_wingbergEndpointDimensionBounds
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (D : WingbergEndpointDimensionBounds F hcubic) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        Nat.clog 3 (NumberField.classNumber F) + 2 := by
  let G := MaxUnramifiedProPGaloisGroup F 3
  let _ : FiniteDimensional (ZMod 3)
      (Module.Dual (ZMod 3)
        (IntegralCohomologyThreeTorsion G 3)) :=
    D.degreeZero_finite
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
      _ ≤ 2 + Module.finrank (ZMod 3)
          (Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2)) :=
        Nat.add_le_add_right D.degreeZero_finrank_le_two _
      _ ≤ 2 + Nat.clog 3 (NumberField.classNumber F) :=
        Nat.add_le_add_left D.degreeOne_finrank_le 2
      _ = Nat.clog 3 (NumberField.classNumber F) + 2 := Nat.add_comm _ _

/-- Cubic specialization of the dimension-only endpoint data. -/
def CubicWingbergEndpointDimensionBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (WingbergEndpointDimensionBounds F hcubic)

theorem relation_bound_of_cubicWingbergEndpointDimensionBounds
    (h : CubicWingbergEndpointDimensionBounds)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        Nat.clog 3 (NumberField.classNumber F) + 2 := by
  obtain ⟨D⟩ := h F hcubic
  exact relation_bound_of_wingbergEndpointDimensionBounds F hcubic D

end Submission.Tower.WingbergNumericalBridge
