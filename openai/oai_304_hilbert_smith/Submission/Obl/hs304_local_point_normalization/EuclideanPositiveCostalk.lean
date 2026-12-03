import Submission.Obl.hs304_local_point_normalization.EuclideanSupports
import Submission.Obl.hs304_local_point_normalization.SupportedCoordinateCostalk
import Submission.Obl.hs304_local_point_normalization.PointSupportIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance positiveCostalkDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance positiveCostalkLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- The top scalar coordinate from the coordinate induction is a literal
positive-degree derived costalk line. -/
def coordinateCostalkTopLine (p : ℕ) :
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (0 : Fin (p + 1) → ℝ)))).obj (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex (TopCat.of (Fin (p + 1) → ℝ)))⟦((p + 1 : ℕ) : ℤ)⟧) ≃ₗ[ℝ] ℝ := by
  let X := TopCat.of (Fin (p + 1) → ℝ)
  let R := injectiveResolution (realConstant X)
  let D := Classical.choice (SupportCalc.coordinateSupportCalculation
    (K := TopCat.of (Fin (p + 1) → ℝ)) (Homeomorph.refl (Fin (p + 1) → ℝ))
    (constantResolution_convexComplexData (p + 1) R)).2
  have hcast : ((p + 1 : ℕ) : ℤ) = (p + 1 : ℤ) := by omega
  rw [hcast] at D
  let e := coordinateSupportedCocycleEquiv R.cochainComplex (p + 1 : ℤ)
  let c := D.coord.comp e.symm.toLinearMap
  apply SupportedHom.pointCostalkLinearEquivOfCoordinate X 0 R p c
    (D.surjective.comp e.symm.surjective)
  intro s
  change D.coord (e.symm s) = 0 ↔ _
  rw [D.exact]
  constructor
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, (coordinateVanishesOn_iff R.cochainComplex t).mp ht, hd⟩
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, (coordinateVanishesOn_iff R.cochainComplex t).mpr ht, hd⟩

/-- All positive costalk degrees other than the ambient dimension vanish. -/
theorem coordinateCostalk_positive_vanish (N p : ℕ) (hq : (p + 1 : ℤ) ≠ (N : ℤ)) :
    Subsingleton ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (0 : Fin N → ℝ)))).obj (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex (TopCat.of (Fin N → ℝ)))⟦((p + 1 : ℕ) : ℤ)⟧) := by
  let X := TopCat.of (Fin N → ℝ)
  let R := injectiveResolution (realConstant X)
  have hvan := (SupportCalc.coordinateSupportCalculation
    (K := TopCat.of (Fin N → ℝ)) (Homeomorph.refl (Fin N → ℝ))
    (constantResolution_convexComplexData N R)).1
  apply SupportedHom.pointCostalk_subsingleton_of_supportedBoundaries X 0 R p
  intro s
  obtain ⟨t, ht, hd⟩ := hvan ((p + 1 : ℤ) - 1) (p + 1 : ℤ) (by ring) hq s.val
    ((coordinateVanishesOn_iff R.cochainComplex s.val).mpr s.property.1) s.property.2
  exact ⟨t, (coordinateVanishesOn_iff R.cochainComplex t).mp ht, hd⟩

end

end Submission.Obl.hs304_local_point_normalization
