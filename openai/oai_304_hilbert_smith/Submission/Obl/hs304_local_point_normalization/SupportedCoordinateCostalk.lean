import Submission.Obl.hs304_local_point_normalization.SupportedCostalkLinear
import Submission.Obl.hs304_local_point_normalization.SupportedSectionHomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization.SupportedHom
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance coordinateDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance coordinateAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance coordinateSupportAdditive (X : TopCat.{0}) [T1Space X] (z : X) :
    (supportedSectionFunctor X z).Additive := supportedSectionFunctor_additive X z

/-- A geometric scalar coordinate on supported cocycles gives the literal
positive-degree costalk line. -/
def pointCostalkLinearEquivOfCoordinate (X : TopCat.{0}) [T2Space X]
    (z : X) (I : InjectiveResolution (realConstant X)) (p : ℕ)
    (c : pointSupportedCocycles X z I.cochainComplex (p + 1 : ℤ) →ₗ[ℝ] ℝ)
    (hc : Function.Surjective c)
    (hex : ∀ s, c s = 0 ↔ ∃ t : (I.cochainComplex.X ((p + 1 : ℤ) - 1)).obj.obj (op ⊤),
      t ∈ supportedSectionModule X z (I.cochainComplex.X ((p + 1 : ℤ) - 1)) ∧
      (I.cochainComplex.d ((p + 1 : ℤ) - 1) (p + 1 : ℤ)).hom.app (op ⊤) t = s.val) :
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex X)⟦((p + 1 : ℕ) : ℤ)⟧) ≃ₗ[ℝ] ℝ :=
  (pointCostalkSupportedHomologyLinearEquiv X z I p).trans
    (pointSupportedHomologyEquiv X z I.cochainComplex (p + 1 : ℤ) c hc hex)

/-- Supported primitive lifting gives vanishing of the literal
positive-degree costalk Hom group. -/
theorem pointCostalk_subsingleton_of_supportedBoundaries (X : TopCat.{0}) [T2Space X]
    (z : X) (I : InjectiveResolution (realConstant X)) (p : ℕ)
    (h : ∀ s : pointSupportedCocycles X z I.cochainComplex (p + 1 : ℤ),
      ∃ t : (I.cochainComplex.X ((p + 1 : ℤ) - 1)).obj.obj (op ⊤),
        t ∈ supportedSectionModule X z (I.cochainComplex.X ((p + 1 : ℤ) - 1)) ∧
        (I.cochainComplex.d ((p + 1 : ℤ) - 1) (p + 1 : ℤ)).hom.app (op ⊤) t = s.val) :
    Subsingleton ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex X)⟦((p + 1 : ℕ) : ℤ)⟧) := by
  have hzero := (pointSupportedComplex_exactAt_of_lifting X z I.cochainComplex
    (p + 1 : ℤ) h).isZero_homology
  letI := ModuleCat.isZero_iff_subsingleton.mp hzero
  exact (pointCostalkSupportedHomologyLinearEquiv X z I p).injective.subsingleton

end
end Submission.Obl.hs304_local_point_normalization.SupportedHom
