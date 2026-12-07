-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0994, commit 83c9761b (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedOrbitTranslation.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.LiteralOrbitTranslation
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedInvariantPush
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance derivedOrbitChoice (Z : TopCat.{0}) :
    HasDerivedCategory (CoeffSheaf ℝ Z) := Submission.Lib.HS304SheafWitt.derivedChoice Z

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

/-- The exact real orbit generator is intertwined with the actual derived
inverse translation by the prescribed degree-zero orbit unit. -/
theorem canonicalRealOrbitGenerator_derivedPushUnit :
    (DerivedCategory.Plus.singleFunctor (CoeffSheaf ℝ (orbitBase (p := p) (X := X))) 0).map
        ((canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).hom ≫
          (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (orbitBase (p := p) (X := X))).map
            (orbitGenerator (p := p) (X := X)) ≫
          (canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).inv) ≫
      canonicalDegreeZeroPushUnit ℝ
        (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))
        (constantModuleSheaf ℝ realComplexPlaneModule (TopCat.of X)) =
    canonicalDegreeZeroPushUnit ℝ
        (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))
        (constantModuleSheaf ℝ realComplexPlaneModule (TopCat.of X)) ≫
      derivedInvariantPushEnd ℝ
        (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))
        (TopCat.ofHom (orbitInverseTranslation (p := p) (X := X)))
        (orbitInverseTranslation_over (p := p) (X := X))
        (canonicalConstantDerivedPush ℝ realComplexPlaneModule
          (TopCat.ofHom (orbitInverseTranslation (p := p) (X := X)))) := by
  rw [canonicalRealOrbitGenerator_eq_invariantPush]
  exact canonicalConstantDerivedPush_invariant ℝ
    (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))
    (TopCat.ofHom (orbitInverseTranslation (p := p) (X := X)))
    (orbitInverseTranslation_over (p := p) (X := X)) realComplexPlaneModule

/-- When the actual orbit unit is invertible, conjugating the literal real
orbit generator by that unit gives the canonical derived inverse translation. -/
theorem canonicalRealOrbitGenerator_conjugate_derivedPushUnit
    [IsIso (canonicalDegreeZeroPushUnit ℝ
      (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))
      (constantModuleSheaf ℝ realComplexPlaneModule (TopCat.of X)))] :
    let q := TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X)
    let g := TopCat.ofHom (orbitInverseTranslation (p := p) (X := X))
    let u := canonicalDegreeZeroPushUnit ℝ q
      (constantModuleSheaf ℝ realComplexPlaneModule (TopCat.of X))
    inv u ≫
      (DerivedCategory.Plus.singleFunctor (CoeffSheaf ℝ (orbitBase (p := p) (X := X))) 0).map
        ((canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).hom ≫
          (moduleSheafRestrictScalars (algebraMap ℝ ℂ) (orbitBase (p := p) (X := X))).map
            (orbitGenerator (p := p) (X := X)) ≫
          (canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).inv) ≫ u =
      derivedInvariantPushEnd ℝ q g (orbitInverseTranslation_over (p := p) (X := X))
        (canonicalConstantDerivedPush ℝ realComplexPlaneModule g) := by
  dsimp only
  rw [canonicalRealOrbitGenerator_derivedPushUnit, IsIso.inv_hom_id_assoc]

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
