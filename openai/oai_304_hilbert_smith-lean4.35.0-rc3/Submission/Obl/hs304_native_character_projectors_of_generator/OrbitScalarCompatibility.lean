-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/OrbitScalarCompatibility.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/OrbitScalarCompatibility.lean.
import Submission.Obl.hs304_native_character_projectors_of_generator.ConstantScalarCompatibility
import Submission.Lib.HS304SheafCharacters.RealCharacterSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! The actual constant real coefficient plane and the ordinary orbit-sheaf
comparison intertwine complex scalar multiplication canonically. -/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.Character

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- The exact coefficient map before passing to any sheaf or derived category. -/
def canonicalComplexScalar (a : ℂ) : realComplexPlaneModule ⟶ realComplexPlaneModule :=
  (ModuleCat.restrictScalars (algebraMap ℝ ℂ)).map (a • 𝟙 (ModuleCat.of ℂ ℂ))

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

/-- The actual canonical real orbit comparison carries the actual complex
coefficient multiplication to the original ordinary sheaf scalar. -/
theorem canonicalRealOrbitCoefficientSheafIso_scalar (a : ℂ) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
      (TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X))).map
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{0} ℝ)).map
          (canonicalComplexScalar a)) ≫
        (canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).hom =
      (canonicalRealOrbitCoefficientSheafIso (p := p) (X := X)).hom ≫
        (moduleSheafRestrictScalars (algebraMap ℝ ℂ) orbitBase).map
          (a • 𝟙 (orbitCoefficientSheaf (p := p) (X := X))) := by
  let q : TopCat.of X ⟶ orbitBase (p := p) (X := X) :=
    TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X)
  let P := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q
  have h := congrArg P.map
    (restrictedConstantSheafLocallyConstantIso_scalar ℂ (TopCat.of X) (algebraMap ℝ ℂ) a)
  change P.map ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{0} ℝ)).map
      (canonicalComplexScalar a)) ≫
        P.map (restrictedConstantSheafLocallyConstantIso ℂ (TopCat.of X) (algebraMap ℝ ℂ)).hom =
      P.map (restrictedConstantSheafLocallyConstantIso ℂ (TopCat.of X) (algebraMap ℝ ℂ)).hom ≫
        P.map ((moduleSheafRestrictScalars (algebraMap ℝ ℂ) (TopCat.of X)).map
          (a • 𝟙 (locallyConstantModuleSheaf ℂ (TopCat.of X))))
  simpa only [Functor.map_comp, canonicalComplexScalar] using h

end
end Submission.Obl.hs304_native_character_projectors_of_generator.Character
