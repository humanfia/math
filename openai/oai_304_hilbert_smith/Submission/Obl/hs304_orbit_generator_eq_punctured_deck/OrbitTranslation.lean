-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0994, commit 80947159 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/OrbitTranslation.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304TestTopology.CanonicalConstants

set_option autoImplicit false
set_option maxHeartbeats 30000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- Pullback of locally constant coefficient sections along a continuous map. -/
def locallyConstantSheafPull (K : Type) [Field K] {X Y : TopCat.{0}} (f : X ⟶ Y) :
    locallyConstantModuleSheaf K Y ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj (locallyConstantModuleSheaf K X) where
  hom :=
    { app := fun U => ModuleCat.ofHom (LocallyConstant.comapₗ K
        ⟨fun x => ⟨f x.val, x.property⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      naturality := by intros; rfl }

/-- The coefficient-one comparison identifies the actual constant sheaf map
with pullback of locally constant functions. -/
theorem constantSheafLocallyConstantIso_push (K : Type) [Field K]
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantModulePush K (ModuleCat.of K K) f ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map
          (constantSheafLocallyConstantIso K X).hom =
      (constantSheafLocallyConstantIso K Y).hom ≫ locallyConstantSheafPull K f := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology Y) _ _
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj
      (locallyConstantModuleSheaf K X)).property
  change constantModuleUnit K (ModuleCat.of K K) Y ≫
      ((constantModulePush K (ModuleCat.of K K) f).hom ≫ _) = _
  rw [← Category.assoc, constantModulePush_unit]
  have hX : constantModuleUnit K (ModuleCat.of K K) X ≫
      (canonicalConstantToLocallyConstant K X).hom = constantToLocallyConstant K X :=
    toSheafify_sheafifyLift _ _ _
  have hY : constantModuleUnit K (ModuleCat.of K K) Y ≫
      (canonicalConstantToLocallyConstant K Y).hom = constantToLocallyConstant K Y :=
    toSheafify_sheafifyLift _ _ _
  change Functor.whiskerLeft (Opens.map f).op
      (constantModuleUnit K (ModuleCat.of K K) X ≫
        (canonicalConstantToLocallyConstant K X).hom) =
    constantModuleUnit K (ModuleCat.of K K) Y ≫
      ((canonicalConstantToLocallyConstant K Y).hom ≫ (locallyConstantSheafPull K f).hom)
  rw [hX, ← Category.assoc, hY]
  rfl

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
