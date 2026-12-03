import Submission.Obl.hs304_compact_cylinder_neutral.FiberStalk
import Submission.Obl.hs304_compact_cylinder_neutral.CompactRestriction
import Submission.Obl.hs304_compact_cylinder_neutral.CompactCohomology
import Submission.Lib.HS304DerivedSheaves.DerivedAcyclicComposition
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

/-! Proper base change at a point in the actual bounded-below derived
categories. Restriction of injectives to the compact fibre is acyclic for
global sections by compact section extension. -/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {W Y : TopCat.{0}} [T2Space W]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) W)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]
  [HasDerivedCategory (ModuleCat.{0} K)]

/-- Restricting a bounded-below injective complex to a compact fibre gives
an acyclic complex for the purpose of deriving global sections. -/
theorem fiber_globalSections_unit_isIso
    (f : W ⟶ Y) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) (y : Y)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) (fiberSpace f y))]
    (L : CochainComplex.Plus (InjectiveObject (TopCat.Sheaf (ModuleCat.{0} K) W))) :
    IsIso ((moduleSheafGlobalSections (K := K) (fiberSpace f y)).rightDerivedFunctorPlusUnit.app
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))) := by
  have : CompactSpace (fiberSpace f y) := isCompact_iff_compactSpace.mp (hK y)
  apply compact_globalSections_rightDerivedFunctorPlusUnit_isIso
  intro n
  change HasCompactSectionExtension
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj
      ((InjectiveObject.ι _).obj (L.obj.X n)))
  exact hasCompactSectionExtension_pullback_of_isInducing (fiberInclusion f y)
    (fiberInclusion_isInducing f y) _ (injective_hasCompactSectionExtension _)

/-- The derived direct-image stalk is naturally the derived global sections
of the actual inverse image on the compact fibre. -/
def derivedProperStalkIso
    (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) (y : Y)
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) (fiberSpace f y))] :
    derivedPushforward (R := K) f ⋙ (sheafStalk (K := K) y).rightDerivedFunctorPlus ≅
      derivedPullback (R := K) (fiberInclusion f y) ⋙
        (moduleSheafGlobalSections (K := K) (fiberSpace f y)).rightDerivedFunctorPlus :=
  (derivedCompositionIsoOfExactRight (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f)
    (sheafStalk (K := K) y)).symm ≪≫
  derivedPlusNatIso (properStalkIso f hf hK y) ≪≫
  derivedCompositionIsoOfAcyclic
    (TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y))
    (moduleSheafGlobalSections (K := K) (fiberSpace f y))
    (fiber_globalSections_unit_isIso f hK y)

end
end Submission.Obl.hs304_compact_cylinder_neutral
