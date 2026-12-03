import Submission.Obl.hs304_compact_cylinder_neutral.ProperBaseChange
import Submission.Obl.hs304_compact_cylinder_neutral.DerivedMateUnits

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {W Y W' Y' : TopCat.{0}}
  [T2Space W] [T2Space W']
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) W)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) W')]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y')]

/-- Proper base change as the actual adjunction mate of the canonically
composed square of right derived direct images. -/
def properDerivedBaseChangeMateIso
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y}))
    (hu : ∀ y : Y', Topology.IsInducing (fiberInclusion f' y ≫ u))
    (hr : ∀ y : Y', Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y}) :
    derivedPushforward (R := K) f ⋙ derivedPullback (R := K) v ≅
      derivedPullback (R := K) u ⋙ derivedPushforward (R := K) f' := by
  apply rightDerivedMateIso
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) v)
    (sheafPushforwardSquareIso f f' u v h)
    (properSheafBaseChangeIso f f' u v h hf hK hf' hK' hu hr)
  · exact sheafBaseChangeOfPushIso_unit f f' u v
      (sheafPushforwardSquareIso f f' u v h)
  · apply derivedComposition_acyclic_of_cochainUnit
    intro L
    apply closed_compact_rightDerivedFunctorPlusUnit_isIso_of_fiberExtension f' hf' hK'
    intro n
    change HasCompactFiberExtension f'
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) u).obj
        ((InjectiveObject.ι _).obj (L.obj.X n)))
    exact hasCompactFiberExtension_pullback f' u hu _

/-- The proper base-change isomorphism retains the exact unit identity
for the two horizontal inverse-image/direct-image adjunctions. -/
theorem properDerivedBaseChangeMateIso_unit
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y}))
    (hu : ∀ y : Y', Topology.IsInducing (fiberInclusion f' y ≫ u))
    (hr : ∀ y : Y', Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y})
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) W)) :
    (derivedPushforward f).map ((derivedPullbackPushforwardAdjunction u).unit.app A) ≫
        (rightDerivedSquareIso (sheafPushforwardSquareIso f f' u v h)).hom.app
          ((derivedPullback u).obj A) =
      (derivedPullbackPushforwardAdjunction v).unit.app ((derivedPushforward f).obj A) ≫
        (derivedPushforward v).map
          ((properDerivedBaseChangeMateIso f f' u v h hf hK hf' hK' hu hr).hom.app A) :=
  rightDerivedMate_unit
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) u)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) v)
    (sheafPushforwardSquareIso f f' u v h) A

end
end Submission.Obl.hs304_compact_cylinder_neutral
