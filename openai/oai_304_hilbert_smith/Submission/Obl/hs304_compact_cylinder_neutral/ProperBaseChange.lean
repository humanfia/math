import Submission.Obl.hs304_compact_cylinder_neutral.OrdinaryBaseChange
import Submission.Obl.hs304_compact_cylinder_neutral.FiberAcyclic
import Submission.Obl.hs304_compact_cylinder_neutral.PullbackFibers

/-! Proper base change obtained by deriving the ordinary adjunction mate.
The acyclicity criterion is checked on each compact fibre of the source
map, rather than imposed on inverse images on the whole source. -/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {W Y W' Y' : TopCat.{0}}
  [T2Space W] [T2Space W']
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) W)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y)]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) W')]
  [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} K) Y')]

/-- Proper base change on the actual bounded-below derived sheaf categories.
The fibre conditions express the cartesian hypothesis without fixing a
particular topological pullback object. This is obtained from the ordinary
mate and the canonical derived-composition comparisons. -/
def properDerivedBaseChangeIso
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y}))
    (hu : ∀ y : Y', Topology.IsInducing (fiberInclusion f' y ≫ u))
    (hr : ∀ y : Y', Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y}) :
    derivedPushforward (R := K) f ⋙ derivedPullback (R := K) v ≅
      derivedPullback (R := K) u ⋙ derivedPushforward (R := K) f' :=
  (derivedCompositionIsoOfExactRight (TopCat.Sheaf.pushforward (ModuleCat.{0} K) f)
    (TopCat.Sheaf.pullback (ModuleCat.{0} K) v)).symm ≪≫
  derivedPlusNatIso (properSheafBaseChangeIso f f' u v h hf hK hf' hK' hu hr) ≪≫
  derivedPullbackPushforwardIsoOfFiberInducing f' hf' hK' u hu

/-- Proper derived base change from the categorical cartesian square. -/
def properDerivedBaseChangeIsoOfIsPullback
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (sq : IsPullback u f' f v)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y})) :
    derivedPushforward (R := K) f ⋙ derivedPullback (R := K) v ≅
      derivedPullback (R := K) u ⋙ derivedPushforward (R := K) f' :=
  properDerivedBaseChangeIso f f' u v sq.w.symm hf hK hf' hK'
    (pullbackSquare_fiber_isInducing sq) (pullbackSquare_fiber_range sq)

end
end Submission.Obl.hs304_compact_cylinder_neutral
