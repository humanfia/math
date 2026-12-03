import Submission.Obl.hs304_compact_cylinder_neutral.ProperBaseChangeMate
import Submission.Obl.hs304_compact_cylinder_neutral.IteratedMateUnits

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

/-- Proper base change transports invertibility of the actual horizontal
projection unit through a compact-source direct image. -/
theorem properBaseChange_unit_isIso_on_push
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y}))
    (hu : ∀ y : Y', Topology.IsInducing (fiberInclusion f' y ≫ u))
    (hr : ∀ y : Y', Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y})
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) W))
    [IsIso ((derivedPullbackPushforwardAdjunction u).unit.app A)] :
    IsIso ((derivedPullbackPushforwardAdjunction v).unit.app ((derivedPushforward f).obj A)) := by
  have hη := properDerivedBaseChangeMateIso_unit f f' u v h hf hK hf' hK' hu hr A
  have : IsIso ((derivedPullbackPushforwardAdjunction v).unit.app
      ((derivedPushforward f).obj A) ≫ (derivedPushforward v).map
        ((properDerivedBaseChangeMateIso f f' u v h hf hK hf' hK' hu hr).hom.app A)) := by
    rw [← hη]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp this

/-- In the other direction of the same proper square, invertibility of
the actual unit pulls back to the new base. Double mate conjugacy supplies
the necessary invertible square of inverse images. -/
theorem properBaseChange_unit_isIso_on_pull
    (f : W ⟶ Y) (f' : W' ⟶ Y') (u : W' ⟶ W) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)
    (hf : IsClosedMap f) (hK : ∀ y : Y, IsCompact (f ⁻¹' {y}))
    (hf' : IsClosedMap f') (hK' : ∀ y : Y', IsCompact (f' ⁻¹' {y}))
    (hu : ∀ y : Y', Topology.IsInducing (fiberInclusion f' y ≫ u))
    (hr : ∀ y : Y', Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y})
    (A : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} K) Y))
    [IsIso ((derivedPullbackPushforwardAdjunction f).unit.app A)] :
    IsIso ((derivedPullbackPushforwardAdjunction f').unit.app ((derivedPullback v).obj A)) := by
  have : IsIso (((mateEquiv (derivedPullbackPushforwardAdjunction (R := K) u)
      (derivedPullbackPushforwardAdjunction (R := K) v)).symm
      (TwoSquare.mk _ _ _ _
        (rightDerivedSquareIso (sheafPushforwardSquareIso f f' u v h)).hom)).natTrans) := by
    change IsIso (properDerivedBaseChangeMateIso f f' u v h hf hK hf' hK' hu hr).hom
    infer_instance
  exact adjunction_unit_isIso_of_baseChange
    (derivedPullbackPushforwardAdjunction f) (derivedPullbackPushforwardAdjunction f')
    (derivedPullbackPushforwardAdjunction v) (derivedPullbackPushforwardAdjunction u)
    (rightDerivedSquareIso (sheafPushforwardSquareIso f f' u v h)) A

end
end Submission.Obl.hs304_compact_cylinder_neutral
