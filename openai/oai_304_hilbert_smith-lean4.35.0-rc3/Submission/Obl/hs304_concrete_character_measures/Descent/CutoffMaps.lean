-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CutoffMaps.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CutoffFrames

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus.Poly
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cutoffMapDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- The actual cutoff inclusion into the constant real single, in any degree. -/
def cutoffToConstantSingle (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) (q : ℤ) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj (cutoffCoefficientSheaf X C U) ⟶
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj (realConstant X) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map
    (cutoffCoefficientInclusion X C U hC hU hUC ≫ (realConstantLocallyConstantIso X).inv)

/-- The specified cutoff map, as well as its source and target, becomes
invertible under every actual inverse image landing in the open cutoff. -/
theorem cutoffToConstantSingle_pullback_isIso_of_range {X N : TopCat.{0}} (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (k : N ⟶ X) (hkU : Set.range k ⊆ U) (q : ℤ) :
    IsIso ((derivedPullback (R := ℝ) k).map
      (cutoffToConstantSingle X C U hC hU hUC q)) := by
  let O : Opens X := ⟨U, hU⟩
  let R := coefficientRestriction ℝ O
  let a := cutoffCoefficientInclusion X C U hC hU hUC ≫
    (realConstantLocallyConstantIso X).inv
  haveI : IsIso (R.map (cutoffCoefficientInclusion X C U hC hU hUC)) :=
    cutoffCoefficientInclusion_restriction_isIso X C U hC hU hUC
  haveI : IsIso (R.map a) := by
    dsimp only [a]
    rw [R.map_comp]
    infer_instance
  haveI : IsIso ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (openInclusion O)).map a) :=
    (NatIso.isIso_map_iff
      (openRestrictionPullbackIso ℝ (openInclusion O) (openInclusion_isOpenEmbedding O)) a).mp
        (show IsIso (R.map a) from inferInstance)
  haveI : IsIso ((derivedPullback (R := ℝ) (openInclusion O)).map
      (cutoffToConstantSingle X C U hC hU hUC q)) :=
    exactDerived_single_map_isIso
      (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) (openInclusion O)) a q
  let r : N ⟶ TopCat.of O :=
    TopCat.ofHom ⟨fun x => ⟨k x, hkU ⟨x, rfl⟩⟩, k.hom.continuous.subtype_mk _⟩
  let e := Submission.Obl.hs304_compact_character_class_covariance.derivedPullbackFactorIso
    (openInclusion O) k r (by ext x; rfl)
  haveI : IsIso (((derivedPullback (R := ℝ) (openInclusion O)) ⋙
      derivedPullback (R := ℝ) r).map (cutoffToConstantSingle X C U hC hU hUC q)) := by
    change IsIso ((derivedPullback (R := ℝ) r).map
      ((derivedPullback (R := ℝ) (openInclusion O)).map
        (cutoffToConstantSingle X C U hC hU hUC q)))
    infer_instance
  exact (NatIso.isIso_map_iff e _).mpr inferInstance

end
end Submission.hs304_concrete_character_measures.Descent
