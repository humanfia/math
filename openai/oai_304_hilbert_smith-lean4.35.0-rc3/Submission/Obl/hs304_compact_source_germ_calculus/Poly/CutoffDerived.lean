-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/CutoffDerived.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffSupport
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ExactSingleMap
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304CoefficientSheaf Submission.Lib.HS304SheafWitt

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance cutoffDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cutoffDerivedSiteChoice (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of Y)
local instance cutoffDerivedRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (Submission.Lib.HS304TestTopology.topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl

/-- The actual derived cutoff map to the canonical constant real complex,
with the accepted coefficient-one constant/locally-constant comparison. -/
def cutoffToConstantComplex (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) :
    cutoffCoefficientComplex X C U ⟶ realConstantComplex X :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
    (cutoffCoefficientInclusion X C U hC hU hUC ≫ (realConstantLocallyConstantIso X).inv)

/-- The actual derived open restriction sends the cutoff map to an
isomorphism. Its unit comparison on cochain complexes supplies the proof. -/
theorem cutoffToConstantComplex_restriction_isIso_of_le (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C)
    (W : Opens X) (hWU : (W : Set X) ⊆ U) :
    IsIso ((Submission.Lib.HS304TestTopology.topologicalRestriction ℝ W).rightDerivedFunctorPlus.map
      (cutoffToConstantComplex X C U hC hU hUC)) := by
  let O : Opens X := W
  let R := Submission.Lib.HS304TestTopology.topologicalRestriction ℝ O
  have : R.Additive := ⟨by intros; rfl⟩
  have : R.PreservesHomology := Submission.Lib.HS304TestTopology.openRestriction_exact ℝ
    (Submission.Lib.HS304TestTopology.openInclusion O)
    (Submission.Lib.HS304TestTopology.openInclusion_isOpenEmbedding O)
  have : IsIso (R.map (cutoffCoefficientInclusion X C U hC hU hUC)) :=
    cutoffCoefficientInclusion_restriction_isIso_of_le X C U hC hU hUC W hWU
  have : IsIso (R.map
      (cutoffCoefficientInclusion X C U hC hU hUC ≫ (realConstantLocallyConstantIso X).inv)) := by
    rw [R.map_comp]
    infer_instance
  exact exactDerived_single_map_isIso R _ 0

theorem cutoffToConstantComplex_restriction_isIso (X : TopCat.{0}) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) (hUC : U ⊆ C) :
    IsIso ((Submission.Lib.HS304TestTopology.topologicalRestriction ℝ ⟨U, hU⟩).rightDerivedFunctorPlus.map
      (cutoffToConstantComplex X C U hC hU hUC)) :=
  cutoffToConstantComplex_restriction_isIso_of_le X C U hC hU hUC ⟨U, hU⟩ Set.Subset.rfl

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
