-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/ConstantCohomologyLine.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.LocalIsomorphism
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.DerivedHomologyNaturality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- If restrictions from the whole space are isomorphisms on a neighborhood
basis, the canonical constant-presheaf counit identifies the sheafification
with the constant sheaf on the global value. -/
def constantSheafificationIsoOfTopRestriction
    (P : X.Presheaf (ModuleCat.{0} K))
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsIso (P.map (homOfLE (show U ≤ ⊤ from le_top)).op)) :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj (P.obj (op ⊤)) ≅
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj P := by
  let α := (constantPresheafAdj (ModuleCat.{0} K)
    (isTerminalTop (α := Opens X))).counit.app P
  have := sheafificationMap_isIso_of_neighborhood_isIso α (by
    intro x V hxV
    obtain ⟨U, hxU, hUV, hU⟩ := h x V hxV
    exact ⟨U, hxU, hUV, hU⟩)
  exact asIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).map α)

variable [T2Space X] [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- An actual global H_c line and invertible actual corestrictions on a
neighborhood basis identify the actual compact-dual cohomology SHEAF with
the constant coefficient line. No arbitrary transition maps are supplied. -/
def compactDualCohomologyConstantSheafIso
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (r : ℤ)
    (e : compactDerivedSectionCohomology (⊤ : Opens X) A (-r) ≅ ModuleCat.of K K)
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsIso ((compactDerivedCohomologyDiagram A (-r)).map
        (homOfLE (show U ≤ ⊤ from le_top)))) :
    (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj (op A)) ≅
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
        (ModuleCat.of K K) := by
  let D := Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K
  let P : X.Presheaf (ModuleCat.{0} K) :=
    (compactDerivedCohomologyDiagram A (-r)).op ⋙ D
  let ep := constantSheafificationIsoOfTopRestriction P (by
    intro x V hxV
    obtain ⟨U, hxU, hUV, hU⟩ := h x V hxV
    letI := hU
    refine ⟨U, hxU, hUV, ?_⟩
    change IsIso (D.map (((compactDerivedCohomologyDiagram A (-r)).map
      (homOfLE (show U ≤ ⊤ from le_top))).op))
    infer_instance)
  let ec : P.obj (op ⊤) ≅ ModuleCat.of K K :=
    (D.mapIso e.op).symm ≪≫ (LinearMap.ringLmapEquivSelf K K K).toModuleIso
  exact rawDerivedCompactDualHomologyDiagramIso A r ≪≫ ep.symm ≪≫
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).mapIso ec

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
