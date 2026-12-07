-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/CompactHomeomorphismDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.ProperCorestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedDiagram
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactCohomologyHomeomorph

/-! Homeomorphism transport of the full actual constant compact-cohomology diagram. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance compactHomeoDiagramChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

abbrev locallyConstantComplex (X : TopCat.{0}) : Ambient X :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (locallyConstantModuleSheaf ℝ X)

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

abbrev locallyConstantCompactDiagram (X : TopCat.{0}) [T2Space X] (q : ℤ) : Opens X ⥤ ModuleCat.{0} ℝ :=
  compactDerivedCohomologyDiagram (locallyConstantComplex X) q

/-- Actual proper transport under a homeomorphism is compatible with ALL
actual compact cohomology corestrictions, through the same coefficient-one
comparison used for the global compact cohomology calculation. -/
def constantCompactHomeoDiagramIso {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (e : X ≃ₜ Y) (q : ℤ) :
    Opens.map (TopCat.isoOfHomeo e).hom ⋙ locallyConstantCompactDiagram X q ≅
      locallyConstantCompactDiagram Y q := by
  let f := (TopCat.isoOfHomeo e).hom
  letI := closedEmbeddingPushforward_exact (K := ℝ) f e.isClosedEmbedding
  let α : locallyConstantComplex Y ≅ (derivedPush f).obj (locallyConstantComplex X) :=
    (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).mapIso
        (homeoLocallyConstantSheafIso e) ≪≫
      (exactDerivedSingleIso (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) 0
        (locallyConstantModuleSheaf ℝ X)).symm
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q
  let eU (U : Opens Y) :
      compactDerivedSectionCohomology ((Opens.map f).obj U) (locallyConstantComplex X) q ≅
        compactDerivedSectionCohomology U (locallyConstantComplex Y) q :=
    H.mapIso ((compactDerivedProperIso f e.isProperMap U).app (locallyConstantComplex X) ≪≫
      (compactDerivedSections U).mapIso α.symm)
  refine NatIso.ofComponents eU ?_
  intro U V i
  let hpre : (Opens.map f).obj U ≤ (Opens.map f).obj V := fun x hx => i.le hx
  have hp := congrArg (fun t => t.app (locallyConstantComplex X))
    (compactDerivedProperIso_corestrict (R := ℝ) f e.isProperMap i.le)
  change (compactDerivedProperIso f e.isProperMap U).hom.app (locallyConstantComplex X) ≫
      (compactDerivedCorestrict i.le).app ((derivedPush f).obj (locallyConstantComplex X)) =
    (compactDerivedCorestrict hpre).app (locallyConstantComplex X) ≫
      (compactDerivedProperIso f e.isProperMap V).hom.app (locallyConstantComplex X) at hp
  have hn := (compactDerivedCorestrict (R := ℝ) i.le).naturality α.inv
  change H.map ((compactDerivedCorestrict hpre).app (locallyConstantComplex X)) ≫
      H.map ((compactDerivedProperIso f e.isProperMap V).hom.app (locallyConstantComplex X) ≫
        (compactDerivedSections V).map α.inv) =
    H.map ((compactDerivedProperIso f e.isProperMap U).hom.app (locallyConstantComplex X) ≫
      (compactDerivedSections U).map α.inv) ≫
        H.map ((compactDerivedCorestrict i.le).app (locallyConstantComplex Y))
  rw [← H.map_comp, ← H.map_comp]
  apply congrArg H.map
  rw [← Category.assoc, ← hp, Category.assoc, ← hn, ← Category.assoc]

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
