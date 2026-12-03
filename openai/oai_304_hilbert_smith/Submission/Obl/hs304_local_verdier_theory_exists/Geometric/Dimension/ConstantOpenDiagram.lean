-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConstantOpenDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenCorestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactHomeomorphismDiagram
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance constantOpenDiagramChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable {X Y : TopCat.{0}} [T2Space X] [T2Space Y]

local instance constantOpenDiagramRestrictionAdditive (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} ℝ)).Additive := ⟨rfl⟩

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Actual constant compact-cohomology diagrams commute with actual open
restriction, naturally in all source opens and all corestriction maps. -/
def constantCompactOpenDiagramIso (i : X ⟶ Y) (hi : IsOpenEmbedding i) (q : ℤ) :
    hi.functor ⋙ locallyConstantCompactDiagram Y q ≅ locallyConstantCompactDiagram X q := by
  let R : RealSheaf Y ⥤ RealSheaf X := hi.sheafPullback (ModuleCat.{0} ℝ)
  letI := openRestriction_exact ℝ i hi
  let e : R.rightDerivedFunctorPlus.obj (locallyConstantComplex Y) ≅ locallyConstantComplex X :=
    exactDerivedSingleIso R 0 (locallyConstantModuleSheaf ℝ Y) ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
        (Submission.Obl.hs304_verdier_sphere_line.pullbackLC hi)
  exact compactDerivedOpenRestrictionCohomologyDiagramIso i hi (locallyConstantComplex Y) q ≪≫
    (compactDerivedCohomologyDiagramFunctor (K := ℝ) (X := X) q).mapIso e

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
