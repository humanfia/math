-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/CompactCohomologyHomeomorph.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedComparisons
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedSubsetCohomology

/-! Actual constant compact-support cohomology under proper homeomorphisms. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance homeoCompactChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual degree-q compact derived sections of the actual constant sheaf. -/
abbrev constantCompactCohomology (X : TopCat.{0}) (q : ℤ) : ModuleCat.{0} ℝ :=
  compactDerivedSectionCohomology (⊤ : Opens X)
    ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj (locallyConstantModuleSheaf ℝ X)) q

/-- Actual constant compact-support cohomology is unchanged under a
homeomorphism, using its actual proper direct image and coefficient-one map. -/
def compactConstantCohomologyHomeoIso {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (e : X ≃ₜ Y) (q : ℤ) : constantCompactCohomology Y q ≅ constantCompactCohomology X q := by
  let f := (TopCat.isoOfHomeo e).hom
  let F := locallyConstantModuleSheaf ℝ X
  letI := closedEmbeddingPushforward_exact (K := ℝ) f e.isClosedEmbedding
  let a := (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).mapIso
      (homeoLocallyConstantSheafIso e) ≪≫
    (exactDerivedSingleIso (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) 0 F).symm
  let b := (compactDerivedSections (⊤ : Opens Y)).mapIso a ≪≫
    ((compactDerivedProperIso f e.isProperMap (⊤ : Opens Y)).app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F)).symm
  exact (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q).mapIso b

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
