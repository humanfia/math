-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/OpenConstantCompact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConstantCompactComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology

noncomputable section

local instance openConstantCompactChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable {X : TopCat.{0}} [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Compact cohomology of the ambient constant complex on an open subset
is the actual constant compact cohomology of the open subspace itself. -/
def ambientConstantCompactCohomologyOpenIso (U : Opens X) (q : ℤ) :
    compactDerivedSectionCohomology U
        ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
          (locallyConstantModuleSheaf ℝ X)) q ≅
      constantCompactCohomology (TopCat.of U) q :=
  ambientConstantCompactCohomologyIso U q

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
