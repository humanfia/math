-- Adapted from: here:o164
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304TestTopology.OpenExtension

set_option autoImplicit false

namespace Submission.Lib.HS304CompactSourceFunctors

open CategoryTheory CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openRestrictionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance openRestrictionAdditiveInst {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

local instance openRestrictionExactInst {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The actual exact restriction, with its canonical comparison on every complex. -/
def ambientOpenRestriction (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : OpenRestriction X U i hi where
  functor := (openSheafRestriction i hi).rightDerivedFunctorPlus
  comparison := Submission.Lib.HS304DerivedSheaves.exactDerivedFactors _
  additive := inferInstance
  commShift := inferInstance
  distinguished := by
    intro T hT
    exact Functor.map_distinguished _ T hT
  comparisonShift := by
    dsimp [Submission.Lib.HS304DerivedSheaves.exactDerivedFactors]
    infer_instance

end

end Submission.Lib.HS304CompactSourceFunctors
