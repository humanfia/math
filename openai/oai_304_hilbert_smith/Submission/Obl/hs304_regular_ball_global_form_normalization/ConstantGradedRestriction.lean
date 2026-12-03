import Submission.Obl.hs304_regular_ball_global_form_normalization.DerivedSplitting
import Submission.Lib.HS304SheetGeometry.Source

/-! Exact open restriction of the actual finite constant graded models. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance constantGradedRestrictionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantGradedRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi
local instance constantGradedRestrictionExact {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The canonical coefficient restriction isomorphism assembles degreewise
into an actual chain isomorphism of the zero-differential models. -/
def openRestrictionConstantGradedIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (I : ℤ → Type) :
    ((openSheafRestriction i hi).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (constantGradedComplex X.top I) ≅ constantGradedComplex U.top I :=
  HomologicalComplex.Hom.isoOfComponents (fun r =>
    (Submission.Lib.HS304SheetGeometry.openConstantIso ℝ (TopCat.ofHom i) hi).app
      (ModuleCat.of ℝ (I r → ℝ))) (by
        intro r s hrs
        simp [gradedComplex])

/-- The actual bounded-below derived restriction of a finite constant
model is its coefficient-identical model on the smaller open test. -/
def derivedRestrictionConstantGradedIso {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (I : ℤ → Type) (S : Finset ℤ)
    (hIS : ∀ r, r ∉ S → IsEmpty (I r)) :
    (openSheafRestriction i hi).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (constantGradedPlus X.top I S hIS)) ≅
      DerivedCategory.Plus.Q.obj (constantGradedPlus U.top I S hIS) :=
  ((Submission.Lib.HS304DerivedSheaves.exactDerivedFactors
    (openSheafRestriction i hi)).app (constantGradedPlus X.top I S hIS)).symm ≪≫
    DerivedCategory.Plus.Q.mapIso ((CochainComplex.Plus.ι (RealSheaf U.top)).preimageIso
      (openRestrictionConstantGradedIso i hi I))

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
