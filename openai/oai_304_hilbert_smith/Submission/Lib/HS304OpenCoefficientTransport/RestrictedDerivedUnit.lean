-- Adapted from: here:o166
-- Source: session x0611, commit 026b779, Submission/Obl/hs304_concrete_character_measures/RestrictedDerivedUnit.lean.
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304OpenCoefficientTransport

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- Postcomposing the actual derived unit with an exact functor is
invertible whenever the ordinary composite is exact. -/
theorem restrictedDerivedUnit_isIso
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] [G.PreservesHomology] [(F ⋙ G).PreservesHomology]
    (K : CochainComplex.Plus C) :
    IsIso (G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)) := by
  haveI : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) :=
    Submission.Lib.HS304CoefficientSheaf.rightDerivedFunctorPlusUnit_isIso_of_exact _ K
  haveI : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)) :=
    Submission.Lib.HS304CoefficientSheaf.rightDerivedFunctorPlusUnit_isIso_of_exact _ _
  haveI : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)) := by
    rw [← Submission.Lib.HS304TestTopology.derivedCompositionIso_hom_fac_cochain F G K]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)) _

end
end Submission.Lib.HS304OpenCoefficientTransport
