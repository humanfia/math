-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/RawDualModels/DualPresheaf.lean.
-- Inlined from this LOT tree, o164, session x0609, commit 2692212b37a38a5c41f13602de59b5ab5d4a3fd7;
-- Submission/Lib/HS304CompactSections/CompactDual/Presheaf.lean.
-- Reuse of the shared candidate definitions pending its acceptance.
-- Adapted from: here:o164
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.CompactCorestriction
import Submission.Lib.HS304Transgression.FieldCohomology

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

/-- The actual compact-section linear dual, with restriction dual to extension by zero. -/
def compactDualPresheaf (F : X.Sheaf (ModuleCat.{0} K)) : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} K :=
  (compactSectionDiagram F).op ⋙
    Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K

/-- Every restriction of this presheaf is onto; sheafhood needs c-softness separately. -/
theorem compactDualPresheaf_restriction_surjective (F : X.Sheaf (ModuleCat.{0} K))
    {U V : Opens X} (hUV : U ≤ V) :
    Function.Surjective ((compactDualPresheaf F).map (homOfLE hUV).op) :=
  LinearMap.dualMap_surjective_of_injective (compactCorestrict_injective F hUV)

end

end Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionModels
