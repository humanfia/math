-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Presheaf.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Corestriction
import Submission.Lib.HS304Transgression.FieldCohomology

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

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

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
