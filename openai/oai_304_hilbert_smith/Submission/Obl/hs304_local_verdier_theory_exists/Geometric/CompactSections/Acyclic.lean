-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/Acyclic.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.FlabbyExact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Flasque
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Derived
import Submission.Lib.HS304SheafCharacters.AcyclicExtensionClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

local instance compactAcyclicAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

/-- Flabby sheaves have no positive compact-support sheaf cohomology. -/
theorem compactSectionCohomology_isZero_flabby (U : Opens X)
    (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] (n : ℕ) :
    IsZero (compactSectionCohomology U (n + 1) F) := by
  apply Submission.Lib.HS304SheafCharacters.rightDerived_isZero_of_extensionClass
    (compactSectionsFunctor U) TopCat.Sheaf.IsFlasque
    (fun e h => by
      letI := h
      exact sheaf_isFlasque_of_retract e.inv e.hom e.inv_hom_id)
    (fun A hA => by letI := hA; exact injectiveSheaf_isFlasque A)
    (fun S hS h₁ h₂ => by
      letI := h₁
      letI := h₂
      exact moduleSheaf_quotient_isFlasque hS)
    (fun S hS h₁ => by
      letI := h₁
      exact compactSections_shortExact_of_flabby_kernel hS U) F inferInstance n

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
