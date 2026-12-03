-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/SoftAcyclic.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.SoftExact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Acyclic
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.FlabbyComplex
import Submission.Lib.HS304SheafCharacters.CompactExtensionSums

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafCharacters

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

local instance softAcyclicCompactAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

/-- The actual positive compact-support cohomology vanishes for sheaves
having compact-neighborhood section extension. -/
theorem compactSectionCohomology_isZero_compactExtension (U : Opens X)
    (F : X.Sheaf (ModuleCat.{0} K)) (hF : HasCompactSectionExtension F) (n : ℕ) :
    IsZero (compactSectionCohomology U (n + 1) F) := by
  apply rightDerived_isZero_of_extensionClass
    (compactSectionsFunctor U) HasCompactSectionExtension
    (fun e h => hasCompactSectionExtension_of_iso e h)
    (fun A hA => by letI := hA; exact injective_hasCompactSectionExtension A)
    (fun S hS h₁ h₂ => hasCompactSectionExtension_of_shortExact S hS h₁ h₂)
    (fun S hS h₁ => compactSections_shortExact_of_compact_extension_kernel hS h₁ U)
    F hF n

/-- Actual compact sections preserve bounded-below quasi-isomorphisms of
compact-extending complexes, including ordinary open extensions of flabby ones. -/
theorem compactSections_map_quasiIso_compactExtension
    {L M : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ} (f : L ⟶ M) [QuasiIso f]
    (b : ℤ) [L.IsStrictlyGE b] [M.IsStrictlyGE b]
    (hL : ∀ n : ℤ, HasCompactSectionExtension (L.X n))
    (hM : ∀ n : ℤ, HasCompactSectionExtension (M.X n)) (U : Opens X) :
    QuasiIso (((compactSectionsFunctor U).mapHomologicalComplex (.up ℤ)).map f) := by
  apply map_quasiIso_of_extensionClass
    (compactSectionsFunctor U) HasCompactSectionExtension
    (fun A hA => by letI := hA.injective; exact injective_hasCompactSectionExtension A)
    (fun e h => hasCompactSectionExtension_of_iso e h)
    (fun A B hA hB => hasCompactSectionExtension_biprod A B hA hB)
    (fun S hS h₁ h₂ => hasCompactSectionExtension_of_shortExact S hS h₁ h₂)
    (fun S hS h₁ => compactSections_shortExact_of_compact_extension_kernel hS h₁ U)
    f b hL hM

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
