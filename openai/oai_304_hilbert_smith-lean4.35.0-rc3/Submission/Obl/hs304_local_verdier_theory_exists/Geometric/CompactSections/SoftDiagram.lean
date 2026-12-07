-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/SoftDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.SoftAcyclic
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedDiagram

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafCharacters

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

attribute [local instance] compactDerivedAdditive

/-- On any LCH base, the actual native compact-section unit computes every
bounded-below complex of compact-extending sheaves, on every open set. -/
theorem compactDerivedSectionsUnit_compactExtension_isIso (U : Opens X)
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, HasCompactSectionExtension (L.obj.X n)) :
    IsIso ((compactDerivedSectionsUnit U).app L) := by
  apply rightDerivedFunctorPlusUnit_isIso_of_extensionClass
    (compactSectionsFunctor U) HasCompactSectionExtension
    (fun e h => hasCompactSectionExtension_of_iso e h)
    (fun A hA => by have := hA; exact injective_hasCompactSectionExtension A)
    (fun A B hA hB => hasCompactSectionExtension_biprod A B hA hB)
    (fun S hS h₁ h₂ => hasCompactSectionExtension_of_shortExact S hS h₁ h₂)
    (fun S hS h₁ => compactSections_shortExact_of_compact_extension_kernel hS h₁ U)
    L hL

/-- The compact-extension computation respects all actual native compact
corestriction maps, by the naturality of the derived units. -/
def compactDerivedSectionsDiagramOnCompactExtensionIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, HasCompactSectionExtension (L.obj.X n)) :
    compactSectionComplexPlusDiagram L ⋙ DerivedCategory.Plus.Q ≅
      compactDerivedSectionsDiagram (DerivedCategory.Plus.Q.obj L) := by
  refine NatIso.ofComponents (fun U => ?_) ?_
  · have := compactDerivedSectionsUnit_compactExtension_isIso U L hL
    exact asIso ((compactDerivedSectionsUnit U).app L)
  · intro U V i
    exact ((compactCorestrictionNatTrans i).rightDerivedFunctorPlus_fac_app L).symm

/-- Native cohomology of a compact-extending model is its actual compact-
section cohomology diagram, naturally on all opens. -/
def compactDerivedCohomologyDiagramOnCompactExtensionIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, HasCompactSectionExtension (L.obj.X n)) (q : ℤ) :
    compactDerivedCohomologyDiagram (DerivedCategory.Plus.Q.obj L) q ≅
      compactSectionComplexCohomologyDiagram L.obj q :=
  (Functor.isoWhiskerRight (compactDerivedSectionsDiagramOnCompactExtensionIso L hL)
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) q)).symm ≪≫
    Functor.isoWhiskerLeft (compactSectionComplexPlusDiagram L)
      (Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso (ModuleCat.{0} K))
          (DerivedCategory.homologyFunctor (ModuleCat.{0} K) q) ≪≫
        Functor.isoWhiskerLeft (CochainComplex.Plus.ι (ModuleCat.{0} K))
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} K) q))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
