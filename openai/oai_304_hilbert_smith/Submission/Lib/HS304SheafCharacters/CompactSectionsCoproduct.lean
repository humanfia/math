-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactSectionFiniteSupport
import Submission.Lib.HS304SheafCharacters.CoproductProjections

/-!
# Global sections commute with algebraic coproducts on compact bases

Coordinate projections recover each coefficient, giving injectivity of
the canonical map. Compact finite support gives surjectivity. This is
the degree-zero part of the compact cohomology/direct-sum argument.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] (X : TopCat.{0})

/-- Global sections as a module-valued functor. -/
def moduleSheafGlobalSections : TopCat.Sheaf (ModuleCat.{0} K) X ⥤ ModuleCat.{0} K :=
  TopCat.Sheaf.forget (ModuleCat.{0} K) X ⋙
    (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op ⊤)

scoped instance moduleSheafGlobalSections_additive :
    (moduleSheafGlobalSections (K := K) X).Additive where
  map_add := rfl

variable {X} {ι : Type} (F : ι → TopCat.Sheaf (ModuleCat.{0} K) X)

/-- The canonical map summing global sections of the individual summands. -/
def coproductSectionsMap :
    (⨁ i, (moduleSheafGlobalSections X).obj (F i)) →ₗ[K]
      (moduleSheafGlobalSections X).obj (∐ F) :=
  DirectSum.toModule K ι _ (fun i => ((moduleSheafGlobalSections X).map (Sigma.ι F i)).hom)

/-- Each coordinate is recovered by the corresponding sheaf projection. -/
theorem component_coproductSectionsMap (i : ι) :
    (((moduleSheafGlobalSections X).map (coproductProjection F i)).hom).comp
        (coproductSectionsMap F) =
      DirectSum.component K ι (fun i => (moduleSheafGlobalSections X).obj (F i)) i := by
  apply DirectSum.linearMap_ext
  intro j
  ext z
  simp only [LinearMap.comp_apply, coproductSectionsMap, DirectSum.toModule_lof]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  by_cases h : j = i
  · subst j
    simp
  · simp [ι_coproductProjection_ne F j i h, DirectSum.component.of, h]

/-- The map is injective on every base, since coordinate projections exist. -/
theorem coproductSectionsMap_injective : Function.Injective (coproductSectionsMap F) := by
  intro s t hst
  apply DirectSum.ext_component K
  intro i
  rw [← component_coproductSectionsMap F i]
  exact congrArg (fun u => (moduleSheafGlobalSections X).map (coproductProjection F i) u) hst

/-- Compactness makes the canonical section map surjective. -/
theorem coproductSectionsMap_surjective [CompactSpace X] :
    Function.Surjective (coproductSectionsMap F) := by
  intro s
  obtain ⟨t, ht⟩ := section_finite_projector F s
  refine ⟨∑ i ∈ t, DirectSum.lof K ι
    (fun i => (moduleSheafGlobalSections X).obj (F i)) i
      ((moduleSheafGlobalSections X).map (coproductProjection F i) s), ?_⟩
  have heq : (moduleSheafGlobalSections X).map
      (coproductSubsetProjector (K := K) F (t : Set ι)) =
      ∑ i ∈ t, (moduleSheafGlobalSections X).map (coproductProjection F i) ≫
        (moduleSheafGlobalSections X).map (Sigma.ι F i) := by
    rw [coproductFiniteProjector_eq_sum, Functor.map_sum]
    simp only [Functor.map_comp]
  calc
    _ = ∑ i ∈ t, (moduleSheafGlobalSections X).map (Sigma.ι F i)
        ((moduleSheafGlobalSections X).map (coproductProjection F i) s) := by
      simp only [map_sum, coproductSectionsMap, DirectSum.toModule_lof]
    _ = ((moduleSheafGlobalSections X).map
        (coproductSubsetProjector (K := K) F (t : Set ι))) s := by
      rw [heq]
      simp
    _ = s := ht

/-- The global sections of the actual sheaf coproduct are the direct sum
of the global section modules when the base is compact. -/
def compactSectionsCoproductLinearEquiv [CompactSpace X] :
    (⨁ i, (moduleSheafGlobalSections X).obj (F i)) ≃ₗ[K]
      (moduleSheafGlobalSections X).obj (∐ F) :=
  LinearEquiv.ofBijective (coproductSectionsMap F)
    ⟨coproductSectionsMap_injective F, coproductSectionsMap_surjective F⟩

/-- The categorical coproduct comparison for global sections on a compact base. -/
def compactSectionsCoproductIso [CompactSpace X] :
    (∐ fun i => (moduleSheafGlobalSections X).obj (F i)) ≅
      (moduleSheafGlobalSections X).obj (∐ F) :=
  ModuleCat.coprodIsoDirectSum (fun i => (moduleSheafGlobalSections X).obj (F i)) ≪≫
    (compactSectionsCoproductLinearEquiv F).toModuleIso

@[reassoc (attr := simp)]
theorem ι_compactSectionsCoproductIso_hom [CompactSpace X] (i : ι) :
    Sigma.ι (fun i => (moduleSheafGlobalSections X).obj (F i)) i ≫
      (compactSectionsCoproductIso F).hom = (moduleSheafGlobalSections X).map (Sigma.ι F i) := by
  change Sigma.ι _ i ≫ (ModuleCat.coprodIsoDirectSum _).hom ≫
    ModuleCat.ofHom (coproductSectionsMap F) = _
  rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
  ext s
  simp [coproductSectionsMap]

/-- The constructed isomorphism has exactly the canonical comparison map. -/
theorem compactSectionsCoproductIso_hom_eq [CompactSpace X] :
    (compactSectionsCoproductIso F).hom = sigmaComparison (moduleSheafGlobalSections X) F := by
  apply Sigma.hom_ext
  intro i
  simp

scoped instance moduleSheafGlobalSections_preservesCoproduct [CompactSpace X] :
    PreservesColimit (Discrete.functor F) (moduleSheafGlobalSections X) := by
  have : IsIso (sigmaComparison (moduleSheafGlobalSections X) F) := by
    rw [← compactSectionsCoproductIso_hom_eq F]
    infer_instance
  exact PreservesCoproduct.of_iso_comparison _ _

end

end Submission.Lib.HS304SheafCharacters
