-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/PresheafLocalQuasiIso.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.PresheafLocalExactness
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.NonnegativeComplexPlus
import Submission.Lib.HS304SheafCharacters.QuasiIsoExtensionClass

/-! Cofinal sectionwise quasi-isomorphisms induce actual stalk and sheaf quasi-isomorphisms. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [Ring R] (X : TopCat.{0})

abbrev presheafSectionsFunctor (U : Opens X) :
    TopCat.Presheaf (ModuleCat.{0} R) X ⥤ ModuleCat.{0} R :=
  (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} R)).obj (op U)

scoped instance presheafSectionsFunctor_additive (U : Opens X) :
    (presheafSectionsFunctor R X U).Additive where
  map_add := rfl

scoped instance moduleSheafification_additive : (moduleSheafification R X).Additive :=
  inferInstanceAs ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).Additive)

/-- Acyclicity only needs to hold on a cofinal family of neighbourhoods. -/
theorem presheaf_stalk_acyclic_of_locally_acyclic
    (C : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) X) ℤ)
    (hC : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ U ∧
        (((presheafSectionsFunctor R X V).mapHomologicalComplex (.up ℤ)).obj C).Acyclic)
    (x : X) :
    (((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).mapHomologicalComplex
      (.up ℤ)).obj C).Acyclic := by
  intro n
  exact presheaf_stalk_exact_of_locally_exact R X (C.sc n)
    (fun y U hy => by
      obtain ⟨V, hyV, hVU, hV⟩ := hC y U hy
      exact ⟨V, hyV, hVU, hV n⟩) x

variable {R X}
    {L M : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) X) ℤ} (f : L ⟶ M)

private theorem locally_acyclic_mappingCone
    (hf : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ U ∧
        QuasiIso (((presheafSectionsFunctor R X V).mapHomologicalComplex (.up ℤ)).map f)) :
    ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ U ∧
        (((presheafSectionsFunctor R X V).mapHomologicalComplex (.up ℤ)).obj
          (CochainComplex.mappingCone f)).Acyclic := by
  intro x U hxU
  obtain ⟨V, hxV, hVU, hV⟩ := hf x U hxU
  have hc := (Submission.Lib.HS304SheafCharacters.quasiIso_iff_mappingCone_acyclic _).mp hV
  exact ⟨V, hxV, hVU, fun n => (hc n).of_iso
    (CochainComplex.mappingCone.mapHomologicalComplexIso f
      (presheafSectionsFunctor R X V)).symm⟩

theorem presheaf_stalk_quasiIso_of_locally_quasiIso
    (hf : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ U ∧
        QuasiIso (((presheafSectionsFunctor R X V).mapHomologicalComplex (.up ℤ)).map f))
    (x : X) : QuasiIso
      (((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).mapHomologicalComplex (.up ℤ)).map f) := by
  have hc := presheaf_stalk_acyclic_of_locally_acyclic R X
    (CochainComplex.mappingCone f) (locally_acyclic_mappingCone f hf) x
  apply (Submission.Lib.HS304SheafCharacters.quasiIso_iff_mappingCone_acyclic _).mpr
  intro n
  exact (hc n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso f
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x))

/-- Degreewise actual sheafification of the same map is a quasi-isomorphism. -/
theorem sheafification_quasiIso_of_locally_quasiIso
    (hf : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ U ∧
        QuasiIso (((presheafSectionsFunctor R X V).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso (((moduleSheafification R X).mapHomologicalComplex (.up ℤ)).map f) := by
  have hc (x : X) := presheaf_stalk_acyclic_of_locally_acyclic R X
    (CochainComplex.mappingCone f) (locally_acyclic_mappingCone f hf) x
  have hE : (((moduleSheafification R X).mapHomologicalComplex (.up ℤ)).obj
      (CochainComplex.mappingCone f)).Acyclic := by
    intro n
    exact sheafification_exact_of_stalk_exact R X ((CochainComplex.mappingCone f).sc n)
      (fun x => hc x n)
  apply (Submission.Lib.HS304SheafCharacters.quasiIso_iff_mappingCone_acyclic _).mpr
  intro n
  exact (hE n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso f
    (moduleSheafification R X))

variable {L M : CochainComplex (TopCat.Presheaf (ModuleCat.{0} R) X) ℕ}

/-- The useful nonnegative version, transported by the natural extension
by zero, uses the same actual degreewise sheafification. -/
theorem sheafification_quasiIso_of_locally_quasiIso_nat (f : L ⟶ M)
    (hf : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ (V : Opens X), x ∈ V ∧ V ≤ U ∧
        QuasiIso (((presheafSectionsFunctor R X V).mapHomologicalComplex (.up ℕ)).map f)) :
    QuasiIso (((moduleSheafification R X).mapHomologicalComplex (.up ℕ)).map f) := by
  let e := ComplexShape.embeddingUpIntGE 0
  have hz : QuasiIso (((moduleSheafification R X).mapHomologicalComplex (.up ℤ)).map
      (HomologicalComplex.extendMap f e)) := by
    apply sheafification_quasiIso_of_locally_quasiIso
    intro x U hxU
    obtain ⟨V, hxV, hVU, hV⟩ := hf x U hxU
    have hq : QuasiIso (HomologicalComplex.extendMap
        (((presheafSectionsFunctor R X V).mapHomologicalComplex (.up ℕ)).map f) e) := by
      have := hV
      infer_instance
    exact ⟨V, hxV, hVU, (quasiIso_iff_of_arrow_mk_iso _ _
      (mapExtendArrowIso (presheafSectionsFunctor R X V) L e f)).mpr hq⟩
  have he : QuasiIso (HomologicalComplex.extendMap
      (((moduleSheafification R X).mapHomologicalComplex (.up ℕ)).map f) e) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (mapExtendArrowIso (moduleSheafification R X) L e f)).mp hz
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mp he

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
