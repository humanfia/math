-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ClosedCoverSheaf.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedCoverSections
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedSubsetSheaf
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedSubsetSurjection
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SheafKernels

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- The constant-coefficient restriction-and-difference complex for two
subspaces, formed in the actual category of module sheaves. -/
def closedCoverSheafComplex (A B : Set X) : ShortComplex (X.Sheaf (ModuleCat.{0} R)) where
  X₁ := locallyConstantModuleSheaf R R X
  X₂ := subsetCoefficientSheaf R X A ⊞ subsetCoefficientSheaf R X B
  X₃ := subsetCoefficientSheaf R X (A ∩ B)
  f := biprod.lift (ambientCoefficientRestriction R X A) (ambientCoefficientRestriction R X B)
  g := biprod.fst ≫ subsetCoefficientRestriction R X A (A ∩ B) Set.inter_subset_left -
    biprod.snd ≫ subsetCoefficientRestriction R X B (A ∩ B) Set.inter_subset_right
  zero := by
    simp only [Preadditive.comp_sub, ← Category.assoc, biprod.lift_fst, biprod.lift_snd,
      ambientCoefficientRestriction_comp, sub_self]

theorem closedCoverSheafComplex_f_sections (A B : Set X) (U : (Opens X)ᵒᵖ)
    (s : LocallyConstant U.unop R) :
    sheafBiprodSectionsEquiv R X _ _ U
      (((closedCoverSheafComplex R X A B).f.hom.app U).hom s) =
        (((ambientCoefficientRestriction R X A).hom.app U).hom s,
         ((ambientCoefficientRestriction R X B).hom.app U).hom s) := by
  apply Prod.ext
  · exact congrArg (fun m => (m.hom.app U).hom s)
      (biprod.lift_fst (ambientCoefficientRestriction R X A) (ambientCoefficientRestriction R X B))
  · exact congrArg (fun m => (m.hom.app U).hom s)
      (biprod.lift_snd (ambientCoefficientRestriction R X A) (ambientCoefficientRestriction R X B))

theorem closedCoverSheafComplex_exact_and_mono (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) :
    (closedCoverSheafComplex R X A B).Exact ∧ Mono (closedCoverSheafComplex R X A B).f := by
  apply sheaf_exact_and_mono_of_sections R X
  · intro U t
    constructor
    · intro ht
      let p : LocallyConstant {x : A | (x.1 : X) ∈ U.unop} R ×
          LocallyConstant {x : B | (x.1 : X) ∈ U.unop} R :=
        sheafBiprodSectionsEquiv R X _ _ U t
      have hagree : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B) (hu : x ∈ U.unop),
          p.1 ⟨⟨x, ha⟩, hu⟩ = p.2 ⟨⟨x, hb⟩, hu⟩ := by
        intro x ha hb hu
        have hx := congrArg
          (fun s : LocallyConstant {y : ↥(A ∩ B) | (y.1 : X) ∈ U.unop} R =>
            s ⟨⟨x, ha, hb⟩, hu⟩) ht
        exact sub_eq_zero.mp hx
      obtain ⟨s, hsA, hsB⟩ := closedCover_preimage_sections_glue R A B U.unop
        hA hB hcover p.1 p.2 hagree
      refine ⟨s, ?_⟩
      apply (sheafBiprodSectionsEquiv R X _ _ U).injective
      rw [closedCoverSheafComplex_f_sections]
      apply Prod.ext
      · exact LocallyConstant.ext fun x => hsA x
      · exact LocallyConstant.ext fun x => hsB x
    · rintro ⟨s, rfl⟩
      have hz := congrArg (fun m => (m.hom.app U).hom s)
        (closedCoverSheafComplex R X A B).zero
      exact hz
  · intro U s t hst
    change LocallyConstant U.unop R at s t
    have hp := congrArg (sheafBiprodSectionsEquiv R X _ _ U) hst
    rw [closedCoverSheafComplex_f_sections, closedCoverSheafComplex_f_sections] at hp
    apply LocallyConstant.ext
    intro x
    have hx : (x.1 : X) ∈ A ∪ B := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact congrArg (fun p : LocallyConstant {y : A | (y.1 : X) ∈ U.unop} R ×
          LocallyConstant {y : B | (y.1 : X) ∈ U.unop} R =>
        p.1 ⟨⟨x.1, hx⟩, x.2⟩) hp
    · exact congrArg (fun p : LocallyConstant {y : A | (y.1 : X) ∈ U.unop} R ×
          LocallyConstant {y : B | (y.1 : X) ∈ U.unop} R =>
        p.2 ⟨⟨x.1, hx⟩, x.2⟩) hp

theorem closedCoverSheafComplex_exact (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) : (closedCoverSheafComplex R X A B).Exact :=
  (closedCoverSheafComplex_exact_and_mono R X A B hA hB hcover).1

/-- The finite closed-cover sequence of actual constant-coefficient sheaves
is short exact. -/
theorem closedCoverSheafComplex_shortExact (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) : (closedCoverSheafComplex R X A B).ShortExact := by
  obtain ⟨he, hm⟩ := closedCoverSheafComplex_exact_and_mono R X A B hA hB hcover
  let := hm
  have : Epi (subsetCoefficientRestriction R X A (A ∩ B) Set.inter_subset_left) :=
    subsetCoefficientRestriction_epi R X A (A ∩ B) Set.inter_subset_left (hA.inter hB)
  have : Epi (closedCoverSheafComplex R X A B).g := by
    apply epi_of_epi_fac
      (f := (biprod.inl : subsetCoefficientSheaf R X A ⟶
        subsetCoefficientSheaf R X A ⊞ subsetCoefficientSheaf R X B))
      (h := subsetCoefficientRestriction R X A (A ∩ B) Set.inter_subset_left)
    simp [closedCoverSheafComplex, Preadditive.comp_sub]
  exact ⟨he⟩

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
