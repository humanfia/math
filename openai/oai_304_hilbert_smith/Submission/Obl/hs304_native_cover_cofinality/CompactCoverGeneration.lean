-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/CompactCoverGeneration.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_compact_source_germ_calculus.GermFinal
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_core_image_duality
open scoped ZeroObject

noncomputable section

local instance coverGenerationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance coverGenerationTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Two supported subcategories from an actual open cover thickly generate
the continuous compact-source category on a compact test space. This uses
the accepted cutoff envelope, retaining its actual retract witnesses. -/
theorem compact_open_cover_generates (X : TestSpace) [CompactSpace X.top]
    (U V : Opens X.top) (hcover : U ⊔ V = ⊤) :
    (coreSupportIn X.top U ⊔ coreSupportIn X.top V).triangEnvelope = ⊤ := by
  let P := coreSupportIn X.top (U : Set X.top)
  let Q := coreSupportIn X.top (V : Set X.top)
  let : P.IsTriangulated := coreSupportIn_triangulated _ _
  let : Q.IsTriangulated := coreSupportIn_triangulated _ _
  let : (P ⊔ Q).Nonempty := ⟨⟨0, Or.inl P.prop_zero⟩⟩
  let R := (P ⊔ Q).triangEnvelope
  have hUV : (U : Set X.top)ᶜ ⊆ V := by
    intro x hx
    have h : x ∈ U ∨ x ∈ V := by
      change x ∈ (U ⊔ V : Opens X.top)
      rw [hcover]
      trivial
    exact h.resolve_left hx
  apply le_antisymm le_top
  intro A _
  obtain ⟨A₀, i₀, p₀, hip, hcut⟩ := cutoffEnvelope X A
  obtain ⟨c⟩ := hcut (U : Set X.top)ᶜ V U.isOpen.isClosed_compl V.isOpen hUV
  let C₀ : TestCategory X.top := ⟨c.obj, c.mem⟩
  let s : C₀ ⟶ A₀ := ObjectProperty.homMk c.hom
  obtain ⟨E, g, h, hT⟩ := distinguished_cocone_triangle s
  have hc : Q C₀ := by
    change compactSupportIn X.top V c.obj
    apply (compactSupportIn_iff_cohomology X.top V c.obj).mpr
    exact ⟨c.supp, c.isCompact_supp, c.supp_subset, c.supportedIn⟩
  have hE : P E := by
    change compactSupportIn X.top U E.obj
    apply (compactSupportIn_iff_cohomology X.top U E.obj).mpr
    refine ⟨(c.nbhd : Set X.top)ᶜ, c.nbhd.isOpen.isClosed_compl.isCompact, ?_, ?_⟩
    · intro x hx
      by_contra hxU
      exact hx (c.subset_nbhd hxU)
    · intro x hx r
      exact c.stalkZero_cone _ _ ((testObjects X.top).ι.map_distinguished _ hT)
        x (by simpa using hx) r
  have hC : R C₀ := (P ⊔ Q).le_triangEnvelope C₀ (Or.inr hc)
  have hER : R E := (P ⊔ Q).le_triangEnvelope E (Or.inl hE)
  have hA₀ : R A₀ := R.ext_of_isTriangulatedClosed₂ _ hT hC hER
  exact R.prop_of_retract (⟨i₀, p₀, hip⟩ : Retract A A₀) hA₀

end
end Submission.Obl.hs304_native_cover_cofinality
