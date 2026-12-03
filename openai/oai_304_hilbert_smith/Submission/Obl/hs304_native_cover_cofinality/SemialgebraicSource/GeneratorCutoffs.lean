-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/GeneratorCutoffs.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/GeneratorCutoffs.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.NativeCutoffClosure
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SemialgebraicKernel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped ZeroObject

noncomputable section

local instance generatorSemiCutoffDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

namespace PolyCutoff

/-- The source geometry needed by the actual cutoff construction. Both
supported coefficient complexes are the accepted o184 objects. -/
def HasSourceCutoffPieces {n d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin n → ℝ))
    (f : C(↥K.space, (TestSpace.sphere d).top)) : Prop :=
  ∀ (F V : Set (Fin n → ℝ)), IsCompact F → F ⊆ K.space → IsOpen V → F ⊆ V →
    ∃ U C : Set (Fin n → ℝ),
      IsOpen ((Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧ IsCompact (C \ U) ∧ C ⊆ K.space ∧
      semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
        (Poly.subsetCoefficientComplex (TopCat.of ↥K.space)
          ((Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' C))) ∧
      semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
        (Poly.subsetCoefficientComplex (TopCat.of ↥K.space)
          ((Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' (C \ U))))

/-- Closed source pieces give an actual semialgebraic generator cutoff.
The target neighbourhood is the complement of the image of the closed
source complement, as in accepted o184 `Poly.GeneratorCutoff`. Unlike its
test-object existential, this construction retains semialgebraic membership
of the particular source kernel. -/
theorem generator_hasCutoffsIn_of_sourcePieces {n d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere d).top)) (hpieces : HasSourceCutoffPieces K f) :
    Submission.Obl.hs304_native_cover_cofinality.HasNativeCutoffs (semialgebraicObjects d)
      ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) := by
  letI : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact n K hK)
  letI : T2Space (TestSpace.sphere d).top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
  intro Z O hZ hO hZO
  let F : Set (Fin n → ℝ) := (Subtype.val : ↥K.space → Fin n → ℝ) '' (f ⁻¹' Z)
  have hF : IsCompact F := (hZ.preimage f.continuous).isCompact.image continuous_subtype_val
  have hFK : F ⊆ K.space := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (hO.preimage f.continuous)
  have hFV : F ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    change y ∈ (Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' V
    rw [hVeq]
    exact hZO hy
  obtain ⟨U₀, C₀, hU, hFU, hUC, hCV, hCc, _, _, hCsemi, hBsemi⟩ :=
    hpieces F V hF hFK hV hFV
  let U : Set ↥K.space := Subtype.val ⁻¹' U₀
  let C : Set ↥K.space := Subtype.val ⁻¹' C₀
  have hC : IsCompact C := (hCc.isClosed.preimage continuous_subtype_val).isCompact
  let N : Opens (TestSpace.sphere d).top := ⟨(f '' Uᶜ)ᶜ,
    (f.continuous.isClosedMap _ hU.isClosed_compl).isOpen_compl⟩
  have hZN : Z ⊆ N := by
    intro y hy
    change y ∉ f '' Uᶜ
    rintro ⟨x, hx, hxy⟩
    apply hx
    exact hFU ⟨x, by change f x ∈ Z; rw [hxy]; exact hy, rfl⟩
  have hNU : f ⁻¹' (N : Set (TestSpace.sphere d).top) ⊆ U := by
    intro x hx
    by_contra hxu
    exact hx ⟨x, hxu, rfl⟩
  have hCO : f '' C ⊆ O := by
    rintro y ⟨x, hx, rfl⟩
    have hxV : x ∈ (Subtype.val : ↥K.space → Fin n → ℝ) ⁻¹' V := hCV hx
    rw [hVeq] at hxV
    exact hxV
  have hboundary : semialgebraicObjects d ((derivedPush (TopCat.ofHom f)).obj
      (Poly.subsetCoefficientComplex (TopCat.of ↥K.space) (C \ U))) := hBsemi
  obtain ⟨hB, hS, hSupp, hiso⟩ := cutoff_properties (X := TopCat.of ↥K.space) f C U hC hU
    (Set.preimage_mono hUC) hCsemi hboundary
  exact ⟨{
    obj := (derivedPush (TopCat.ofHom f)).obj
      (Poly.cutoffCoefficientComplex (TopCat.of ↥K.space) C U)
    mem := Submission.Lib.HS304SemialgebraicWitt.semialgebraicObjects_le d _ hB
    hom := (derivedPush (TopCat.ofHom f)).map
      (Poly.cutoffToConstantComplex (TopCat.of ↥K.space) C U hC.isClosed hU
        (Set.preimage_mono hUC))
    supp := f '' C
    isCompact_supp := hS
    supp_subset := hCO
    supportedIn := hSupp
    nbhd := N
    subset_nbhd := hZN
    isIso_nbhd := hiso N hNU }, hB⟩

end PolyCutoff

end
end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource
