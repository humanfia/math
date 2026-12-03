-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/RegionalSourceCutoffs.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1074, Submission/Obl/hs304_translated_pole_localization_data/RegionalSourceCutoffs.lean.
-- Existing attribution follows; accepted cutoff factorization is imported.
-- Adapted from this LOT tree, o194 session x0978, commit 337be569.
-- Source: Submission/Obl/hs304_geometric_pole_rows/RegionalSourceCutoffs.lean.
import Submission.Obl.hs304_supported_global_region_contraction.RegionalCutoffs
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SemialgebraicKernel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_supported_global_region_contraction.RegionalSource

open Submission.Obl.hs304_native_cover_cofinality
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped ZeroObject

noncomputable section

local instance regionalSourceDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- Certificates for the particular source kernel, before choosing the
actual target cutoff and its prescribed map to the generator. -/
def HasKernelPieces {m n : ℕ}
    (P : ObjectProperty (Ambient (TestSpace.sphere n).top)) (W : Set (TestSpace.sphere n).top)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ))
    (f : C(↥K.space, (TestSpace.sphere n).top)) : Prop :=
  ∀ (F V : Set (Fin m → ℝ)), IsCompact F → F ⊆ K.space → IsOpen V → F ⊆ V →
    (∀ x : ↥K.space, x.val ∈ V → f x ∈ W) →
    ∃ U C : Set (Fin m → ℝ),
      IsOpen ((Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' U) ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ V ∧ IsCompact C ∧
      semialgebraicObjects n ((derivedPush (TopCat.ofHom f)).obj
        (Poly.subsetCoefficientComplex (TopCat.of ↥K.space) (Subtype.val ⁻¹' C))) ∧
      semialgebraicObjects n ((derivedPush (TopCat.ofHom f)).obj
        (Poly.subsetCoefficientComplex (TopCat.of ↥K.space) (Subtype.val ⁻¹' (C \ U)))) ∧
      P ((derivedPush (TopCat.ofHom f)).obj
        (Poly.cutoffCoefficientComplex (TopCat.of ↥K.space) (Subtype.val ⁻¹' C)
          (Subtype.val ⁻¹' U)))

-- Adapted from this desk's SemialgebraicSource/GeneratorCutoffs.lean,
-- originally same-tree o173/x0756/db2b3e7. Retains a certificate for the
-- precise kernel object instead of erasing it in a membership existential.
/-- Source kernel certificates construct regional cutoffs with their
actual support, prescribed morphism and neighbourhood isomorphism. -/
theorem generator_cutoffs {m n : ℕ}
    (P : ObjectProperty (Ambient (TestSpace.sphere n).top)) (W : Set (TestSpace.sphere n).top)
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (f : C(↥K.space, (TestSpace.sphere n).top)) (hpieces : HasKernelPieces P W K f) :
    Regional.HasCutoffs P W
      ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex (TopCat.of ↥K.space))) := by
  letI : CompactSpace ↥K.space := isCompact_iff_compactSpace.mp
    (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact m K hK)
  letI : T2Space (TestSpace.sphere n).top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
  intro Z O hZ hO hZO hOW
  let F : Set (Fin m → ℝ) := (Subtype.val : ↥K.space → Fin m → ℝ) '' (f ⁻¹' Z)
  have hF : IsCompact F := (hZ.preimage f.continuous).isCompact.image continuous_subtype_val
  have hFK : F ⊆ K.space := by rintro x ⟨y, _, rfl⟩; exact y.property
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (hO.preimage f.continuous)
  have hFV : F ⊆ V := by
    rintro x ⟨y, hy, rfl⟩
    change y ∈ (Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' V
    rw [hVeq]
    exact hZO hy
  have hVW : ∀ x : ↥K.space, x.val ∈ V → f x ∈ W := by
    intro x hx
    apply hOW
    change x ∈ f ⁻¹' O
    rw [← hVeq]
    exact hx
  obtain ⟨U₀, C₀, hU, hFU, hUC, hCV, hCc, hCsemi, hBsemi, hP⟩ :=
    hpieces F V hF hFK hV hFV hVW
  let U : Set ↥K.space := Subtype.val ⁻¹' U₀
  let C : Set ↥K.space := Subtype.val ⁻¹' C₀
  have hC : IsCompact C := (hCc.isClosed.preimage continuous_subtype_val).isCompact
  let N : Opens (TestSpace.sphere n).top := ⟨(f '' Uᶜ)ᶜ,
    (f.continuous.isClosedMap _ hU.isClosed_compl).isOpen_compl⟩
  have hZN : Z ⊆ N := by
    intro y hy
    change y ∉ f '' Uᶜ
    rintro ⟨x, hx, hxy⟩
    apply hx
    exact hFU ⟨x, by change f x ∈ Z; rw [hxy]; exact hy, rfl⟩
  have hNU : f ⁻¹' (N : Set (TestSpace.sphere n).top) ⊆ U := by
    intro x hx
    by_contra hxu
    exact hx ⟨x, hxu, rfl⟩
  have hCO : f '' C ⊆ O := by
    rintro y ⟨x, hx, rfl⟩
    have hxV : x ∈ (Subtype.val : ↥K.space → Fin m → ℝ) ⁻¹' V := hCV hx
    rw [hVeq] at hxV
    exact hxV
  have hboundary : semialgebraicObjects n ((derivedPush (TopCat.ofHom f)).obj
      (Poly.subsetCoefficientComplex (TopCat.of ↥K.space) (C \ U))) := hBsemi
  obtain ⟨hB, hS, hSupp, hiso⟩ := Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.PolyCutoff.cutoff_properties
    (X := TopCat.of ↥K.space) f C U hC hU (Set.preimage_mono hUC) hCsemi hboundary
  exact ⟨{
    obj := (derivedPush (TopCat.ofHom f)).obj
      (Poly.cutoffCoefficientComplex (TopCat.of ↥K.space) C U)
    mem := Submission.Lib.HS304SemialgebraicWitt.semialgebraicObjects_le n _ hB
    hom := (derivedPush (TopCat.ofHom f)).map
      (Poly.cutoffToConstantComplex (TopCat.of ↥K.space) C U hC.isClosed hU
        (Set.preimage_mono hUC))
    supp := f '' C
    isCompact_supp := hS
    supp_subset := hCO
    supportedIn := hSupp
    nbhd := N
    subset_nbhd := hZN
    isIso_nbhd := hiso N hNU }, hP⟩

end

end Submission.Obl.hs304_supported_global_region_contraction.RegionalSource
