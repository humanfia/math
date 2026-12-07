-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/ContinuousSupport.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_native_cover_cofinality.RetractShift
import Submission.Obl.hs304_native_cover_cofinality.CutoffFactorization
import Submission.Obl.hs304_native_cover_cofinality.CompactCoverGeneration
import Submission.Obl.hs304_native_cover_cofinality.Cofinality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Obl.hs304_open_core_image_duality
open scoped ZeroObject

noncomputable section

local instance continuousSupportDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance continuousSupportTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Adding its shift removes the retract in the accepted cutoff envelope. -/
theorem testObject_sum_shift_hasCutoffs (X : TestSpace) (A : TestCategory X.top) :
    HasCutoffs (A.obj ⊞ A.obj⟦(1 : ℤ)⟧) := by
  obtain ⟨A₀, i₀, p₀, hip, hcut⟩ := cutoffEnvelope X A
  let r : Retract A.obj A₀.obj := ⟨i₀.hom, p₀.hom, congrArg InducedCategory.Hom.hom hip⟩
  exact (sum_shift_mem_of_retract (cutoffObjects X.top) ⟨A₀.property, hcut⟩ r).2

/-- A cutoff inherits vanishing wherever its actual restriction is
invertible and its target vanishes. -/
theorem Cutoff.stalkZero_of_target {X : TopCat.{0}} {B : Ambient X} {S O : Set X}
    (c : Cutoff B S O) (x : X) (hx : x ∈ c.nbhd) (r : ℤ)
    (hB : StalkZero X B x r) : StalkZero X c.obj x r := by
  let i := openInclusion c.nbhd
  have hi := openInclusion_isOpenEmbedding c.nbhd
  let y : TopCat.of c.nbhd := ⟨x, hx⟩
  have hres : StalkZero (TopCat.of c.nbhd) ((restrictTo c.nbhd).obj B) y r :=
    (stalkZero_derivedRestriction_iff i hi B y r).mpr hB
  let : IsIso ((restrictTo c.nbhd).map c.hom) := c.isIso_nbhd
  exact (stalkZero_derivedRestriction_iff i hi c.obj y r).mp
    (hres.of_iso (asIso ((restrictTo c.nbhd).map c.hom)).symm)

/-- Morphisms between the two supported continuous categories factor
through their actual intersection. Stabilizing the target supplies a
cutoff without assuming that retracts themselves have cutoffs. -/
theorem continuous_support_leftLocalizing (X : TestSpace) (U V : Opens X.top)
    (hcover : U ⊔ V = ⊤) :
    (coreSupportIn X.top V).IsVerdierLeftLocalizing (coreSupportIn X.top U) where
  fac {A B} f hA hB := by
    have : T2Space X.top :=
      Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
    obtain ⟨Sₐ, hSₐ, hSₐV, hAsupp⟩ :=
      (compactSupportIn_iff_cohomology X.top V A.obj).mp hA
    obtain ⟨Sᵦ, hSᵦ, hSᵦU, hBsupp⟩ :=
      (compactSupportIn_iff_cohomology X.top U B.obj).mp hB
    have hBS : SupportedIn X.top B.obj Sᵦ := hBsupp
    let B' : Ambient X.top := B.obj ⊞ B.obj⟦(1 : ℤ)⟧
    have hB' : SupportedIn X.top B' Sᵦ := by
      change SupportedIn X.top (B.obj ⊞ B.obj⟦(1 : ℤ)⟧) Sᵦ
      simpa only [Set.union_self, binaryBiproductTriangle, Triangle.mk_obj₂] using
        SupportedIn.of_distinguished₂
        (binaryBiproductTriangle B.obj (B.obj⟦(1 : ℤ)⟧))
        (binaryBiproductTriangle_distinguished _ _) hBS (hBS.shift 1)
    have hZU : (U : Set X.top)ᶜ ∪ Sₐ ⊆ V := by
      rintro x (hx | hx)
      · have h : x ∈ U ∨ x ∈ V := by
          change x ∈ (U ⊔ V : Opens X.top)
          rw [hcover]
          trivial
        exact h.resolve_left hx
      · exact hSₐV hx
    obtain ⟨c⟩ := testObject_sum_shift_hasCutoffs X B
      ((U : Set X.top)ᶜ ∪ Sₐ) V
      (U.isOpen.isClosed_compl.union hSₐ.isClosed) V.isOpen hZU
    let K := c.supp ∩ ((c.nbhd : Set X.top)ᶜ ∪ Sᵦ)
    have hK : IsCompact K := c.isCompact_supp.inter_right
      (c.nbhd.isOpen.isClosed_compl.union hSᵦ.isClosed)
    have hKU : K ⊆ U := by
      rintro x ⟨hx, hxN | hxS⟩
      · by_contra hxU
        exact hxN (c.subset_nbhd (Or.inl hxU))
      · exact hSᵦU hxS
    have hKV : K ⊆ V := fun x hx => c.supp_subset hx.1
    have hc : SupportedIn X.top c.obj K := by
      intro x hx r
      by_cases hxc : x ∈ c.supp
      · have hn : x ∈ c.nbhd := by
          by_contra hn
          exact hx ⟨hxc, Or.inl hn⟩
        have hs : x ∉ Sᵦ := fun hs => hx ⟨hxc, Or.inr hs⟩
        exact Cutoff.stalkZero_of_target c x hn r (hB' x hs r)
      · exact c.supportedIn x hxc r
    let Z : TestCategory X.top := ⟨c.obj, c.mem⟩
    have hZV : coreSupportIn X.top V Z :=
      (compactSupportIn_iff_cohomology X.top V c.obj).mpr ⟨K, hK, hKV, hc⟩
    have hZU : coreSupportIn X.top U Z :=
      (compactSupportIn_iff_cohomology X.top U c.obj).mpr ⟨K, hK, hKU, hc⟩
    obtain ⟨a, ha⟩ := factor_through_cutoff (openInclusion c.nbhd)
      (openInclusion_isOpenEmbedding c.nbhd) A.obj B' c.obj Sₐ
      (by intro x hx; exact ⟨⟨x, c.subset_nbhd (Or.inr hx)⟩, rfl⟩)
      hAsupp c.hom c.isIso_nbhd (f.hom ≫ biprod.inl)
    refine ⟨Z, ObjectProperty.homMk a,
      ObjectProperty.homMk (c.hom ≫ biprod.fst), hZV, hZU, ?_⟩
    apply ObjectProperty.hom_ext
    change a ≫ c.hom ≫ biprod.fst = f.hom
    rw [← Category.assoc, ha]
    simp

/-- The genuine continuous cover quotient functor is fully faithful and
retract-dense, for arbitrary models of both Verdier quotients. -/
theorem continuous_cover_cofinal
    (X : TestSpace) [CompactSpace X.top] (U V : Opens X.top) (hcover : U ⊔ V = ⊤)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (L₁ : (coreSupportIn X.top V).FullSubcategory ⥤ D₁)
    (L₂ : TestCategory X.top ⥤ D₂)
    [L₁.IsLocalization
      ((coreSupportIn X.top U).inverseImage (coreSupportIn X.top V).ι).trW]
    [L₂.IsLocalization (coreSupportIn X.top U).trW]
    (F : D₁ ⥤ D₂) (e : L₁ ⋙ F ≅ (coreSupportIn X.top V).ι ⋙ L₂) :
    F.Full ∧ F.Faithful ∧ ∀ Y : D₂, ∃ Z : D₁, Nonempty (Retract Y (F.obj Z)) := by
  let : (coreSupportIn X.top V).IsVerdierLeftLocalizing (coreSupportIn X.top U) :=
    continuous_support_leftLocalizing X U V hcover
  apply localization_cofinal_of_support_generation
    (coreSupportIn X.top V) (coreSupportIn X.top U) ?_ L₁ L₂ F e
  rw [sup_comm]
  exact compact_open_cover_generates X U V hcover

end
end Submission.Obl.hs304_native_cover_cofinality
