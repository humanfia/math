-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/NativeCover.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_native_cover_cofinality.ContinuousSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_core_image_duality
open scoped Submission.Obl.hs304_open_core_image_duality
open scoped ZeroObject

noncomputable section

local instance nativeCoverDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Compact support within an open set in any fixed native full subcategory. -/
def nativeSupport {X : TopCat.{0}} (H : ObjectProperty (Ambient X)) (U : Set X) :
    ObjectProperty H.FullSubcategory := (compactSupportIn X U).inverseImage H.ι

local instance nativeSupportTriangulated {X : TopCat.{0}}
    (H : ObjectProperty (Ambient X)) [H.IsTriangulated] (U : Set X) :
    (nativeSupport H U).IsTriangulated := by dsimp [nativeSupport]; infer_instance

local instance nativeSupportRetracts {X : TopCat.{0}}
    (H : ObjectProperty (Ambient X)) (U : Set X) :
    (nativeSupport H U).IsStableUnderRetracts :=
  ⟨fun r h => (compactSupportIn X U).prop_of_retract (r.map H.ι) h⟩

/-- The geometric cutoff input, including membership in the native category.
Only the stabilized object needs actual cutoffs. -/
def StabilizedNativeCutoffs {X : TopCat.{0}} (H : ObjectProperty (Ambient X)) : Prop :=
  ∀ A : Ambient X, H A → ∀ Z O : Set X,
    IsClosed Z → IsOpen O → Z ⊆ O →
      ∃ c : Cutoff (A ⊞ A⟦(1 : ℤ)⟧) Z O, H c.obj

/-- A compact support bound for a cutoff can be shrunk into both open sets,
using local vanishing of its target near the complement of the first. -/
theorem Cutoff.compactSupport_inter {X : TopCat.{0}} [T2Space X]
    {B : Ambient X} {Z : Set X} {U V : Opens X} (c : Cutoff B Z V)
    (hUN : (U : Set X)ᶜ ⊆ c.nbhd) (S : Set X) (hS : IsCompact S)
    (hSU : S ⊆ U) (hB : SupportedIn X B S) :
    compactSupportIn X ((U : Set X) ∩ V) c.obj := by
  let K := c.supp ∩ ((c.nbhd : Set X)ᶜ ∪ S)
  apply (compactSupportIn_iff_cohomology X ((U : Set X) ∩ V) c.obj).mpr
  refine ⟨K, c.isCompact_supp.inter_right
    (c.nbhd.isOpen.isClosed_compl.union hS.isClosed), ?_, ?_⟩
  · rintro x ⟨hxc, hxN | hxS⟩
    · refine ⟨?_, c.supp_subset hxc⟩
      by_contra hxU
      exact hxN (hUN hxU)
    · exact ⟨hSU hxS, c.supp_subset hxc⟩
  · intro x hx r
    by_cases hxc : x ∈ c.supp
    · have hn : x ∈ c.nbhd := by
        by_contra hn
        exact hx ⟨hxc, Or.inl hn⟩
      have hs : x ∉ S := fun hs => hx ⟨hxc, Or.inr hs⟩
      exact Cutoff.stalkZero_of_target c x hn r (hB x hs r)
    · exact c.supportedIn x hxc r

/-- The factorization part of native cover cofinality follows from cutoffs
that preserve the native category. -/
theorem native_support_leftLocalizing (X : TestSpace)
    (H : ObjectProperty (Ambient X.top)) [H.IsTriangulated]
    (hcut : StabilizedNativeCutoffs H)
    (U V : Opens X.top) (hcover : U ⊔ V = ⊤) :
    (nativeSupport H V).IsVerdierLeftLocalizing (nativeSupport H U) where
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
    obtain ⟨c, hc⟩ := hcut B.obj B.property ((U : Set X.top)ᶜ ∪ Sₐ) V
      (U.isOpen.isClosed_compl.union hSₐ.isClosed) V.isOpen hZU
    have hsupp := Cutoff.compactSupport_inter c
      (fun x hx => c.subset_nbhd (Or.inl hx)) Sᵦ hSᵦ hSᵦU hB'
    obtain ⟨K, hK, hKUV, hKsupp⟩ :=
      (compactSupportIn_iff_cohomology X.top ((U : Set X.top) ∩ V) c.obj).mp hsupp
    let C₀ : H.FullSubcategory := ⟨c.obj, hc⟩
    have hCU : nativeSupport H U C₀ :=
      (compactSupportIn_iff_cohomology X.top U c.obj).mpr
        ⟨K, hK, fun x hx => (hKUV hx).1, hKsupp⟩
    have hCV : nativeSupport H V C₀ :=
      (compactSupportIn_iff_cohomology X.top V c.obj).mpr
        ⟨K, hK, fun x hx => (hKUV hx).2, hKsupp⟩
    obtain ⟨a, ha⟩ := factor_through_cutoff (openInclusion c.nbhd)
      (openInclusion_isOpenEmbedding c.nbhd) A.obj B' c.obj Sₐ
      (by intro x hx; exact ⟨⟨x, c.subset_nbhd (Or.inr hx)⟩, rfl⟩)
      hAsupp c.hom c.isIso_nbhd (f.hom ≫ biprod.inl)
    refine ⟨C₀, ObjectProperty.homMk a,
      ObjectProperty.homMk (c.hom ≫ biprod.fst), hCV, hCU, ?_⟩
    apply ObjectProperty.hom_ext
    change a ≫ c.hom ≫ biprod.fst = f.hom
    rw [← Category.assoc, ha]
    simp

/-- Native cutoffs on stabilized objects also imply thick generation by
the two supported categories of a compact open cover. -/
theorem native_open_cover_generates (X : TestSpace) [CompactSpace X.top]
    (H : ObjectProperty (Ambient X.top)) [H.IsTriangulated] [H.IsClosedUnderIsomorphisms]
    (hcut : StabilizedNativeCutoffs H)
    (U V : Opens X.top) (hcover : U ⊔ V = ⊤) :
    (nativeSupport H U ⊔ nativeSupport H V).triangEnvelope = ⊤ := by
  let P := nativeSupport H (U : Set X.top)
  let Q := nativeSupport H (V : Set X.top)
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
  let B : Ambient X.top := A.obj ⊞ A.obj⟦(1 : ℤ)⟧
  have hB : H B := by
    exact H.ext_of_isTriangulatedClosed₂
      (binaryBiproductTriangle A.obj (A.obj⟦(1 : ℤ)⟧))
      (binaryBiproductTriangle_distinguished _ _) A.property (H.le_shift 1 _ A.property)
  let B₀ : H.FullSubcategory := ⟨B, hB⟩
  obtain ⟨c, hc⟩ := hcut A.obj A.property (U : Set X.top)ᶜ V
    U.isOpen.isClosed_compl V.isOpen hUV
  let C₀ : H.FullSubcategory := ⟨c.obj, hc⟩
  let s : C₀ ⟶ B₀ := ObjectProperty.homMk c.hom
  obtain ⟨E, g, h, hT⟩ := distinguished_cocone_triangle s
  have hC : Q C₀ :=
    (compactSupportIn_iff_cohomology X.top V c.obj).mpr
      ⟨c.supp, c.isCompact_supp, c.supp_subset, c.supportedIn⟩
  have hE : P E := by
    apply (compactSupportIn_iff_cohomology X.top U E.obj).mpr
    refine ⟨(c.nbhd : Set X.top)ᶜ, c.nbhd.isOpen.isClosed_compl.isCompact, ?_, ?_⟩
    · intro x hx
      by_contra hxU
      exact hx (c.subset_nbhd hxU)
    · intro x hx r
      exact c.stalkZero_cone _ _ (H.ι.map_distinguished _ hT)
        x (by simpa using hx) r
  have hCR : R C₀ := (P ⊔ Q).le_triangEnvelope C₀ (Or.inr hC)
  have hER : R E := (P ⊔ Q).le_triangEnvelope E (Or.inl hE)
  have hBR : R B₀ := R.ext_of_isTriangulatedClosed₂ _ hT hCR hER
  let r : Retract A B₀ :=
    { i := ObjectProperty.homMk biprod.inl
      r := ObjectProperty.homMk biprod.fst
      retract := by apply ObjectProperty.hom_ext; simp }
  exact R.prop_of_retract r hBR

/-- All native quotient cofinality is reduced to the explicit geometric
statement that stabilized objects admit cutoffs within the native category. -/
theorem native_cover_cofinal (X : TestSpace) [CompactSpace X.top]
    (H : ObjectProperty (Ambient X.top)) [H.IsTriangulated] [H.IsClosedUnderIsomorphisms]
    (hcut : StabilizedNativeCutoffs H)
    (U V : Opens X.top) (hcover : U ⊔ V = ⊤)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (L₁ : (nativeSupport H V).FullSubcategory ⥤ D₁)
    (L₂ : H.FullSubcategory ⥤ D₂)
    [L₁.IsLocalization ((nativeSupport H U).inverseImage (nativeSupport H V).ι).trW]
    [L₂.IsLocalization (nativeSupport H U).trW]
    (F : D₁ ⥤ D₂) (e : L₁ ⋙ F ≅ (nativeSupport H V).ι ⋙ L₂) :
    F.Full ∧ F.Faithful ∧ ∀ Y : D₂, ∃ A : D₁, Nonempty (Retract Y (F.obj A)) := by
  let : (nativeSupport H V).IsVerdierLeftLocalizing (nativeSupport H U) :=
    native_support_leftLocalizing X H hcut U V hcover
  apply localization_cofinal_of_support_generation
    (nativeSupport H V) (nativeSupport H U) ?_ L₁ L₂ F e
  rw [sup_comm]
  exact native_open_cover_generates X H hcut U V hcover

end
end Submission.Obl.hs304_native_cover_cofinality
