-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/NativeCutoffClosure.lean.
-- Earlier source attribution is preserved below.
import Submission.Obl.hs304_native_cover_cofinality.NativeCover

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped ZeroObject

noncomputable section

local instance nativeClosureDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeClosureTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance nativeClosureTestIso (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by dsimp [testObjects]; infer_instance

variable {X : TopCat.{0}}

/-- The accepted actual cutoff data, with the additional native membership
needed for semialgebraic quotient cofinality. -/
def HasNativeCutoffs (H : ObjectProperty (Ambient X)) (A : Ambient X) : Prop :=
  ∀ Z O : Set X, IsClosed Z → IsOpen O → Z ⊆ O →
    ∃ c : Cutoff A Z O, H c.obj

theorem HasNativeCutoffs.of_iso (H : ObjectProperty (Ambient X)) {A B : Ambient X}
    (h : HasNativeCutoffs H A) (e : A ≅ B) : HasNativeCutoffs H B := by
  intro Z O hZ hO hZO
  obtain ⟨c, hc⟩ := h Z O hZ hO hZO
  exact ⟨c.ofIso e, hc⟩

theorem HasNativeCutoffs.shift (H : ObjectProperty (Ambient X)) [H.IsTriangulated]
    {A : Ambient X} (h : HasNativeCutoffs H A) (n : ℤ) : HasNativeCutoffs H (A⟦n⟧) := by
  intro Z O hZ hO hZO
  obtain ⟨c, hc⟩ := h Z O hZ hO hZO
  exact ⟨c.shift n, H.le_shift n _ hc⟩

/-- Construct the cone cutoff in the native category. The accepted cutoff
closure theorem asserts only test membership, so the native membership is
retained explicitly through the actual distinguished cone here. -/
theorem HasNativeCutoffs.cone (H : ObjectProperty (Ambient X)) [H.IsTriangulated]
    [H.IsClosedUnderIsomorphisms] (T : Triangle (Ambient X)) (hT : T ∈ distTriang (Ambient X))
    (h₁ : HasNativeCutoffs H T.obj₁) (h₂ : HasNativeCutoffs H T.obj₂) :
    HasNativeCutoffs H T.obj₃ := by
  intro Z O hZ hO hZO
  obtain ⟨b, hb⟩ := h₂ Z O hZ hO hZO
  obtain ⟨a, ha⟩ := h₁ Z (O ∩ b.nbhd) hZ (hO.inter b.nbhd.isOpen)
    (Set.subset_inter hZO b.subset_nbhd)
  obtain ⟨u, hu⟩ := factor_through_cutoff (openInclusion b.nbhd)
    (openInclusion_isOpenEmbedding b.nbhd) a.obj T.obj₂ b.obj a.supp
    (by intro x hx; exact ⟨⟨x, (a.supp_subset hx).2⟩, rfl⟩)
    a.supportedIn b.hom b.isIso_nbhd (a.hom ≫ T.mor₁)
  obtain ⟨C, v, w, hS⟩ := distinguished_cocone_triangle u
  let S := Triangle.mk u v w
  obtain ⟨t, ht₂, ht₃⟩ := complete_distinguished_triangle_morphism S T hS hT a.hom b.hom hu
  let φ : S ⟶ T := Triangle.homMk _ _ a.hom b.hom t hu ht₂ ht₃
  let W := a.nbhd ⊓ b.nbhd
  have hW : IsIso ((restrictTo W).map t) := by
    have h₁ : IsIso ((restrictTo W).map a.hom) :=
      isIso_restrictTo_of_le a.hom inf_le_left a.isIso_nbhd
    have h₂ : IsIso ((restrictTo W).map b.hom) :=
      isIso_restrictTo_of_le b.hom inf_le_right b.isIso_nbhd
    exact isIso₃_of_isIso₁₂ ((restrictTo W).mapTriangle.map φ)
      ((restrictTo W).map_distinguished _ hS) ((restrictTo W).map_distinguished _ hT) h₁ h₂
  let c : Cutoff T.obj₃ Z O :=
    { obj := C
      mem := (testObjects X).ext_of_isTriangulatedClosed₃ S hS a.mem b.mem
      hom := t
      supp := a.supp ∪ b.supp
      isCompact_supp := a.isCompact_supp.union b.isCompact_supp
      supp_subset := Set.union_subset (fun x hx => (a.supp_subset hx).1) b.supp_subset
      supportedIn := SupportedIn.of_distinguished₃ S hS a.supportedIn b.supportedIn
      nbhd := W
      subset_nbhd := fun x hx => ⟨a.subset_nbhd hx, b.subset_nbhd hx⟩
      isIso_nbhd := hW }
  exact ⟨c, H.ext_of_isTriangulatedClosed₃ S hS ha hb⟩

/-- Objects admitting all cutoffs inside the native category. -/
def nativeCutoffObjects (H : ObjectProperty (Ambient X)) : ObjectProperty (Ambient X) :=
  fun A => H A ∧ HasNativeCutoffs H A

variable (H : ObjectProperty (Ambient X)) [H.IsTriangulated] [H.IsClosedUnderIsomorphisms]

local instance nativeCutoffIso : (nativeCutoffObjects H).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨H.prop_of_iso e h.1, HasNativeCutoffs.of_iso H h.2 e⟩

local instance nativeCutoffZero : (nativeCutoffObjects H).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, H.prop_zero, by
    intro Z O _ _ _
    exact ⟨{
      obj := 0
      mem := (testObjects X).prop_zero
      hom := 𝟙 _
      supp := ∅
      isCompact_supp := isCompact_empty
      supp_subset := Set.empty_subset _
      supportedIn := fun x _ r => stalkZero_of_isZero (isZero_zero _) x r
      nbhd := ⊤
      subset_nbhd := Set.subset_univ _
      isIso_nbhd := by rw [CategoryTheory.Functor.map_id]; infer_instance }, H.prop_zero⟩⟩

theorem zero_hasNativeCutoffs : HasNativeCutoffs H 0 :=
  (nativeCutoffObjects H).prop_zero.2

local instance nativeCutoffShift : (nativeCutoffObjects H).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun A h => ⟨H.le_shift n A h.1, HasNativeCutoffs.shift H h.2 n⟩⟩

local instance nativeCutoffTriangulated : (nativeCutoffObjects H).IsTriangulated where
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
    intro T hT h₁ h₃
    refine ⟨H.ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1, ?_⟩
    exact HasNativeCutoffs.cone H T.invRotate (inv_rot_of_distTriang T hT)
      (HasNativeCutoffs.shift H h₃.2 (-1)) h₁.2)

/-- The only native cutoff construction needed is the one on the actual
compact-source generators; triangles, retracts and stabilization are formal. -/
theorem stabilizedNativeCutoffs_of_generators
    (G : ObjectProperty (Ambient X)) (hHG : H = G.triangEnvelope)
    (hgen : ∀ A, G A → HasNativeCutoffs H A) : StabilizedNativeCutoffs H := by
  let P := nativeCutoffObjects H
  let : P.retractClosure.IsTriangulated := retractClosure_triangulated P
  have hle : H ≤ P.retractClosure := by
    rw [hHG]
    apply (ObjectProperty.triangEnvelope_le_iff G (Q := P.retractClosure)).mpr
    intro A hA
    apply P.le_retractClosure
    refine ⟨?_, hgen A hA⟩
    rw [hHG]
    exact G.le_triangEnvelope A hA
  intro A hA Z O hZ hO hZO
  obtain ⟨B, hB, ⟨r⟩⟩ := hle A hA
  exact (sum_shift_mem_of_retract P hB r).2 Z O hZ hO hZO

end
end Submission.Obl.hs304_native_cover_cofinality
