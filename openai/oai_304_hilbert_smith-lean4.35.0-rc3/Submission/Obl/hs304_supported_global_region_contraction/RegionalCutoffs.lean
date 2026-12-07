-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/RegionalCutoffs.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1074, Submission/Obl/hs304_translated_pole_localization_data/RegionalCutoffs.lean.
-- Existing attribution follows; accepted cutoff factorization is imported.
-- Adapted from this LOT tree, o194 session x0978, commit 337be569.
-- Source: Submission/Obl/hs304_geometric_pole_rows/RegionalCutoffs.lean.
import Submission.Obl.hs304_native_cover_cofinality.CutoffFactorization
import Submission.Obl.hs304_compact_source_germ_calculus.CutoffClosure
import Submission.Obl.hs304_open_support_witt_image.Retracts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_supported_global_region_contraction.Regional

open Submission.Obl.hs304_native_cover_cofinality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped ZeroObject

noncomputable section

local instance regionalDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance regionalTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance regionalTestIso (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by dsimp [testObjects]; infer_instance

variable {X : TopCat.{0}}

/-- Only cutoffs inside the specified open region are required, and the
cutoff object must satisfy the chosen thick property. -/
def HasCutoffs (P : ObjectProperty (Ambient X)) (U : Set X) (A : Ambient X) : Prop :=
  ∀ Z O : Set X, IsClosed Z → IsOpen O → Z ⊆ O → O ⊆ U →
    ∃ c : Cutoff A Z O, P c.obj

theorem HasCutoffs.of_iso (P : ObjectProperty (Ambient X)) (U : Set X)
    {A B : Ambient X} (h : HasCutoffs P U A) (e : A ≅ B) : HasCutoffs P U B := by
  intro Z O hZ hO hZO hOU
  obtain ⟨c, hc⟩ := h Z O hZ hO hZO hOU
  exact ⟨c.ofIso e, hc⟩

theorem HasCutoffs.shift (P : ObjectProperty (Ambient X)) [P.IsTriangulated]
    (U : Set X) {A : Ambient X} (h : HasCutoffs P U A) (n : ℤ) :
    HasCutoffs P U (A⟦n⟧) := by
  intro Z O hZ hO hZO hOU
  obtain ⟨c, hc⟩ := h Z O hZ hO hZO hOU
  exact ⟨c.shift n, P.le_shift n _ hc⟩

-- The cone construction is adapted from same-tree o194/x0692/6673ca8,
-- NativeCutoffClosure.lean; here every open set is additionally contained in U.
theorem HasCutoffs.cone (P : ObjectProperty (Ambient X)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (U : Set X)
    (T : Triangle (Ambient X)) (hT : T ∈ distTriang (Ambient X))
    (h₁ : HasCutoffs P U T.obj₁) (h₂ : HasCutoffs P U T.obj₂) :
    HasCutoffs P U T.obj₃ := by
  intro Z O hZ hO hZO hOU
  obtain ⟨b, hb⟩ := h₂ Z O hZ hO hZO hOU
  obtain ⟨a, ha⟩ := h₁ Z (O ∩ b.nbhd) hZ (hO.inter b.nbhd.isOpen)
    (Set.subset_inter hZO b.subset_nbhd) (Set.inter_subset_left.trans hOU)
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
  exact ⟨c, P.ext_of_isTriangulatedClosed₃ S hS ha hb⟩

def objects (P : ObjectProperty (Ambient X)) (U : Set X) : ObjectProperty (Ambient X) :=
  fun A => HasCutoffs P U A

variable (P : ObjectProperty (Ambient X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
  (U : Set X)

local instance regionalObjectsIso : (objects P U).IsClosedUnderIsomorphisms where
  of_iso e h := HasCutoffs.of_iso P U h e

local instance regionalObjectsZero : (objects P U).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, by
    intro Z O _ _ _ _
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
      isIso_nbhd := by rw [CategoryTheory.Functor.map_id]; infer_instance }, P.prop_zero⟩⟩

local instance regionalObjectsShift : (objects P U).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun A h => HasCutoffs.shift P U h n⟩

local instance regionalObjectsTriangulated : (objects P U).IsTriangulated where
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
    intro T hT h₁ h₃
    exact HasCutoffs.cone P U T.invRotate (inv_rot_of_distTriang T hT)
      (HasCutoffs.shift P U h₃ (-1)) h₁)

theorem HasCutoffs.zero : HasCutoffs P U 0 := (objects P U).prop_zero

/-- A compactly supported object of the original thick envelope is a
retract of one regional cutoff. This extends the cutoff's thick property
to the supported object itself, even though the other generators need
not have compact support in this region. -/
theorem property_of_compact_support [T2Space X] [P.IsStableUnderRetracts]
    (G : ObjectProperty (Ambient X))
    (hgen : ∀ A, G A → HasCutoffs P U A)
    (A : Ambient X) (hA : G.triangEnvelope A)
    (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hAs : SupportedIn X A K) : P A := by
  let Q := objects P U
  letI : Q.retractClosure.IsTriangulated :=
    Submission.Obl.hs304_open_support_witt_image.retractClosure_triangulated Q
  have hle : G.triangEnvelope ≤ Q.retractClosure := by
    apply (ObjectProperty.triangEnvelope_le_iff G (Q := Q.retractClosure)).mpr
    intro B hB
    exact Q.le_retractClosure B (hgen B hB)
  obtain ⟨B, hB, ⟨r⟩⟩ := hle A hA
  obtain ⟨c, hc⟩ := hB K U hK.isClosed hU hKU (Set.Subset.refl U)
  obtain ⟨a, ha⟩ := Submission.Obl.hs304_native_cover_cofinality.Cutoff.factor c A hAs r.i
  let r' : Retract A c.obj :=
    { i := a
      r := c.hom ≫ r.r
      retract := by rw [← Category.assoc, ha, r.retract] }
  exact P.prop_of_retract r' hc

end

end Submission.Obl.hs304_supported_global_region_contraction.Regional
