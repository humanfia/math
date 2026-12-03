import Submission.Obl.hs304_native_cover_cofinality.NativeCutoffClosure

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_open_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_native_cover_cofinality
open scoped ZeroObject

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

/-- Conditions on the closed locus and the open support, stable under shrinking
the open support into a neighborhood of the closed locus. -/
structure CutoffCondition (X : TopCat.{0}) where
  allows : Set X → Set X → Prop
  inter : ∀ {Z O : Set X}, allows Z O → ∀ N : Opens X,
    Z ⊆ N → allows Z (O ∩ N)

def regionalCondition {X : TopCat.{0}} (W : Set X) : CutoffCondition X where
  allows Z O := Z ⊆ O ∧ O ⊆ W
  inter h N hN := ⟨Set.subset_inter h.1 hN, Set.inter_subset_left.trans h.2⟩

def relativeCondition {X : TopCat.{0}} (W : Set X) : CutoffCondition X where
  allows Z O := Z ∩ W ⊆ O
  inter h N hN := fun x hx => ⟨h hx, hN hx.1⟩

def cutoffSystem {X : TopCat.{0}} (P : ObjectProperty (Ambient X))
    (R : CutoffCondition X) : ObjectProperty (Ambient X) := fun A =>
  ∀ Z O : Set X, IsClosed Z → IsOpen O → R.allows Z O →
    ∃ c : Cutoff A Z O, P c.obj

variable {X : TopCat.{0}} (P : ObjectProperty (Ambient X)) (R : CutoffCondition X)

theorem cutoffSystem_iso {A B : Ambient X} (h : cutoffSystem P R A) (e : A ≅ B) :
    cutoffSystem P R B := by
  intro Z O hZ hO hZO
  obtain ⟨c, hc⟩ := h Z O hZ hO hZO
  exact ⟨c.ofIso e, hc⟩

theorem cutoffSystem_shift [P.IsTriangulated] {A : Ambient X}
    (h : cutoffSystem P R A) (n : ℤ) : cutoffSystem P R (A⟦n⟧) := by
  intro Z O hZ hO hZO
  obtain ⟨c, hc⟩ := h Z O hZ hO hZO
  exact ⟨c.shift n, P.le_shift n _ hc⟩

-- The cone construction generalizes accepted o241 NativeCutoffClosure.cone:
-- the additional condition on support opens is retained at every shrinking.
theorem cutoffSystem_cone [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (T : Triangle (Ambient X)) (hT : T ∈ distTriang (Ambient X))
    (h₁ : cutoffSystem P R T.obj₁) (h₂ : cutoffSystem P R T.obj₂) :
    cutoffSystem P R T.obj₃ := by
  intro Z O hZ hO hZO
  obtain ⟨b, hb⟩ := h₂ Z O hZ hO hZO
  obtain ⟨a, ha⟩ := h₁ Z (O ∩ b.nbhd) hZ (hO.inter b.nbhd.isOpen)
    (R.inter hZO b.nbhd b.subset_nbhd)
  obtain ⟨u, hu⟩ := factor_through_cutoff (openInclusion b.nbhd)
    (openInclusion_isOpenEmbedding b.nbhd) a.obj T.obj₂ b.obj a.supp
    (fun x hx => ⟨⟨x, (a.supp_subset hx).2⟩, rfl⟩)
    a.supportedIn b.hom b.isIso_nbhd (a.hom ≫ T.mor₁)
  obtain ⟨C, v, w, hS⟩ := distinguished_cocone_triangle u
  let S := Triangle.mk u v w
  obtain ⟨t, ht₂, ht₃⟩ := complete_distinguished_triangle_morphism S T hS hT a.hom b.hom hu
  let φ : S ⟶ T := Triangle.homMk _ _ a.hom b.hom t hu ht₂ ht₃
  let N := a.nbhd ⊓ b.nbhd
  have hN : IsIso ((restrictTo N).map t) := by
    have h₁ : IsIso ((restrictTo N).map a.hom) :=
      isIso_restrictTo_of_le a.hom inf_le_left a.isIso_nbhd
    have h₂ : IsIso ((restrictTo N).map b.hom) :=
      isIso_restrictTo_of_le b.hom inf_le_right b.isIso_nbhd
    exact isIso₃_of_isIso₁₂ ((restrictTo N).mapTriangle.map φ)
      ((restrictTo N).map_distinguished _ hS) ((restrictTo N).map_distinguished _ hT) h₁ h₂
  refine ⟨{
    obj := C
    mem := (testObjects X).ext_of_isTriangulatedClosed₃ S hS a.mem b.mem
    hom := t
    supp := a.supp ∪ b.supp
    isCompact_supp := a.isCompact_supp.union b.isCompact_supp
    supp_subset := Set.union_subset (fun x hx => (a.supp_subset hx).1) b.supp_subset
    supportedIn := SupportedIn.of_distinguished₃ S hS a.supportedIn b.supportedIn
    nbhd := N
    subset_nbhd := fun x hx => ⟨a.subset_nbhd hx, b.subset_nbhd hx⟩
    isIso_nbhd := hN }, P.ext_of_isTriangulatedClosed₃ S hS ha hb⟩

local instance cutoffSystemIso : (cutoffSystem P R).IsClosedUnderIsomorphisms where
  of_iso e h := cutoffSystem_iso P R h e

local instance cutoffSystemZero [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    (cutoffSystem P R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, by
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
      isIso_nbhd := by rw [CategoryTheory.Functor.map_id]; infer_instance }, P.prop_zero⟩⟩

local instance cutoffSystemShift [P.IsTriangulated] :
    (cutoffSystem P R).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ h => cutoffSystem_shift P R h n⟩

local instance cutoffSystemTriangulated [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    (cutoffSystem P R).IsTriangulated where
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' (by
    intro T hT h₁ h₃
    exact cutoffSystem_cone P R T.invRotate (inv_rot_of_distTriang T hT)
      (cutoffSystem_shift P R h₃ (-1)) h₁)

theorem cutoffSystem_triangulated [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    (cutoffSystem P R).IsTriangulated := inferInstance

theorem cutoffSystem_closedUnderIsomorphisms :
    (cutoffSystem P R).IsClosedUnderIsomorphisms := inferInstance

theorem cutoffSystem_retractClosure_triangulated [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] : (cutoffSystem P R).retractClosure.IsTriangulated :=
  retractClosure_triangulated _

/-- Regional cutoffs propagate an arbitrary thick property to all compactly
supported objects of the original envelope. -/
theorem property_of_regional_cutoffs [T2Space X] [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    (W : Set X) (hW : IsOpen W) (G : ObjectProperty (Ambient X))
    (hgen : G ≤ cutoffSystem P (regionalCondition W))
    (A : Ambient X) (hA : G.triangEnvelope A)
    (K : Set X) (hK : IsCompact K) (hKW : K ⊆ W) (hAs : SupportedIn X A K) : P A := by
  let Q := cutoffSystem P (regionalCondition W)
  letI : Q.retractClosure.IsTriangulated := retractClosure_triangulated Q
  have hle : G.triangEnvelope ≤ Q.retractClosure :=
    (ObjectProperty.triangEnvelope_le_iff G (Q := Q.retractClosure)).mpr
      (hgen.trans Q.le_retractClosure)
  obtain ⟨B, hB, ⟨r⟩⟩ := hle A hA
  obtain ⟨c, hc⟩ := hB K W hK.isClosed hW ⟨hKW, Set.Subset.rfl⟩
  obtain ⟨a, ha⟩ := Cutoff.factor c A hAs r.i
  exact P.prop_of_retract
    { i := a
      r := c.hom ≫ r.r
      retract := by rw [← Category.assoc, ha, r.retract] } hc

end
end Submission.Obl.hs304_native_open_cover_cofinality
