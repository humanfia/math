import Submission.Obl.hs304_compact_source_germ_calculus.Germ

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Closure properties of cutoffs (paper, Lemma 3.1, the triangle step)

Test objects having all cutoffs form a triangulated subcategory: the property is
stable under isomorphisms, contains zero, shifts, and cones. For a cone, a cutoff of
the target is chosen first, the source is cut off inside the open set where that
cutoff is invertible, and the extension lemma lifts the morphism between the two
cutoffs. The retract closure of this subcategory is again triangulated (Mathlib's
`extensionProduct_retractClosure_retractClosure_le`), so it contains all test objects
once it contains the generators. This gives `CutoffEnvelope`.
-/

namespace Submission.Obl.hs304_compact_source_germ_calculus

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cutoffClosureDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance cutoffClosureTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance cutoffClosureTestIsoClosed (X : TopCat.{0}) :
    (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance

variable {X : TopCat.{0}}

/-- Invertibility of a restriction passes to smaller open sets. -/
theorem isIso_restrictTo_of_le {A B : Ambient X} (f : A ⟶ B) {U V : Opens X} (hVU : V ≤ U)
    (hf : IsIso ((restrictTo U).map f)) : IsIso ((restrictTo V).map f) := by
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle f
  have hU := (isIso_derivedRestriction_map_iff _ _ _ hT).1 hf
  exact (isIso_derivedRestriction_map_iff _ _ _ hT).2 (fun y r => hU ⟨y.1, hVU y.2⟩ r)

/-- Cutoffs transport along isomorphisms. -/
def Cutoff.ofIso {A B : Ambient X} {Z O : Set X} (c : Cutoff A Z O) (e : A ≅ B) :
    Cutoff B Z O where
  obj := c.obj
  mem := c.mem
  hom := c.hom ≫ e.hom
  supp := c.supp
  isCompact_supp := c.isCompact_supp
  supp_subset := c.supp_subset
  supportedIn := c.supportedIn
  nbhd := c.nbhd
  subset_nbhd := c.subset_nbhd
  isIso_nbhd := by
    have := c.isIso_nbhd
    rw [Functor.map_comp]
    infer_instance

theorem HasCutoffs.of_iso {A B : Ambient X} (h : HasCutoffs A) (e : A ≅ B) : HasCutoffs B :=
  fun Z O hZ hO hZO => (h Z O hZ hO hZO).map fun c => c.ofIso e

theorem hasCutoffs_of_isZero {A : Ambient X} (hA : IsZero A) (hmem : testObjects X A) :
    HasCutoffs A := by
  intro Z O _ _ _
  exact ⟨{
    obj := A
    mem := hmem
    hom := 𝟙 A
    supp := ∅
    isCompact_supp := isCompact_empty
    supp_subset := Set.empty_subset _
    supportedIn := fun x _ r => stalkZero_of_isZero hA x r
    nbhd := ⊤
    subset_nbhd := fun x _ => trivial
    isIso_nbhd := by rw [CategoryTheory.Functor.map_id]; exact IsIso.id _ }⟩

/-- Cutoffs of a shift. -/
def Cutoff.shift {A : Ambient X} {Z O : Set X} (c : Cutoff A Z O) (n : ℤ) :
    Cutoff (A⟦n⟧) Z O where
  obj := c.obj⟦n⟧
  mem := (testObjects X).le_shift n _ c.mem
  hom := c.hom⟦n⟧'
  supp := c.supp
  isCompact_supp := c.isCompact_supp
  supp_subset := c.supp_subset
  supportedIn := c.supportedIn.shift n
  nbhd := c.nbhd
  subset_nbhd := c.subset_nbhd
  isIso_nbhd := by
    have := c.isIso_nbhd
    have e := ((restrictTo c.nbhd).commShiftIso n).hom.naturality c.hom
    rw [← isIso_comp_right_iff _ (((restrictTo c.nbhd).commShiftIso n).hom.app A)]
    erw [e]
    exact IsIso.comp_isIso' inferInstance
      (show IsIso ((shiftFunctor _ n).map ((restrictTo c.nbhd).map c.hom)) from inferInstance)

theorem HasCutoffs.shift {A : Ambient X} (h : HasCutoffs A) (n : ℤ) : HasCutoffs (A⟦n⟧) :=
  fun Z O hZ hO hZO => (h Z O hZ hO hZO).map fun c => c.shift n

/-- **Cutoffs of a cone.** -/
theorem HasCutoffs.of_distinguished₃ (T : Triangle (Ambient X)) (hT : T ∈ distTriang (Ambient X))
    (h₁ : HasCutoffs T.obj₁) (h₂ : HasCutoffs T.obj₂) : HasCutoffs T.obj₃ := by
  intro Z O hZ hO hZO
  obtain ⟨cB⟩ := h₂ Z O hZ hO hZO
  obtain ⟨cA⟩ := h₁ Z (O ∩ cB.nbhd) hZ (hO.inter cB.nbhd.isOpen)
    (Set.subset_inter hZO cB.subset_nbhd)
  let j := Submission.Lib.HS304TestTopology.openInclusion cB.nbhd
  let hj := Submission.Lib.HS304TestTopology.openInclusion_isOpenEmbedding cB.nbhd
  have hsupp : cA.supp ⊆ Set.range j := by
    intro x hx
    exact ⟨⟨x, (cA.supp_subset hx).2⟩, rfl⟩
  have hb := cB.isIso_nbhd
  obtain ⟨a', ha'⟩ := (derivedRestriction_map_bijective j hj cA.obj cB.obj cA.supp hsupp
    cA.supportedIn).2 ((restrictTo cB.nbhd).map cA.hom ≫ (restrictTo cB.nbhd).map T.mor₁ ≫
      inv ((restrictTo cB.nbhd).map cB.hom))
  have hcomm : a' ≫ cB.hom = cA.hom ≫ T.mor₁ := by
    apply (derivedRestriction_map_bijective j hj cA.obj T.obj₂ cA.supp hsupp cA.supportedIn).1
    change (restrictTo cB.nbhd).map (a' ≫ cB.hom) = (restrictTo cB.nbhd).map (cA.hom ≫ T.mor₁)
    rw [Functor.map_comp, Functor.map_comp]
    have ha'' : (restrictTo cB.nbhd).map a' = (restrictTo cB.nbhd).map cA.hom ≫
        (restrictTo cB.nbhd).map T.mor₁ ≫ inv ((restrictTo cB.nbhd).map cB.hom) := ha'
    rw [ha'']
    simp
  obtain ⟨C', g', h', hT'⟩ := distinguished_cocone_triangle a'
  obtain ⟨γ, hγ₁, hγ₂⟩ := complete_distinguished_triangle_morphism (Triangle.mk a' g' h') T hT' hT
    cA.hom cB.hom hcomm
  let φ : Triangle.mk a' g' h' ⟶ T := Triangle.homMk _ _ cA.hom cB.hom γ hcomm hγ₁ hγ₂
  have hCsupp : SupportedIn X C' (cA.supp ∪ cB.supp) :=
    SupportedIn.of_distinguished₃ _ hT' cA.supportedIn cB.supportedIn
  let W : Opens X := cA.nbhd ⊓ cB.nbhd
  have hiso : IsIso ((restrictTo W).map γ) := by
    have h1 : IsIso ((restrictTo W).map cA.hom) :=
      isIso_restrictTo_of_le cA.hom inf_le_left cA.isIso_nbhd
    have h2 : IsIso ((restrictTo W).map cB.hom) :=
      isIso_restrictTo_of_le cB.hom inf_le_right cB.isIso_nbhd
    exact isIso₃_of_isIso₁₂ ((restrictTo W).mapTriangle.map φ)
      ((restrictTo W).map_distinguished _ hT') ((restrictTo W).map_distinguished _ hT) h1 h2
  exact ⟨{
    obj := C'
    mem := (testObjects X).ext_of_isTriangulatedClosed₃ _ hT' cA.mem cB.mem
    hom := γ
    supp := cA.supp ∪ cB.supp
    isCompact_supp := cA.isCompact_supp.union cB.isCompact_supp
    supp_subset := Set.union_subset (fun x hx => (cA.supp_subset hx).1) cB.supp_subset
    supportedIn := hCsupp
    nbhd := W
    subset_nbhd := fun x hx => ⟨cA.subset_nbhd hx, cB.subset_nbhd hx⟩
    isIso_nbhd := hiso }⟩

/-- Test objects having all cutoffs. -/
def cutoffObjects (X : TopCat.{0}) : ObjectProperty (Ambient X) :=
  fun A => testObjects X A ∧ HasCutoffs A

scoped instance cutoffObjects_isoClosed : (cutoffObjects X).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨(testObjects X).prop_of_iso e h.1, h.2.of_iso e⟩


scoped instance cutoffObjects_containsZero : (cutoffObjects X).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (testObjects X).prop_of_isZero (isZero_zero _),
    hasCutoffs_of_isZero (isZero_zero _) ((testObjects X).prop_of_isZero (isZero_zero _))⟩

scoped instance cutoffObjects_shift : (cutoffObjects X).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ h => ⟨(testObjects X).le_shift n _ h.1, h.2.shift n⟩⟩

scoped instance cutoffObjects_ext : (cutoffObjects X).IsTriangulatedClosed₂ := by
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT h₁ h₃
  refine ⟨(testObjects X).ext_of_isTriangulatedClosed₂ _ hT h₁.1 h₃.1, ?_⟩
  have hT' := inv_rot_of_distTriang _ hT
  exact HasCutoffs.of_distinguished₃ _ hT' (h₃.2.shift (-1)) h₁.2

scoped instance cutoffObjects_triangulated : (cutoffObjects X).IsTriangulated where

scoped instance cutoffObjects_retractClosure_containsZero :
    (cutoffObjects X).retractClosure.ContainsZero where
  exists_zero := ⟨0, isZero_zero _, ObjectProperty.le_retractClosure _ _
    (cutoffObjects X).prop_zero⟩

scoped instance cutoffObjects_retractClosure_shift :
    (cutoffObjects X).retractClosure.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ ⟨B, hB, ⟨r⟩⟩ =>
    ⟨B⟦n⟧, (cutoffObjects X).le_shift n _ hB, ⟨r.map (shiftFunctor _ n)⟩⟩⟩

scoped instance cutoffObjects_retractClosure_ext :
    (cutoffObjects X).retractClosure.IsTriangulatedClosed₂ where
  ext₂' T hT h₁ h₃ := by
    have h := ObjectProperty.extensionProduct_retractClosure_retractClosure_le
      (cutoffObjects X) (cutoffObjects X) T.obj₂ ⟨_, _, _, _, _, hT, h₁, h₃⟩
    obtain ⟨Y, hY, ⟨r⟩⟩ := h
    have hY' : cutoffObjects X Y :=
      ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ (le_refl _) (le_refl _) Y hY
    exact ⟨T.obj₂, ⟨Y, hY', ⟨r⟩⟩, ⟨Iso.refl _⟩⟩

scoped instance cutoffObjects_retractClosure_triangulated :
    (cutoffObjects X).retractClosure.IsTriangulated where

/-- If the generators have all cutoffs, every test object is a retract of a test
object having all cutoffs. -/
theorem testObjects_le_retractClosure (hgen : generators X ≤ cutoffObjects X) :
    testObjects X ≤ (cutoffObjects X).retractClosure := by
  have : (generators X).Nonempty := generators_nonempty X
  dsimp only [testObjects]
  rw [ObjectProperty.triangEnvelope_le_iff]
  exact hgen.trans (ObjectProperty.le_retractClosure _)

theorem cutoffEnvelope_of_generators (X : TestSpace)
    (hgen : generators X.top ≤ cutoffObjects X.top) : CutoffEnvelope X := by
  intro A
  obtain ⟨B, ⟨hBtest, hBcut⟩, ⟨r⟩⟩ := testObjects_le_retractClosure hgen A.obj A.property
  exact ⟨⟨B, hBtest⟩, ObjectProperty.homMk r.i, ObjectProperty.homMk r.r,
    ObjectProperty.hom_ext _ r.retract, hBcut⟩

end

end Submission.Obl.hs304_compact_source_germ_calculus
