import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping
import Submission.Lib.HS304TestTopology.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Germ roofs and zero germs from cutoffs

A `Cutoff A Z O` of an actual derived sheaf `A` is a morphism `A' ⟶ A` from a test
object supported in a compact subset of `O`, invertible on an open neighbourhood of
`Z` (paper, Lemma 3.1). If every test object is a retract of a test object having
all cutoffs, both clauses of `GermLocalization` follow (paper, Theorem 3.3): a
cutoff along the complement of the open set supplies the denominator, the extension
lemma supplies the numerator and the zero-germ annihilation, and a retract is handled
by pulling the cutoff back along the split inclusion.
-/

namespace Submission.Obl.hs304_compact_source_germ_calculus

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance germDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance germTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance germLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Derived restriction to an open subset. -/
abbrev restrictTo {X : TopCat.{0}} (O : Opens X) : Ambient X ⥤ Ambient (TopCat.of O) :=
  derivedRestriction (Submission.Lib.HS304TestTopology.openInclusion O)
    (Submission.Lib.HS304TestTopology.openInclusion_isOpenEmbedding O)

/-- A cutoff of `A` near the closed set `Z`, supported in a compact subset of `O`. -/
structure Cutoff {X : TopCat.{0}} (A : Ambient X) (Z O : Set X) where
  obj : Ambient X
  mem : testObjects X obj
  hom : obj ⟶ A
  supp : Set X
  isCompact_supp : IsCompact supp
  supp_subset : supp ⊆ O
  supportedIn : SupportedIn X obj supp
  nbhd : Opens X
  subset_nbhd : Z ⊆ nbhd
  isIso_nbhd : IsIso ((restrictTo nbhd).map hom)

/-- All cutoffs exist for `A`. -/
def HasCutoffs {X : TopCat.{0}} (A : Ambient X) : Prop :=
  ∀ Z O : Set X, IsClosed Z → IsOpen O → Z ⊆ O → Nonempty (Cutoff A Z O)

theorem Cutoff.stalkZero_cone {X : TopCat.{0}} {A : Ambient X} {Z O : Set X} (c : Cutoff A Z O)
    {C : Ambient X} (g : A ⟶ C) (h : C ⟶ c.obj⟦(1 : ℤ)⟧)
    (hT : Triangle.mk c.hom g h ∈ distTriang (Ambient X)) (x : X) (hx : x ∈ c.nbhd) (r : ℤ) :
    StalkZero X C x r :=
  (isIso_derivedRestriction_map_iff _ _ _ hT).1 c.isIso_nbhd ⟨x, hx⟩ r

variable {jj : ℕ}

/-- Pulling a cutoff of `A₀` back along a split inclusion `A ⟶ A₀`. -/
theorem exists_pulled_cutoff (T : Geometry jj) (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    {O : Set X.top} {A A₀ : TestCategory X.top} (i₀ : A ⟶ A₀)
    (c : Cutoff A₀.obj (Set.range i)ᶜ O) :
    ∃ (C : TestCategory X.top) (s : C ⟶ A) (u : C ⟶ (⟨c.obj, c.mem⟩ : TestCategory X.top))
      (E : TestCategory X.top) (φ : A ⟶ E) (h : E ⟶ C⟦(1 : ℤ)⟧),
      Triangle.mk s φ h ∈ distTriang (TestCategory X.top) ∧
      s ≫ i₀ = u ≫ ObjectProperty.homMk c.hom ∧
      openSupport X U i E ∧ (∀ x ∈ c.nbhd, ∀ r : ℤ, StalkZero X.top E.obj x r) := by
  let s₀ : (⟨c.obj, c.mem⟩ : TestCategory X.top) ⟶ A₀ := ObjectProperty.homMk c.hom
  obtain ⟨E, g₀, h₀, hT₀⟩ := distinguished_cocone_triangle s₀
  have hT₀' := (testObjects X.top).ι.map_distinguished _ hT₀
  have hEn : ∀ x ∈ c.nbhd, ∀ r : ℤ, StalkZero X.top E.obj x r :=
    fun x hx r => c.stalkZero_cone _ _ hT₀' x hx r
  obtain ⟨K₀, hK₀, hA₀⟩ := (T.localData X).testCompactSupport A₀
  have hEsupp : SupportedIn X.top E.obj (c.supp ∪ K₀) :=
    SupportedIn.of_distinguished₃ _ hT₀' c.supportedIn (fun x hx r => hA₀ x hx r)
  have hE : openSupport X U i E := by
    let K'' : Set X.top := (c.supp ∪ K₀) ∩ (c.nbhd : Set X.top)ᶜ
    have hK''c : IsCompact K'' := (c.isCompact_supp.union hK₀).inter_right c.nbhd.isOpen.isClosed_compl
    have hK''r : K'' ⊆ Set.range i := by
      intro x hx
      by_contra hxi
      exact hx.2 (c.subset_nbhd hxi)
    refine ⟨i ⁻¹' K'', hi.isInducing.isCompact_preimage' hK''c hK''r, ?_⟩
    intro x hx r
    rw [Set.image_preimage_eq_of_subset hK''r] at hx
    by_cases hxn : x ∈ c.nbhd
    · exact hEn x hxn r
    · have : x ∉ c.supp ∪ K₀ := fun h => hx ⟨h, hxn⟩
      exact hEsupp x this r
  let φ : A ⟶ E := i₀ ≫ g₀
  obtain ⟨C, s, h, hT⟩ := distinguished_cocone_triangle₁ φ
  obtain ⟨u, hu, -⟩ := complete_distinguished_triangle_morphism₁ (Triangle.mk s φ h)
    (Triangle.mk s₀ g₀ h₀) hT hT₀ i₀ (𝟙 E) (by simp [φ])
  exact ⟨C, s, u, E, φ, h, hT, hu, hE, hEn⟩

/-- Zero germs are killed by an open-support denominator (retract of a cutoff source). -/
theorem germ_zero_of_cutoff (T : Geometry jj) (X U : TestSpace) (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) (N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    {A A₀ B : TestCategory X.top} (i₀ : A ⟶ A₀) (p₀ : A₀ ⟶ A) (hip : i₀ ≫ p₀ = 𝟙 A)
    (c : Cutoff A₀.obj (Set.range i)ᶜ (Set.range k))
    (f : A ⟶ B) (hf : (germFunctor T X N k hk).map f = 0) :
    ∃ (C₀ : TestCategory X.top) (s : C₀ ⟶ A), (openSupport X U i).trW s ∧ s ≫ f = 0 := by
  obtain ⟨C, s, u, E, φ, h, hT, hu, hE, -⟩ := exists_pulled_cutoff T X U i hi i₀ c
  refine ⟨C, s, ⟨E, φ, h, hT, hE⟩, ?_⟩
  have h0 : (ObjectProperty.homMk c.hom : (⟨c.obj, c.mem⟩ : TestCategory X.top) ⟶ A₀) ≫ p₀ ≫ f =
      0 := by
    have hres : (derivedRestriction (TopCat.ofHom k) hk).map (p₀ ≫ f).hom = 0 := by
      rw [← germFunctor_map_eq_zero_iff T X N k hk, Functor.map_comp, hf, Limits.comp_zero]
    apply ObjectProperty.hom_ext
    apply (derivedRestriction_map_bijective (TopCat.ofHom k) hk c.obj B.obj c.supp
      c.supp_subset c.supportedIn).1
    change (derivedRestriction (TopCat.ofHom k) hk).map (c.hom ≫ (p₀ ≫ f).hom) =
      (derivedRestriction (TopCat.ofHom k) hk).map 0
    rw [Functor.map_comp, hres, Limits.comp_zero, Functor.map_zero]
  calc s ≫ f = (s ≫ i₀) ≫ p₀ ≫ f := by rw [Category.assoc, reassoc_of% hip]
    _ = u ≫ (ObjectProperty.homMk c.hom ≫ p₀ ≫ f) := by rw [hu, Category.assoc]
    _ = 0 := by rw [h0, Limits.comp_zero]

/-- Germ morphisms have actual roofs after shrinking (retract of a cutoff source). -/
theorem germ_roof_of_cutoff (T : Geometry jj) (X U : TestSpace) (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) (N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (hZ : (Set.range i)ᶜ ⊆ Set.range k)
    {A A₀ B : TestCategory X.top} (i₀ : A ⟶ A₀) (p₀ : A₀ ⟶ A) (hip : i₀ ≫ p₀ = 𝟙 A)
    (c : Cutoff A₀.obj (Set.range i)ᶜ (Set.range k))
    (a : (germFunctor T X N k hk).obj A ⟶ (germFunctor T X N k hk).obj B) :
    ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : IsOpenEmbedding l),
      (Set.range i)ᶜ ⊆ Set.range (k.comp l) ∧
      ∃ (C₀ : TestCategory X.top) (s : C₀ ⟶ A) (t : C₀ ⟶ B),
        (openSupport X U i).trW s ∧
        IsIso ((T.localTheory.restrict N V l hl).functor.map ((germFunctor T X N k hk).map s)) ∧
        (T.localTheory.restrict N V l hl).functor.map ((germFunctor T X N k hk).map t) =
          (T.localTheory.restrict N V l hl).functor.map ((germFunctor T X N k hk).map s) ≫
            (T.localTheory.restrict N V l hl).functor.map a := by
  obtain ⟨C, s, u, E, φ, h, hT, hu, hE, hEn⟩ := exists_pulled_cutoff T X U i hi i₀ c
  obtain ⟨t₀, ht₀⟩ := (derivedRestriction_map_bijective (TopCat.ofHom k) hk c.obj B.obj c.supp
    c.supp_subset c.supportedIn).2
    ((derivedRestriction (TopCat.ofHom k) hk).map c.hom ≫
      germAmbient T X N k hk ((germFunctor T X N k hk).map p₀ ≫ a))
  let s₀ : (⟨c.obj, c.mem⟩ : TestCategory X.top) ⟶ A₀ := ObjectProperty.homMk c.hom
  let t₀' : (⟨c.obj, c.mem⟩ : TestCategory X.top) ⟶ B := ObjectProperty.homMk t₀
  have hgerm₀ : (germFunctor T X N k hk).map t₀' =
      (germFunctor T X N k hk).map s₀ ≫ ((germFunctor T X N k hk).map p₀ ≫ a) :=
    germFunctor_map_eq_comp T X N k hk s₀ t₀' _ ht₀
  have hgerm : (germFunctor T X N k hk).map (u ≫ t₀') = (germFunctor T X N k hk).map s ≫ a := by
    rw [Functor.map_comp, hgerm₀, ← Category.assoc, ← Functor.map_comp, ← hu, ← Category.assoc,
      ← Functor.map_comp, Category.assoc s, hip, Category.comp_id]
  let W : Opens N.top := ⟨k ⁻¹' c.nbhd, c.nbhd.isOpen.preimage k.continuous⟩
  refine ⟨openTestSpace N W, openTestInclusion N W, openTestInclusion_isOpenEmbedding N W, ?_,
    C, s, u ≫ t₀', ⟨E, φ, h, hT, hE⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := hZ hx
    exact ⟨⟨n, c.subset_nbhd hx⟩, rfl⟩
  · have hT' := (testObjects X.top).ι.map_distinguished _ hT
    exact isIso_restrict_germ_map T X N k hk _ _ _ s E.obj _ _ hT' (fun v r => hEn _ v.2 r)
  · rw [hgerm, Functor.map_comp]

/-- Every test object is a retract of a test object having all cutoffs. -/
def CutoffEnvelope (X : TestSpace) : Prop :=
  ∀ A : TestCategory X.top, ∃ (A₀ : TestCategory X.top) (i₀ : A ⟶ A₀) (p₀ : A₀ ⟶ A),
    i₀ ≫ p₀ = 𝟙 A ∧ HasCutoffs A₀.obj

/-- **Germ description from cutoffs** (paper, Theorem 3.3). -/
theorem germLocalization_of_cutoffEnvelope (T : Geometry jj)
    (h : ∀ X : TestSpace, CutoffEnvelope X) : GermLocalization T := by
  intro X U i hi N k hk hZ
  have hZc : IsClosed (Set.range i)ᶜ := hi.isOpen_range.isClosed_compl
  refine ⟨fun A B a => ?_, fun A B f hf => ?_⟩
  · obtain ⟨A₀, i₀, p₀, hip, hcut⟩ := h X A
    obtain ⟨c⟩ := hcut _ _ hZc hk.isOpen_range hZ
    exact germ_roof_of_cutoff T X U i hi N k hk hZ i₀ p₀ hip c a
  · obtain ⟨A₀, i₀, p₀, hip, hcut⟩ := h X A
    obtain ⟨c⟩ := hcut _ _ hZc hk.isOpen_range hZ
    exact germ_zero_of_cutoff T X U i hi N k hk i₀ p₀ hip c f hf

end

end Submission.Obl.hs304_compact_source_germ_calculus
