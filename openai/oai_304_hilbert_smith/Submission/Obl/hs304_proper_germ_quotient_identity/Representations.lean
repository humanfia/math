import Submission.Obl.hs304_proper_germ_quotient_identity.Common
import Submission.Obl.hs304_proper_germ_quotient_identity.GermMaps

set_option autoImplicit false

namespace Submission.Obl.hs304_proper_germ_quotient_identity

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

universe u v

/-- An actual roof simultaneously represents a quotient morphism and a
morphism after restriction. -/
def RepAt {X : TestSpace} {B : Type u} [Category.{v} B]
    (F : TestCategory X.top ⥤ B)
    {E E' : Type*} [Category* E] [Category* E']
    (R : TestCategory X.top ⥤ E) (L : E ⥤ E')
    {A A' : TestCategory X.top} (q : F.obj A ⟶ F.obj A')
    (a : R.obj A ⟶ R.obj A') : Prop :=
  ∃ (C₀ : TestCategory X.top) (s : C₀ ⟶ A) (t : C₀ ⟶ A'),
    IsIso (F.map s) ∧ IsIso (L.map (R.map s)) ∧
    L.map (R.map t) = L.map (R.map s) ≫ L.map a ∧ F.map s ≫ q = F.map t

/-- Roof representations survive further restriction and transport through
a natural comparison of restriction functors. -/
theorem RepAt.restrict {X : TestSpace} {B : Type u} [Category.{v} B]
    {F : TestCategory X.top ⥤ B}
    {E E' E'' : Type*} [Category* E] [Category* E'] [Category* E'']
    {R : TestCategory X.top ⥤ E} {L : E ⥤ E'}
    {A A' : TestCategory X.top} {q : F.obj A ⟶ F.obj A'}
    {a : R.obj A ⟶ R.obj A'} (h : RepAt F R L q a)
    (M : E' ⥤ E'') (S : E ⥤ E'') (e : L ⋙ M ≅ S) : RepAt F R S q a := by
  obtain ⟨C₀, s, t, hsF, hsR, ht, hq⟩ := h
  haveI := hsR
  have hs : IsIso (S.map (R.map s)) :=
    (NatIso.isIso_map_iff e (R.map s)).mp (by
      change IsIso (M.map (L.map (R.map s)))
      infer_instance)
  refine ⟨C₀, s, t, hsF, hs, ?_, hq⟩
  have hh : (L ⋙ M).map (R.map t) = (L ⋙ M).map (R.map s ≫ a) := by
    simpa only [Functor.comp_map, Functor.map_comp] using congrArg M.map ht
  calc
    S.map (R.map t) = e.inv.app (R.obj C₀) ≫
        (L ⋙ M).map (R.map t) ≫ e.hom.app (R.obj A') :=
      (NatIso.naturality_1 e (R.map t)).symm
    _ = e.inv.app (R.obj C₀) ≫ (L ⋙ M).map (R.map s ≫ a) ≫
        e.hom.app (R.obj A') := by rw [hh]
    _ = S.map (R.map s ≫ a) := NatIso.naturality_1 e (R.map s ≫ a)
    _ = _ := S.map_comp _ _

/-- A quotient arrow has a specified germ if an actual roof represents it
after some shrinking of the original neighborhood. -/
def GermRep {j : ℕ} (T : Geometry j) (X U : TestSpace) (i : C(U.top, X.top))
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    {B : Type u} [Category.{v} B] (F : TestCategory X.top ⥤ B)
    {A A' : TestCategory X.top} (q : F.obj A ⟶ F.obj A')
    (a : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A ⟶
      ((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).obj A') : Prop :=
  ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l),
    (Set.range i)ᶜ ⊆ Set.range (k.comp l) ∧
    RepAt F ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor)
      (T.localTheory.restrict N V l hl).functor q a

/-- Every isomorphism of germs has an isomorphism lift with an actual roof. -/
theorem exists_iso_rep {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW)
    {A A' : TestCategory X.top}
    (a : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A ≅
      ((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).obj A') :
    ∃ q : F.obj A ≅ F.obj A', GermRep T X U i N k hk F q.hom a.hom := by
  obtain ⟨V, l, hl, hV, C₀, s, t, hs, htF, hsR, ht⟩ :=
    GermMaps.exists_iso_germ_roof T hT X U i hi N k hk hN F hF A A' a
  letI := hF
  haveI : IsIso (F.map s) := Localization.inverts F (openSupport X U i).trW s hs
  haveI := htF
  let q := (asIso (F.map s)).symm ≪≫ asIso (F.map t)
  refine ⟨q, V, l, hl, hV, C₀, s, t, inferInstance, hsR, ht, ?_⟩
  simp only [q, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    IsIso.hom_inv_id_assoc]

/-- Two representations can be checked after one common shrinking. -/
theorem common_reps {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top))
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] (F : TestCategory X.top ⥤ B)
    {A₀ B₀ A₁ B₁ : TestCategory X.top}
    {q₀ : F.obj A₀ ⟶ F.obj B₀} {q₁ : F.obj A₁ ⟶ F.obj B₁}
    {a₀ : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A₀ ⟶
      ((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).obj B₀}
    {a₁ : ((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A₁ ⟶
      ((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor).obj B₁}
    (h₀ : GermRep T X U i N k hk F q₀ a₀)
    (h₁ : GermRep T X U i N k hk F q₁ a₁) :
    ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l),
      (Set.range i)ᶜ ⊆ Set.range (k.comp l) ∧
      RepAt F ((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor)
        (T.localTheory.restrict N V l hl).functor q₀ a₀ ∧
      RepAt F ((T.inclusionDuality X).functor ⋙
        (T.localTheory.restrict X N k hk).functor)
        (T.localTheory.restrict N V l hl).functor q₁ a₁ := by
  obtain ⟨V₀, l₀, hl₀, hV₀, hr₀⟩ := h₀
  obtain ⟨V₁, l₁, hl₁, hV₁, hr₁⟩ := h₁
  let S : Set N.top := k ⁻¹' (Set.range i)ᶜ
  have hs₀ : S ⊆ Set.range l₀ := by
    intro y hy
    obtain ⟨z, hz⟩ := hV₀ hy
    exact ⟨z, hk.injective hz⟩
  have hs₁ : S ⊆ Set.range l₁ := by
    intro y hy
    obtain ⟨z, hz⟩ := hV₁ hy
    exact ⟨z, hk.injective hz⟩
  obtain ⟨V, m₀, m₁, hm₀, hm₁, heq, hS⟩ :=
    common_open_neighborhood N V₀ V₁ l₀ l₁ hl₀ hl₁ S hs₀ hs₁
  let l := l₀.comp m₀
  have hl : Topology.IsOpenEmbedding l := hl₀.comp hm₀
  have hV : (Set.range i)ᶜ ⊆ Set.range (k.comp l) := by
    intro x hx
    obtain ⟨y, hy⟩ := hN hx
    have hyS : y ∈ S := by change k y ∈ (Set.range i)ᶜ; rw [hy]; exact hx
    obtain ⟨z, hz⟩ := hS hyS
    exact ⟨z, (congrArg k hz).trans hy⟩
  refine ⟨V, l, hl, hV, ?_, ?_⟩
  · exact hr₀.restrict (T.localTheory.restrict V₀ V m₀ hm₀).functor
      (T.localTheory.restrict N V l hl).functor
      (Classical.choice (T.localTheory.restrictionComposition N V₀ V
        l₀ m₀ hl₀ hm₀ hl)).iso
  · have hl' : Topology.IsOpenEmbedding (l₁.comp m₁) := hl₁.comp hm₁
    have h := hr₁.restrict (T.localTheory.restrict V₁ V m₁ hm₁).functor
      (T.localTheory.restrict N V (l₁.comp m₁) hl').functor
      (Classical.choice (T.localTheory.restrictionComposition N V₁ V
        l₁ m₁ hl₁ hm₁ hl')).iso
    simpa only [← heq] using h

end
end Submission.Obl.hs304_proper_germ_quotient_identity
