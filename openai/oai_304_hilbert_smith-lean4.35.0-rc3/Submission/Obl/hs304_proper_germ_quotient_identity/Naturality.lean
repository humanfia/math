import Submission.Obl.hs304_proper_germ_quotient_identity.Representations
import Submission.Obl.hs304_proper_germ_quotient_identity.RoofSquare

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

/-- A commuting square of germs induces a commuting square between any
quotient arrows represented by those germs. -/
theorem germRep_square {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW) :
    let R := (T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor
    ∀ {A₀ B₀ A₁ B₁ : TestCategory X.top}
      {q₀ : F.obj A₀ ⟶ F.obj B₀} {q₁ : F.obj A₁ ⟶ F.obj B₁}
      {a₀ : R.obj A₀ ⟶ R.obj B₀} {a₁ : R.obj A₁ ⟶ R.obj B₁}
      (u : A₀ ⟶ A₁) (v : B₀ ⟶ B₁)
      (_h₀ : GermRep T X U i N k hk F q₀ a₀)
      (_h₁ : GermRep T X U i N k hk F q₁ a₁)
      (_h : R.map u ≫ a₁ = a₀ ≫ R.map v),
      q₀ ≫ F.map v = F.map u ≫ q₁ := by
  intro R A₀ B₀ A₁ B₁ q₀ q₁ a₀ a₁ u v h₀ h₁ h
  obtain ⟨V, l, hl, hV, hr₀, hr₁⟩ := common_reps T X U i N k hk hN F h₀ h₁
  obtain ⟨C₀, s₀, t₀, hs₀F, hs₀R, ht₀, hq₀⟩ := hr₀
  obtain ⟨C₁, s₁, t₁, hs₁F, hs₁R, ht₁, hq₁⟩ := hr₁
  let L := (T.localTheory.restrict N V l hl).functor
  let R' := R ⋙ L
  change R'.map t₀ = R'.map s₀ ≫ L.map a₀ at ht₀
  change R'.map t₁ = R'.map s₁ ≫ L.map a₁ at ht₁
  haveI := hs₀F
  haveI : IsIso (R'.map s₁) := hs₁R
  have hh : R'.map u ≫ L.map a₁ = L.map a₀ ≫ R'.map v := by
    simpa only [R', Functor.comp_map, Functor.map_comp] using congrArg L.map h
  let d := R'.map (s₀ ≫ u) ≫ inv (R'.map s₁)
  have hds : d ≫ R'.map s₁ = R'.map (s₀ ≫ u) := by
    simp only [d, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hdt : d ≫ R'.map t₁ = R'.map (t₀ ≫ v) := by
    calc
      _ = R'.map s₀ ≫ (R'.map u ≫ L.map a₁) := by
        simp only [d, Functor.map_comp, ht₁, Category.assoc, IsIso.inv_hom_id_assoc]
      _ = R'.map s₀ ≫ (L.map a₀ ≫ R'.map v) := by rw [hh]
      _ = _ := by
        rw [R'.map_comp, ht₀]
        simp only [Category.assoc]
  let e := (Classical.choice (T.localTheory.restrictionComposition X N V
    k l hk hl (hk.comp hl))).iso
  let c : R' ≅ (T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X V (k.comp l) (hk.comp hl)).functor :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e
  exact roof_square T hT X U i hi V (k.comp l) (hk.comp hl) hV F hF
    R' c s₀ t₀ s₁ t₁ u v q₀ q₁ hq₀ hq₁ d hds hdt

end
end Submission.Obl.hs304_proper_germ_quotient_identity
