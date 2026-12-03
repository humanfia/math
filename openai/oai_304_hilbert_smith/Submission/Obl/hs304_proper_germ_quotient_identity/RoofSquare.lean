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

/-- A square between quotient roofs commutes if its local square admits a
common refinement. The germ hypothesis supplies the actual refinement. -/
theorem roof_square {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW)
    (R : TestCategory X.top ⥤ LocalCategory (T.localData N))
    (c : R ≅ (T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor)
    {A₀ A₁ B₀ B₁ C₀ C₁ : TestCategory X.top}
    (s₀ : C₀ ⟶ A₀) (t₀ : C₀ ⟶ B₀) (s₁ : C₁ ⟶ A₁) (t₁ : C₁ ⟶ B₁)
    (u : A₀ ⟶ A₁) (v : B₀ ⟶ B₁)
    (q₀ : F.obj A₀ ⟶ F.obj B₀) (q₁ : F.obj A₁ ⟶ F.obj B₁)
    [IsIso (F.map s₀)]
    (hq₀ : F.map s₀ ≫ q₀ = F.map t₀) (hq₁ : F.map s₁ ≫ q₁ = F.map t₁)
    (d : R.obj C₀ ⟶ R.obj C₁)
    (hds : d ≫ R.map s₁ = R.map (s₀ ≫ u))
    (hdt : d ≫ R.map t₁ = R.map (t₀ ≫ v)) :
    q₀ ≫ F.map v = F.map u ≫ q₁ := by
  let R₀ := (T.inclusionDuality X).functor ⋙
    (T.localTheory.restrict X N k hk).functor
  let d₀ := c.inv.app C₀ ≫ d ≫ c.hom.app C₁
  have hd₀s : d₀ ≫ R₀.map s₁ = R₀.map (s₀ ≫ u) := by
    calc
      _ = c.inv.app C₀ ≫ (d ≫ R.map s₁) ≫ c.hom.app A₁ := by
        simp only [d₀, Category.assoc]
        rw [← c.hom.naturality s₁]
      _ = c.inv.app C₀ ≫ R.map (s₀ ≫ u) ≫ c.hom.app A₁ := by rw [hds]
      _ = _ := NatIso.naturality_1 c (s₀ ≫ u)
  have hd₀t : d₀ ≫ R₀.map t₁ = R₀.map (t₀ ≫ v) := by
    calc
      _ = c.inv.app C₀ ≫ (d ≫ R.map t₁) ≫ c.hom.app B₁ := by
        simp only [d₀, Category.assoc]
        rw [← c.hom.naturality t₁]
      _ = c.inv.app C₀ ≫ R.map (t₀ ≫ v) ≫ c.hom.app B₁ := by rw [hdt]
      _ = _ := NatIso.naturality_1 c (t₀ ≫ v)
  obtain ⟨V, l, hl, hV, C₂, s₂, t₂, hs₂, hsloc, ht₂⟩ :=
    (hT X U i hi N k hk hN).1 C₀ C₁ d₀
  let L := (T.localTheory.restrict N V l hl).functor
  change L.map (R₀.map t₂) = L.map (R₀.map s₂) ≫ L.map d₀ at ht₂
  have hden : L.map (R₀.map (t₂ ≫ s₁)) = L.map (R₀.map (s₂ ≫ s₀ ≫ u)) := by
    simp only [Functor.map_comp, ht₂, Category.assoc]
    rw [← L.map_comp d₀ (R₀.map s₁), hd₀s, R₀.map_comp, L.map_comp]
  have hnum : L.map (R₀.map (t₂ ≫ t₁)) = L.map (R₀.map (s₂ ≫ t₀ ≫ v)) := by
    simp only [Functor.map_comp, ht₂, Category.assoc]
    rw [← L.map_comp d₀ (R₀.map t₁), hd₀t, R₀.map_comp, L.map_comp]
  have hdenF := GermMaps.map_eq_of_iterated_germ_eq T hT X U i hi N k hk
    V l hl hV F hF (t₂ ≫ s₁) (s₂ ≫ s₀ ≫ u) hden
  have hnumF := GermMaps.map_eq_of_iterated_germ_eq T hT X U i hi N k hk
    V l hl hV F hF (t₂ ≫ t₁) (s₂ ≫ t₀ ≫ v) hnum
  letI := hF
  haveI : IsIso (F.map s₂) := Localization.inverts F (openSupport X U i).trW s₂ hs₂
  apply (cancel_epi (F.map s₂ ≫ F.map s₀)).mp
  calc
    (F.map s₂ ≫ F.map s₀) ≫ (q₀ ≫ F.map v) = F.map (s₂ ≫ t₀ ≫ v) := by
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% hq₀]
    _ = F.map (t₂ ≫ t₁) := hnumF.symm
    _ = F.map (t₂ ≫ s₁) ≫ q₁ := by
      simp only [Functor.map_comp, Category.assoc, hq₁]
    _ = F.map (s₂ ≫ s₀ ≫ u) ≫ q₁ := by rw [hdenF]
    _ = (F.map s₂ ≫ F.map s₀) ≫ (F.map u ≫ q₁) := by
      simp only [Functor.map_comp, Category.assoc]

end
end Submission.Obl.hs304_proper_germ_quotient_identity
