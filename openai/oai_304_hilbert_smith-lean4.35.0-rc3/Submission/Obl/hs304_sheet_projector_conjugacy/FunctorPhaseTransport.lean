import Mathlib.CategoryTheory.Whiskering

set_option autoImplicit false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor

section

variable {C₀ C₁ C₂ C₃ D₀ D₁ D₂ D₃ : Type*}
  [Category* C₀] [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* D₀] [Category* D₁] [Category* D₂] [Category* D₃]

/-- Two open squares factor a two-step coefficient comparison into the
individual restricted units. -/
theorem twoOpenUnits_factor
    (Fc : C₀ ⥤ C₁) (Fq : C₁ ⥤ C₂) (Ft : C₂ ⥤ C₃)
    (R₀ : C₀ ⥤ D₀) (R₁ : C₁ ⥤ D₁) (R₂ : C₂ ⥤ D₂) (R₃ : C₃ ⥤ D₃)
    (Fc' : D₀ ⥤ D₁) (Fq' : D₁ ⥤ D₂) (Ft' : D₂ ⥤ D₃)
    (θc : Fc ⋙ R₁ ≅ R₀ ⋙ Fc') (θq : Fq ⋙ R₂ ≅ R₁ ⋙ Fq')
    (θt : Ft ⋙ R₃ ≅ R₂ ⋙ Ft')
    {P : C₂} {A : C₁} {B : C₀} (u : P ⟶ Fq.obj A) (v : A ⟶ Fc.obj B) :
    R₃.map (Ft.map (u ≫ Fq.map v)) ≫
        θt.hom.app (Fq.obj (Fc.obj B)) ≫
        Ft'.map (θq.hom.app (Fc.obj B)) ≫
        Ft'.map (Fq'.map (θc.hom.app B)) =
      θt.hom.app P ≫ Ft'.map
        ((R₂.map u ≫ θq.hom.app A) ≫ Fq'.map (R₁.map v ≫ θc.hom.app B)) := by
  have hq := congrArg (fun a => R₂.map u ≫ a ≫ Fq'.map (θc.hom.app B))
    (θq.hom.naturality v)
  have hinside : R₂.map (u ≫ Fq.map v) ≫ θq.hom.app (Fc.obj B) ≫
      Fq'.map (θc.hom.app B) =
    (R₂.map u ≫ θq.hom.app A) ≫ Fq'.map (R₁.map v ≫ θc.hom.app B) := by
    simpa only [Functor.comp_map, Functor.map_comp, Category.assoc] using hq
  calc
    _ = θt.hom.app P ≫ Ft'.map
        (R₂.map (u ≫ Fq.map v) ≫ θq.hom.app (Fc.obj B) ≫
          Fq'.map (θc.hom.app B)) := by
      have ht := θt.hom.naturality (u ≫ Fq.map v)
      simp only [Functor.comp_map] at ht
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun a => a ≫ Ft'.map (θq.hom.app (Fc.obj B)) ≫
          Ft'.map (Fq'.map (θc.hom.app B))) ht
    _ = _ := congrArg (fun a => θt.hom.app P ≫ Ft'.map a) hinside

/-- Intertwining is preserved by a functor and by consecutive comparison maps. -/
theorem twoUnits_phase {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) {A : D} {B : C} {P : E}
    (q : P ⟶ G.obj A) (c : A ⟶ F.obj B)
    (p : P ⟶ P) (a : A ⟶ A) (b : B ⟶ B)
    (hq : p ≫ q = q ≫ G.map a) (hc : a ≫ c = c ≫ F.map b) :
    p ≫ (q ≫ G.map c) = (q ≫ G.map c) ≫ G.map (F.map b) := by
  rw [← Category.assoc, hq, Category.assoc, ← G.map_comp, hc, G.map_comp,
    Category.assoc]

/-- Remove an invertible normalization from an intertwining square. -/
theorem intertwines_of_postcompose_iso {C : Type*} [Category* C]
    {A B D : C} (k : A ⟶ B) (s : B ≅ D) (a : A ⟶ A) (d : D ⟶ D)
    (h : a ≫ (k ≫ s.hom) = (k ≫ s.hom) ≫ d) :
    a ≫ k = k ≫ (s.hom ≫ d ≫ s.inv) := by
  apply (cancel_mono s.hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- A pinned model intertwiner descends through the original native
comparison, retaining the same coefficient transport square. -/
theorem phase_through_model {C : Type*} [Category* C]
    {A O P B S : C} (e : O ≅ A) (d : A ⟶ B) (α : O ⟶ P)
    (m : P ⟶ B) (b : B ⟶ S) (n : A ⟶ A) (u : O ⟶ O)
    (v : P ⟶ P) (r : S ⟶ S)
    (hn : u ≫ e.hom = e.hom ≫ n) (hd : e.hom ≫ d = α ≫ m)
    (hu : u ≫ α = α ≫ v) (hv : v ≫ m ≫ b = m ≫ b ≫ r) :
    n ≫ d ≫ b = d ≫ b ≫ r := by
  apply (cancel_epi e.hom).mp
  calc
    _ = u ≫ (e.hom ≫ d) ≫ b := by
      rw [← Category.assoc, ← hn]
      simp only [Category.assoc]
    _ = (u ≫ α) ≫ m ≫ b := by rw [hd]; simp only [Category.assoc]
    _ = α ≫ (v ≫ m ≫ b) := by rw [hu]; simp only [Category.assoc]
    _ = (α ≫ m) ≫ b ≫ r := by rw [hv]; simp only [Category.assoc]
    _ = _ := by rw [← hd]; simp only [Category.assoc]

end
end Submission.Obl.hs304_sheet_projector_conjugacy
