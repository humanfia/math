import Submission.Lib.HS304SheafCharacters.SheafCharacterProjectors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
  {X : TopCat.{0}} (F : X.Sheaf (ModuleCat.{0} K)) (T : F ⟶ F)
  (p : ℕ) (hp : 0 < p)
  (hT : ∀ (x : X) (v : (sheafStalk x).obj F),
    ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v)

/-- A map that carries each eigensheaf to its reindexed eigensheaf
intertwines the projectors for all character subsets, including infinite ones. -/
theorem sheafProjector_reindex
    (e : PowerRoot K p ≃ PowerRoot K p) (f : F ⟶ F)
    (u : ∀ a : PowerRoot K p, eigenSheaf F T a.1 ⟶ eigenSheaf F T (e a).1)
    (hu : ∀ a : PowerRoot K p,
      u a ≫ eigenSheafι F T (e a).1 = eigenSheafι F T a.1 ≫ f)
    (E : Set (PowerRoot K p)) :
    sheafCharacterProjector F T p hp hT E ≫ f =
      f ≫ sheafCharacterProjector F T p hp hT (e '' E) := by
  classical
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro a
  have hm : e a ∈ e '' E ↔ a ∈ E := e.injective.mem_set_image
  rw [← Category.assoc, eigenSheafι_sheafCharacterProjector]
  rw [← Category.assoc (eigenSheafι F T a.1) f, ← hu a,
    Category.assoc, eigenSheafι_sheafCharacterProjector]
  by_cases ha : a ∈ E <;> simp [ha, hu]

include hp hT in
/-- The character summands still detect maps after a functor preserving
this particular coproduct. No global preservation hypothesis is required. -/
theorem functorSheaf_hom_ext_on_characters {D : Type*} [Category* D]
    (H : X.Sheaf (ModuleCat.{0} K) ⥤ D)
    [PreservesColimit (Discrete.functor
      (fun a : PowerRoot K p => eigenSheaf F T a.1)) H]
    {B : D} {f g : H.obj F ⟶ B}
    (h : ∀ a : PowerRoot K p,
      H.map (eigenSheafι F T a.1) ≫ f = H.map (eigenSheafι F T a.1) ≫ g) :
    f = g := by
  apply (cancel_epi (H.map (characterCoproductIso F T p hp hT).hom)).mp
  apply (isColimitOfPreserves H
    (coproductIsCoproduct (fun a : PowerRoot K p => eigenSheaf F T a.1))).hom_ext
  intro a
  simpa only [Functor.mapCocone_ι_app, Cofan.mk_ι_app, Discrete.functor_obj,
    ← H.map_comp_assoc, ι_characterCoproductIso_hom] using h a.as

/-- Projector reindexing survives any additive transport preserving the
actual character coproduct, including restriction and proper derived image. -/
theorem functorSheafProjector_reindex {D : Type*} [Category* D] [HasZeroMorphisms D]
    (H : X.Sheaf (ModuleCat.{0} K) ⥤ D) [H.PreservesZeroMorphisms]
    [PreservesColimit (Discrete.functor
      (fun a : PowerRoot K p => eigenSheaf F T a.1)) H]
    (e : PowerRoot K p ≃ PowerRoot K p) (f : H.obj F ⟶ H.obj F)
    (u : ∀ a : PowerRoot K p,
      H.obj (eigenSheaf F T a.1) ⟶ H.obj (eigenSheaf F T (e a).1))
    (hu : ∀ a : PowerRoot K p,
      u a ≫ H.map (eigenSheafι F T (e a).1) = H.map (eigenSheafι F T a.1) ≫ f)
    (E : Set (PowerRoot K p)) :
    H.map (sheafCharacterProjector F T p hp hT E) ≫ f =
      f ≫ H.map (sheafCharacterProjector F T p hp hT (e '' E)) := by
  classical
  have hι (A : Set (PowerRoot K p)) (a : PowerRoot K p) :
      H.map (eigenSheafι F T a.1) ≫ H.map (sheafCharacterProjector F T p hp hT A) =
        if a ∈ A then H.map (eigenSheafι F T a.1) else 0 := by
    rw [← H.map_comp, eigenSheafι_sheafCharacterProjector]
    split_ifs <;> simp
  apply functorSheaf_hom_ext_on_characters F T p hp hT H
  intro a
  rw [← Category.assoc, hι,
    ← Category.assoc (H.map (eigenSheafι F T a.1)) f, ← hu a, Category.assoc, hι]
  by_cases ha : a ∈ E <;> simp [ha, hu]

/-- The equation on the generator supplies the required kernel map for a
multiplicative change of eigenvalue. -/
def shiftedEigenSheafMap (δ : K) (f : F ⟶ F)
    (hf : f ≫ T = δ • (T ≫ f)) (a : K) :
    eigenSheaf F T a ⟶ eigenSheaf F T (δ * a) :=
  kernel.lift (T - (δ * a) • 𝟙 F) (eigenSheafι F T a ≫ f) (by
    have hι : eigenSheafι F T a ≫ T = a • eigenSheafι F T a := by
      have hk := kernel.condition (T - a • 𝟙 F)
      simpa only [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id,
        sub_eq_zero, eigenSheafι] using hk
    rw [Preadditive.comp_sub, Category.assoc, hf,
      Linear.comp_smul, ← Category.assoc, hι, Linear.smul_comp,
      smul_smul, Linear.comp_smul, Category.comp_id, sub_self])

/-- The shifted kernel map is pinned by the original coefficient map. -/
theorem shiftedEigenSheafMap_ι (δ : K) (f : F ⟶ F)
    (hf : f ≫ T = δ • (T ≫ f)) (a : K) :
    shiftedEigenSheafMap F T δ f hf a ≫ eigenSheafι F T (δ * a) =
      eigenSheafι F T a ≫ f := by
  exact kernel.lift_ι _ _ _

end
end Submission.Obl.hs304_sheet_projector_conjugacy
