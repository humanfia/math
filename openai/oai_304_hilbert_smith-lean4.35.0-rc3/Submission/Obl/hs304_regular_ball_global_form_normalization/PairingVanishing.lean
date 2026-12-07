import Submission.Obl.hs304_regular_ball_global_form_normalization.LocalHom

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [HasShift E ℤ]
  {D : Duality C} {D' : Duality E}

/-- Restriction transports an actual pairing block through its duality comparison. -/
theorem map_pairing_block (F : DualityFunctor D D') (A : D.Form)
    {X Y : C} (i : X ⟶ A.obj) (k : Y ⟶ A.obj) :
    F.functor.map i ≫ (F.mapForm A).pairing.hom ≫ D'.map (F.functor.map k) =
      F.functor.map (i ≫ A.pairing.hom ≫ D.map k) ≫ (F.compare Y).hom := by
  change F.functor.map i ≫
    (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
      D'.map (F.functor.map k) = _
  simp only [F.functor.map_comp, Category.assoc]
  rw [← F.naturality k]

/-- A zero mapped pairing block is a zero block of the actual mapped form. -/
theorem map_pairing_block_eq_zero (F : DualityFunctor D D') (A : D.Form)
    {X Y : C} (i : X ⟶ A.obj) (k : Y ⟶ A.obj)
    (h : F.functor.map (i ≫ A.pairing.hom ≫ D.map k) = 0) :
    F.functor.map i ≫ (F.mapForm A).pairing.hom ≫ D'.map (F.functor.map k) = 0 := by
  rw [map_pairing_block, h, zero_comp]

local instance pairingVanishingDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pairingVanishingDerivedSite (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of Y)
local instance pairingVanishingTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

open TopologicalSpace Opposite
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

/-- All pairing blocks outside opposite finite pure degrees vanish on one
common neighbourhood, in the actual restricted symmetric form. -/
theorem finite_pure_pairing_blocks_vanish_on_subopens
    {ι : Type} [Fintype ι] {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X : TestSpace) (A : (M.duality X).Form)
    (P : ι → LocalCategory (L X)) (V W : ι → FGModuleCat.{0} ℝ) (r : ι → ℤ)
    (eP : ∀ i, (P i).obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (r i)).obj
      (constSheaf (V i).obj))
    (eDP : ∀ i, ((M.duality X).obj (P i)).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (-r i)).obj
        (constSheaf (W i).obj))
    (u : ∀ i, P i ⟶ A.obj) (x : X.top) :
    ∃ (N : Opens X.top), x ∈ N ∧ ∀ (Q : Opens X.top), Q ≤ N →
      ∀ i k, r i + r k ≠ 0 →
        let R := M.restrict X (openSpace X Q)
          (show C((openSpace X Q).top, X.top) from ⟨Subtype.val, continuous_subtype_val⟩)
          (openInclusion_isOpenEmbedding Q)
        R.functor.map (u i) ≫ (R.toDualityFunctor.mapForm A).pairing.hom ≫
          (M.duality (openSpace X Q)).map (R.functor.map (u k)) = 0 := by
  classical
  let J := {p : ι × ι // r p.1 + r p.2 ≠ 0}
  have hdeg (p : J) : r p.val.1 ≠ -r p.val.2 := by
    have hp := p.property
    omega
  obtain ⟨N, hxN, hN⟩ := finite_local_pure_homs_vanish_on_subopens M X
    (fun p : J => P p.val.1) (fun p : J => (M.duality X).obj (P p.val.2))
    (fun p : J => V p.val.1) (fun p : J => W p.val.2)
    (fun p : J => r p.val.1) (fun p : J => -r p.val.2) hdeg
    (fun p : J => eP p.val.1) (fun p : J => eDP p.val.2)
    (fun p : J => u p.val.1 ≫ A.pairing.hom ≫ (M.duality X).map (u p.val.2)) x
  refine ⟨N, hxN, ?_⟩
  intro Q hQN i k hik
  let R := M.restrict X (openSpace X Q)
    (show C((openSpace X Q).top, X.top) from ⟨Subtype.val, continuous_subtype_val⟩)
    (openInclusion_isOpenEmbedding Q)
  exact map_pairing_block_eq_zero R.toDualityFunctor A (u i) (u k)
    (hN Q hQN ⟨(i, k), hik⟩)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
