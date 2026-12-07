-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ProperPairingDetection.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.DualLocalInvertibility

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304ProperSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_character_class_covariance
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance properPairingDetectionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance properPairingDetectionTriangulated {X : TestSpace}
    (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- Equality of actual module-sheaf maps is detected on all stalks. -/
theorem sheaf_hom_eq_of_stalk_eq {X : TopCat.{0}} {A B : RealSheaf X}
    (a b : A ⟶ B)
    (h : ∀ x : X, (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).map a =
      (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) x).map b) : a = b := by
  apply (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X).map_injective
  ext U s
  apply TopCat.Presheaf.section_ext B U
  intro x hx
  erw [← TopCat.Presheaf.stalkFunctor_map_germ_apply,
    ← TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact congrArg (fun u => u (TopCat.Presheaf.germ A.obj U x hx s)) (h x)

section NativePush

variable {j : ℕ} {L : ∀ Z : TestSpace, LocalCategoryData Z} (M : LocalTheory j L)
    (Y : TestSpace) {X : TopCat.{0}} (f : X ⟶ Y.top) (hf : IsClosedMap f)
    {C : Type*} [Category* C] (F : C ⥤ LocalCategory (L Y)) (P : C ⥤ Ambient X)
    (e : F ⋙ localInclusion (L Y) ≅ P ⋙ derivedPushforward (R := ℝ) f)

include e hf

/-- The incoming stalk map of a cutoff arrow is invertible, using its
actual neighborhood of the entire source fibre. -/
theorem nativePush_stalk_isIso_of_source_neighborhood
    (y : Y.top) {N : TopCat.{0}} (k : N ⟶ X) (hk : IsOpenEmbedding k)
    (hfiber : f ⁻¹' {y} ⊆ Set.range k) {A B : C} (a : A ⟶ B)
    (ha : IsIso ((derivedPullback (R := ℝ) k).map (P.map a))) (q : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
        ((localInclusion (L Y)).map (F.map a))) := by
  obtain ⟨V, hy, hV⟩ := pushforward_exists_restriction_isIso_of_source_neighborhood
    f hf y k hk hfiber (P.map a) ha
  let eV := Functor.isoWhiskerRight e (derivedPullback (R := ℝ) (openInclusion V))
  haveI : IsIso (((P ⋙ derivedPushforward (R := ℝ) f) ⋙
      derivedPullback (R := ℝ) (openInclusion V)).map a) := hV
  have hu : IsIso ((derivedPullback (R := ℝ) (openInclusion V)).map
      ((localInclusion (L Y)).map (F.map a))) :=
    (NatIso.isIso_map_iff eV a).mpr inferInstance
  exact local_stalk_map_isIso_of_pullback (L Y)
    (⟨Subtype.val, continuous_subtype_val⟩ : C((openSpace Y V).top, Y.top))
    ⟨y, hy⟩ (F.map a) hu q

/-- A pairing equation on a cutoff block detects the full pairing equation
at a proper-fibre stalk. The outgoing factor is the actual native dual
of the same cutoff arrow. Pairings may be singular or nonsymmetric. -/
theorem nativePush_pairing_stalk_eq_of_source_neighborhood
    (y : Y.top) {N : TopCat.{0}} (k : N ⟶ X) (hk : IsOpenEmbedding k)
    (hfiber : f ⁻¹' {y} ⊆ Set.range k) {A B : C} (a : A ⟶ B)
    (ha : IsIso ((derivedPullback (R := ℝ) k).map (P.map a))) (q : ℤ)
    (p p' : F.obj B ⟶ (M.duality Y).obj (F.obj B))
    (hblock :
      (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
          (F.map a ≫ p ≫ (M.duality Y).map (F.map a)) =
      (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
          (F.map a ≫ p' ≫ (M.duality Y).map (F.map a))) :
    (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map p =
    (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map p' := by
  let K := localInclusion (L Y) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
  haveI : IsIso (K.map (F.map a)) :=
    nativePush_stalk_isIso_of_source_neighborhood Y f hf F P e y k hk hfiber a ha q
  haveI : IsIso (K.map ((M.duality Y).map (F.map a))) :=
    nativePush_dual_stalk_isIso_of_source_neighborhood M Y f hf y k hk hfiber F P e a ha q
  apply (cancel_mono (K.map ((M.duality Y).map (F.map a)))).mp
  apply (cancel_epi (K.map (F.map a))).mp
  simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using hblock

/-- Pointwise proper-fibre cutoff blocks detect the actual whole
cohomology-sheaf pairing map. A different compact cutoff may be used at
each target point. -/
theorem nativePush_pairing_homology_eq_of_source_neighborhoods
    {B : C} (q : ℤ) (p p' : F.obj B ⟶ (M.duality Y).obj (F.obj B))
    (hblocks : ∀ y : Y.top, ∃ (A : C) (a : A ⟶ B) (N : TopCat.{0}) (k : N ⟶ X),
      IsOpenEmbedding k ∧ f ⁻¹' {y} ⊆ Set.range k ∧
      IsIso ((derivedPullback (R := ℝ) k).map (P.map a)) ∧
      (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
          (F.map a ≫ p ≫ (M.duality Y).map (F.map a)) =
      (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
          (F.map a ≫ p' ≫ (M.duality Y).map (F.map a))) :
    (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map p =
    (localInclusion (L Y) ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map p' := by
  apply sheaf_hom_eq_of_stalk_eq
  intro y
  obtain ⟨A, a, N, k, hk, hfiber, ha, hblock⟩ := hblocks y
  exact nativePush_pairing_stalk_eq_of_source_neighborhood M Y f hf F P e
    y k hk hfiber a ha q p p' hblock

end NativePush

end
end Submission.hs304_concrete_character_measures.Descent
