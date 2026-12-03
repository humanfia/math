import Submission.Obl.hs304_compact_character_class_covariance.CoreStalkSpanning
import Submission.Obl.hs304_compact_character_class_covariance.RoofRigidity
import Submission.Obl.hs304_compact_character_class_covariance.SeedNonexactCohomology
import Submission.Lib.HS304SheafCharacters.SheafStalkEpi

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance globalScalarChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X

/-- On a connected source, every global natural endomorphism of actual
direct image on the native core acts by one scalar on each cohomology
degree, simultaneously for all native objects. The scalar can vary with
the degree. -/
theorem corePush_naturalEnd_homology_scalar_of_germLocalization {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X Y : TestSpace) [PreconnectedSpace X.top]
    (f : C(X.top, Y.top)) (hf : IsClosedMap f) (q : ℤ) (B : TestCategory X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj
      (realConstant X.top))
    (θ : testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f)) :
    ∃ c : ℝ, ∀ A : TestCategory X.top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map (θ.app A) =
        c • 𝟙 ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).obj
          ((derivedPush (TopCat.ofHom f)).obj A.obj)) := by
  obtain ⟨c, hc⟩ := corePush_naturalEnd_lowest_homology_scalar
    T X Y (TopCat.ofHom f) q B eB θ
  refine ⟨c, ?_⟩
  intro A
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  apply Submission.Lib.HS304SheafCharacters.moduleSheaf_hom_ext_stalks
  intro y
  let S := Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
  let F := coreCohomologyStalkPush X Y f y q
  let τ : F ⟶ F := Functor.whiskerRight θ (H ⋙ S)
  have hBc : τ.app B = c • 𝟙 (F.obj B) := by
    change S.map (H.map (θ.app B)) = c • 𝟙 (F.obj B)
    have hc' : H.map (θ.app B) = c • 𝟙 (H.obj ((derivedPush (TopCat.ofHom f)).obj B.obj)) := hc
    have hS := congrArg S.map hc'
    rw [S.map_smul] at hS
    erw [S.map_id] at hS
    exact hS
  have hB (w : F.obj B) : (τ.app B).hom w = c • w := by
    rw [hBc]
    rfl
  have hA := natEnd_eq_scalar_of_spanning_roofs F B
    (core_cohomology_stalk_spanning_roofs T hT X Y f hf y q B eB) τ c hB A
  change S.map (H.map (θ.app A)) = c • 𝟙 (F.obj A) at hA
  change S.map (H.map (θ.app A)) =
    S.map (c • 𝟙 (H.obj ((derivedPush (TopCat.ofHom f)).obj A.obj)))
  rw [S.map_smul]
  erw [S.map_id]
  exact hA

/-- Every actual ambient morphism commutes with a global comparison
defect on cohomology. -/
theorem corePush_naturalEnd_homology_commutes_of_germLocalization {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X Y : TestSpace) [PreconnectedSpace X.top]
    (f : C(X.top, Y.top)) (hf : IsClosedMap f) (q : ℤ) (B : TestCategory X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj
      (realConstant X.top))
    (θ : testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f))
    (A A' : TestCategory X.top)
    (a : (derivedPush (TopCat.ofHom f)).obj A.obj ⟶
      (derivedPush (TopCat.ofHom f)).obj A'.obj) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map (θ.app A ≫ a) =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map (a ≫ θ.app A') := by
  obtain ⟨c, hc⟩ := corePush_naturalEnd_homology_scalar_of_germLocalization
    T hT X Y f hf q B eB θ
  rw [Functor.map_comp, Functor.map_comp, hc A, hc A', Linear.smul_comp,
    Linear.comp_smul]
  erw [Category.id_comp]

end
end Submission.Obl.hs304_compact_character_class_covariance
