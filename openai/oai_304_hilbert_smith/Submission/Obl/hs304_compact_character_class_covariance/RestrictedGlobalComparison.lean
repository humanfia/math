import Submission.Obl.hs304_compact_character_class_covariance.GlobalPushScalar
import Submission.Obl.hs304_compact_character_class_covariance.ExactCohomologyScalar

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance restrictedGlobalChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X

/-- After any exact real-linear restriction, arbitrary global push
comparisons conjugate every local ambient endomorphism identically on
cohomology. The local endomorphism need not extend globally. -/
theorem corePush_exactRestriction_comparison_homology_conjugate_eq
    {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X Y : TestSpace) [PreconnectedSpace X.top] (f : C(X.top, Y.top))
    (hf : IsClosedMap f) (q : ℤ) (B : TestCategory X.top)
    (eB : B.obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) q).obj
      (realConstant X.top))
    (Z : TopCat.{0}) (J : RealSheaf Y.top ⥤ RealSheaf Z)
    [J.Additive] [J.PreservesHomology] [J.Linear ℝ]
    (G : TestCategory X.top ⥤ Ambient Y.top)
    (α β : testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ≅ G)
    (A : TestCategory X.top)
    (u : End (J.rightDerivedFunctorPlus.obj ((derivedPush (TopCat.ofHom f)).obj A.obj))) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) q).map
        (J.rightDerivedFunctorPlus.map (α.app A).inv ≫ u ≫
          J.rightDerivedFunctorPlus.map (α.app A).hom) =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) q).map
        (J.rightDerivedFunctorPlus.map (β.app A).inv ≫ u ≫
          J.rightDerivedFunctorPlus.map (β.app A).hom) := by
  let τ := (α ≪≫ β.symm).hom
  obtain ⟨c, hc⟩ := corePush_naturalEnd_homology_scalar_of_germLocalization
    T hT X Y f hf q B eB τ
  let e := J.rightDerivedFunctorPlus.mapIso (α.app A)
  let d := J.rightDerivedFunctorPlus.mapIso (β.app A)
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Z) q
  have hτ := exactDerived_homology_map_scalar J
    ((derivedPush (TopCat.ofHom f)).obj A.obj) q (τ.app A) c (hc A)
  have hr : H.map (e.hom ≫ d.inv) = c • 𝟙
      (H.obj (J.rightDerivedFunctorPlus.obj ((derivedPush (TopCat.ofHom f)).obj A.obj))) := by
    change H.map (J.rightDerivedFunctorPlus.map ((α.app A).hom ≫ (β.app A).inv)) =
      c • 𝟙 _ at hτ
    change H.map (J.rightDerivedFunctorPlus.map (α.app A).hom ≫
      J.rightDerivedFunctorPlus.map (β.app A).inv) = c • 𝟙 _
    rw [← J.rightDerivedFunctorPlus.map_comp]
    exact hτ
  have h := homology_conjugate_eq_of_scalar_ratio H e d u c hr
  exact h

end
end Submission.Obl.hs304_compact_character_class_covariance
