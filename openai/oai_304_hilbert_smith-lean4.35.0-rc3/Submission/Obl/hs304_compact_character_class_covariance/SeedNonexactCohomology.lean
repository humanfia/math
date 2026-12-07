-- Adapted from o215/x1007, commit72a5091 (leaf commit72a5091e), Submission/Obl/hs304_canonical_orbit_spectral_forms/NonexactCohomology.lean.
import Submission.Obl.hs304_compact_character_class_covariance.SeedNonexactCoreRigidity
import Submission.Obl.hs304_compact_character_class_covariance.SeedLowestDegreeDetection
import Submission.Lib.HS304ProperSheaves.DerivedStalkBounds
import Submission.Lib.HS304PointWitt.PointCoefficients

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance seedNonexactCohomology1 (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance seedNonexactCohomology2 (Z : TopCat.{0}) : (testObjects Z).IsTriangulated :=
  testObjects_triangulated Z
local instance seedNonexactCohomology3 (Z : TopCat.{0}) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) n).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf Z) n
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf Z) n).Linear ℝ
  infer_instance

/-- Actual derived direct image preserves lower cohomological bounds,
because its left adjoint is the exact actual inverse image. -/
theorem derivedPush_preserves_lower_bound {X Y : TopCat.{0}} (f : X ⟶ Y)
    (A : Ambient X) (n : ℤ) (hA : A.IsGE n) : ((derivedPush f).obj A).IsGE n :=
  derivedRightAdjoint_preserves_isGE (derivedPullback (R := ℝ) f) (derivedPush f)
    (derivedPullbackPushforwardAdjunction (R := ℝ) f)
    (fun B r hB => Submission.Lib.HS304ProperSheaves.exactDerived_preserves_isLE
      (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f) B r hB) A n hA

/-- The lowest cohomology of an arbitrary native comparison defect is an
actual scalar, without exactness of ordinary direct image. -/
theorem corePush_naturalEnd_lowest_homology_scalar {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) [PreconnectedSpace X.top] (f : X.top ⟶ Y.top)
    (n : ℤ) (A : TestCategory X.top)
    (eA : (testInclusion X.top).obj A ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) n).obj (realConstant X.top))
    (θ : testInclusion X.top ⋙ derivedPush f ⟶ testInclusion X.top ⋙ derivedPush f) :
    ∃ c : ℝ, (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) n).map (θ.app A) =
      c • 𝟙 ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) n).obj
        ((derivedPush f).obj ((testInclusion X.top).obj A))) := by
  have hA : ((testInclusion X.top).obj A).IsGE n :=
    DerivedCategory.Plus.TStructure.t.isGE_of_iso eA.symm n
  haveI : ((testInclusion X.top ⋙ derivedPush f).obj A).IsGE n :=
    derivedPush_preserves_lower_bound f ((testInclusion X.top).obj A) n hA
  obtain ⟨c, hc⟩ := corePush_naturalEnd_single_scalar T X Y f n A eA θ
  exact ⟨c, lowest_homology_scalar_of_single_maps _ n (θ.app A) c hc⟩

end
end Submission.Obl.hs304_compact_character_class_covariance
