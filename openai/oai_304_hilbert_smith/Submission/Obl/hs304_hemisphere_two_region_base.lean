import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SupportedWittStages
import Submission.Obl.hs304_hemisphere_two_region_base.TwoRegionBase

/-!
# `Submission.hs304_hemisphere_two_region_base`

The two-region base of the hemisphere-stage chain (o258), proved on o252's branch x1223:
the native supported Witt groups of the last stage split over its two disjoint centered
regions, region contraction identifies each region with the point, and the presentation
bridge identifies the native reduced comparison with the frozen `reducedStage`.
-/

theorem Submission.hs304_hemisphere_two_region_base : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T → Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → Submission.Lib.HS304PoleRowInputs.NativeOpenCoverCofinality → Submission.Lib.HS304PoleRowInputs.LocalizationRows → Submission.Lib.HS304PoleRowInputs.RegionContraction T → Submission.Lib.HS304FiniteAlgebra.HasExponentBound (Submission.Lib.HS304SupportedWittStages.reducedStage T (2 * j + 3) (2 * j + 3)).map 1 :=
  fun j T hT _ _ _ cofinality _ hRC =>
    Submission.Obl.hs304_hemisphere_two_region_base.twoRegionBase j T hT cofinality hRC
