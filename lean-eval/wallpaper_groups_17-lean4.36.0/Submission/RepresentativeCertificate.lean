import Submission.Helpers
import Submission.RealizationAffineSet
import Submission.RepresentativeNumericalInvariants
import Submission.RepresentativeOrientation
import Submission.RepresentativeModThree

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/--
The numerical, orientation, and two small congruence invariants separate all
seventeen explicit catalogue representatives.
-/
theorem WallpaperCode.eq_of_representatives_affinelyEquivalent
    {c d : WallpaperCode}
    (h : AffinelyEquivalent c.representative.1 d.representative.1) :
    c = d := by
  have hnum :=
    WallpaperCode.numericalInvariants_eq_of_affinelyEquivalent h
  have horient :=
    WallpaperCode.hasReflection_eq_of_affinelyEquivalent h
  have htwo :=
    AffinelyEquivalent.hasModTwoTrivialOrientationReverser_iff h
  have hthree :=
    AffinelyEquivalent.hasCommonReflectionClassModThree_iff h
  cases c <;> cases d <;>
    simp_all [WallpaperCode.pointGroupOrder,
      WallpaperCode.fixedPointOrder,
      WallpaperCode.pointGroupKind,
      PlanarPointGroupKind.hasReflection,
      pm_hasModTwoTrivialOrientationReverser,
      cm_not_hasModTwoTrivialOrientationReverser,
      pmm_hasModTwoTrivialOrientationReverser,
      cmm_not_hasModTwoTrivialOrientationReverser,
      p31m_hasCommonReflectionClassModThree,
      p3m1_not_hasCommonReflectionClassModThree]

end

end Submission.Catalogue

namespace Submission.Helpers

open Catalogue

noncomputable section

/-- The explicit seventeen-row representative certificate. -/
noncomputable def wallpaperRepresentativeClassificationCertificate :
    RepresentativeClassificationCertificate where
  affine := {
    representative := fun i =>
      (wallpaperCodeEquivFin.symm i).representative
    exhaustive := by
      intro G
      refine
        ⟨wallpaperCodeEquivFin (wallpaperCodeOf G), ?_⟩
      change
        AffinelyEquivalent G.1
          (wallpaperCodeEquivFin.symm
            (wallpaperCodeEquivFin (wallpaperCodeOf G))).representative.1
      simpa using affinelyEquivalent_wallpaperCodeRepresentative G
    unique := by
      intro i j hij
      change
        AffinelyEquivalent
          (wallpaperCodeEquivFin.symm i).representative.1
          (wallpaperCodeEquivFin.symm j).representative.1 at hij
      apply wallpaperCodeEquivFin.symm.injective
      exact
        WallpaperCode.eq_of_representatives_affinelyEquivalent hij
  }

end

end Submission.Helpers
