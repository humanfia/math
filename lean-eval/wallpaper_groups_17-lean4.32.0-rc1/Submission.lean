import ChallengeDeps
import Submission.Helpers
import Submission.RepresentativeCertificate

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission

theorem there_are_17_wallpaper_groups :
    crystallographicCount 2 = 17 := by
  exact
    Helpers.wallpaperGroupsOfRepresentativeCertificate
      Helpers.wallpaperRepresentativeClassificationCertificate

end Submission
