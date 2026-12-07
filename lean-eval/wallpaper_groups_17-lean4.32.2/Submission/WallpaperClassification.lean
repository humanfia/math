import Submission.WallpaperNormalFormHighDihedral
import Submission.PmgGraph

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- A chosen canonical normal form for a planar crystallographic group. -/
def wallpaperNormalFormOf
    (G : CrystallographicGroup 2) : WallpaperNormalForm G :=
  Classical.choice (exists_wallpaperNormalForm G)

/-- The wallpaper catalogue row selected by the canonical normal-form construction. -/
def wallpaperCodeOf
    (G : CrystallographicGroup 2) : WallpaperCode :=
  (wallpaperNormalFormOf G).code

/-- Equality of selected catalogue rows is sufficient for affine equivalence. -/
theorem affinelyEquivalent_of_wallpaperCodeOf_eq
    (G H : CrystallographicGroup 2)
    (hcode : wallpaperCodeOf G = wallpaperCodeOf H) :
    AffinelyEquivalent G.1 H.1 := by
  exact
    affinelyEquivalent_of_normalForms_same_code_all
      (wallpaperNormalFormOf G) (wallpaperNormalFormOf H)
      (wallpaperCodeOf G) rfl hcode.symm

end

end Submission.Catalogue
