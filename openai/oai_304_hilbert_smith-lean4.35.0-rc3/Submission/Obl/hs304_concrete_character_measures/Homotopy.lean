import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.EuclideanModel

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304TestTopology

noncomputable section

local instance homotopyDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance homotopyTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The compact sphere-disk comparison target as an actual geometric test space. -/
def sphereDiskTest (d : ℕ) : TestSpace where
  top := TopCat.of (SphereDisk (EuclideanSpace ℝ (Fin (d + 1))))
  euclidean := by
    obtain ⟨n, s, hs, he⟩ :=
      sphereDisk_exists_closedEuclidean_model (EuclideanSpace ℝ (Fin (d + 1)))
    exact ⟨n, s, hs.isLocallyClosed, he⟩

/-- Integral covariance from the two sphere-disk projections implies integral
homotopy invariance. The basepoint may move throughout the homotopy. -/
theorem sphereMeasure_homotopy_of_disk_covariance
    {j : ℕ} (T : Geometry j) {Y Γ : Type} [TopologicalSpace Y] [CompactSpace Y]
    (μ : C(Y, (TestSpace.sphere (2 * j + 3)).top) → Set Γ → sphereGroup T)
    (ν : C(Y, (sphereDiskTest (2 * j + 3)).top) → Set Γ →
      WittGroup (T.duality (sphereDiskTest (2 * j + 3))))
    (hfst : ∀ (t : C(Y, (sphereDiskTest (2 * j + 3)).top)) (E : Set Γ),
      μ (sphereDiskFst.comp t) E =
        T.wittPush (sphereDiskTest (2 * j + 3)) (TestSpace.sphere (2 * j + 3))
          sphereDiskFst (ν t E))
    (hsnd : ∀ (t : C(Y, (sphereDiskTest (2 * j + 3)).top)) (E : Set Γ),
      μ (sphereDiskSnd.comp t) E =
        T.wittPush (sphereDiskTest (2 * j + 3)) (TestSpace.sphere (2 * j + 3))
          sphereDiskSnd (ν t E))
    {t₀ t₁ : C(Y, (TestSpace.sphere (2 * j + 3)).top)} (ht : t₀.Homotopic t₁)
    (E : Set Γ) : μ t₀ E = μ t₁ E := by
  apply homotopy_invariant_of_disk_tests (fun t => μ t E) ?_ ht
  intro t
  exact (hfst t E).trans ((congrArg (fun f => f (ν t E))
    (T.pushHomotopy (sphereDiskTest (2 * j + 3)) (TestSpace.sphere (2 * j + 3))
      sphereDiskFst sphereDiskSnd sphereDisk_maps_homotopic)).trans (hsnd t E).symm)

end

end Submission.Obl.hs304_concrete_character_measures
