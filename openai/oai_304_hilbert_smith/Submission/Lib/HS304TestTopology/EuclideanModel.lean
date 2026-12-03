-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.DiskTest
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A closed Euclidean model of the sphere-disk test

The compact homotopy target has an explicit model as a closed subset of a
finite-dimensional Euclidean space. This also supplies the locally closed
model needed for actual sheaf test spaces.
-/

namespace Submission.Lib.HS304TestTopology

open Set Metric

theorem sphereDisk_exists_closedEuclidean_model (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))),
      IsClosed s ∧ Nonempty (SphereDisk F ≃ₜ s) := by
  let n := Module.finrank ℝ (F × F)
  let e : (F × F) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ((Module.finBasis ℝ (F × F)).equivFunL.trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm).toHomeomorph
  let s : Set (F × F) := sphere (0 : F) 1 ×ˢ closedBall (0 : F) (1 / 2 : ℝ)
  refine ⟨n, e '' s, e.isClosedMap _ (isClosed_sphere.prod isClosed_closedBall), ?_⟩
  exact ⟨(Homeomorph.Set.prod (sphere (0 : F) 1)
    (closedBall (0 : F) (1 / 2 : ℝ))).symm.trans (e.image s)⟩

end Submission.Lib.HS304TestTopology
