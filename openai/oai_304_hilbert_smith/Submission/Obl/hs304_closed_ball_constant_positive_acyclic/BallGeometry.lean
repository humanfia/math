import Submission.Lib.HS304SheafWitt

set_option autoImplicit false

namespace Submission.Obl.hs304_closed_ball_constant_positive_acyclic

open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Coordinates on the literal Euclidean closed ball, with the product topology. -/
def ballCoordinates (n : ℕ) : (TestSpace.closedBall n).top → (Fin n → ℝ) :=
  fun x => EuclideanSpace.equiv (Fin n) ℝ x.val

lemma ballCoordinates_isEmbedding (n : ℕ) : Topology.IsEmbedding (ballCoordinates n) := by
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isEmbedding.comp
    Topology.IsEmbedding.subtypeVal

lemma ballCoordinates_image_univ_convex (n : ℕ) :
    Convex ℝ (ballCoordinates n '' Set.univ) := by
  have heq : ballCoordinates n '' Set.univ =
      (EuclideanSpace.equiv (Fin n) ℝ) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
  rw [heq]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).linear_image
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

lemma closedBall_univ_isCompact (n : ℕ) :
    IsCompact (Set.univ : Set (TestSpace.closedBall n).top) := by
  letI : CompactSpace (TestSpace.closedBall n).top :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  exact isCompact_univ

end
end Submission.Obl.hs304_closed_ball_constant_positive_acyclic
