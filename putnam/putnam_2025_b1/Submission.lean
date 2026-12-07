import ChallengeDeps
import Submission.Helpers

open Affine EuclideanGeometry

namespace Submission

theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by
  refine ⟨color 0, fun P => ?_⟩
  by_contra hne
  exact Helpers.no_two_colors h (fun hP0 => hne (by rw [hP0])) hne

end Submission
