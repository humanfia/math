import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TruncatedLeg

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.BraidingEdge

open Set Function LeanEval.KnotTheory
open Lib.RelativeGraphBraiding

noncomputable section

variable {κ : Type*} (a b : κ → R3)

/-- Any directed exterior walk traverses subdivided edges of the marked graph
in the same order after the change of coordinates. -/
theorem diamond_exterior_walk {x y : R3} {S : Set R3} (p : DirectedPath (GraphEdge a b) x y S) :
    DirectedPath (GraphEdge (diamondFirst a b) (diamondLast a b))
      (saddlePosition.H 1 x) (saddlePosition.H 1 y) (saddlePosition.H 1 '' S) := by
  exact p.map _ (by rintro _ _ _ ⟨i,rfl,rfl,rfl⟩; exact diamond_exterior_path a b i)

theorem diamond_spokes (j : Fin 4) : ∃ e : DiamondCell a b,
    diamondFirst a b e = SaddleReading.SaddleGerm.first j ∧
      diamondLast a b e = SaddleReading.SaddleGerm.last j := by
  have all : Surjective spokeTag := by
    intro i
    fin_cases i
    · exact ⟨(true,true),rfl⟩
    · exact ⟨(true,false),rfl⟩
    · exact ⟨(false,true),rfl⟩
    · exact ⟨(false,false),rfl⟩
  obtain ⟨k,rfl⟩ := all j
  exact ⟨centralCell a b k,central_endpoints a b k⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.BraidingEdge
