-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/StarGraph.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/StarGraph.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.StarTips
import Submission.Lib.RelativeGraphBraiding

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Set Function LeanEval.KnotTheory
open Submission.Lib.RelativeGraphBraiding
open Submission.Lib.RelativeGraphBraiding.GraphPerturbation (EmbeddedEdges)
noncomputable section

/-- Braid an arbitrary finite embedded exterior attached to the four concrete
saddle spokes. The ambient isotopy fixes a neighborhood of the common vertex,
and its endpoints fix the full directed spokes. -/
theorem marked_saddle_graph {ι : Type*} [Finite ι] {a b : ι → R3} (embed : EmbeddedEdges a b)
    (spokes : ∀ k : Fin 4, ∃ j : ι, a j = first k ∧ b j = last k)
    (incident : ∀ j, center ∈ segment ℝ (a j) (b j) →
      ∃ k, a j = first k ∧ b j = last k) : MarkedGraph a b (range tip) {center} := by
  refine ⟨embed,?_,shadow_injective,shadow_off_axis,shadow_regular,isCompact_singleton,?_,?_⟩
  · intro x hx
    obtain ⟨k,alt⟩ := marked_end x hx
    obtain ⟨i,ai,bi⟩ := spokes k
    exact alt.elim (fun e => Or.inl ⟨i,ai.trans e⟩) (fun e => Or.inr ⟨i,bi.trans e⟩)
  · rintro x (rfl : x = center)
    obtain ⟨i,ai,bi⟩ := spokes 0
    apply mem_iUnion.mpr
    exact ⟨i,by rw [ai,bi]; exact right_mem_segment ℝ (first 0) center⟩
  · rintro j x (rfl : x = center) hx
    obtain ⟨k,ai,bi⟩ := incident j hx
    rw [ai,bi]
    exact ⟨first_mem k,last_mem k,oriented_tip k⟩

/-- Braid an arbitrary finite embedded exterior attached to the four concrete
saddle spokes. The ambient isotopy fixes a neighborhood of the common vertex,
and its endpoints fix the full directed spokes. -/
theorem braid_saddle_graph {ι : Type*} [Finite ι] {a b : ι → R3} (embed : EmbeddedEdges a b)
    (spokes : ∀ k : Fin 4, ∃ j : ι, a j = first k ∧ b j = last k)
    (incident : ∀ j, center ∈ segment ℝ (a j) (b j) →
      ∃ k, a j = first k ∧ b j = last k) : Braided a b (range tip) {center} := by
  exact braid_marked_graph (marked_saddle_graph embed spokes incident)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
