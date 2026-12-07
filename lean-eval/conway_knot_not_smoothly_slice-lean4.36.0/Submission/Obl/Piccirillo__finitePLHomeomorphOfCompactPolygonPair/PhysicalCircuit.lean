import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RectangleSeparation

open Set Metric Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section
open AxialGerm (axialPoint)

abbrev band (a b : ℝ) : Set ℝ := {t | |t| ∈ Icc a b}

/-- The two physical arcs and the exact collars between them, measured in
the unit ball coordinates of H. -/
structure PhysicalCircuit (H : R3 ≃ₜ R3) where
  a : ℝ
  b : ℝ
  positive : 0 < a
  inner_lt : a < 1
  outer_gt : 1 < b
  top : b < 3
  A : Set R3
  B : Set R3
  inner : PolyArc (H (axialPoint (-a))) (H (axialPoint a)) A
  outer : PolyArc (H (axialPoint (-b))) (H (axialPoint b)) B
  inside : ∀ x ∈ A, ‖H.symm x‖ < 1
  outside : ∀ x ∈ B, 1 < ‖H.symm x‖
  inner_height : ∀ t, H (axialPoint t) ∈ A → |t| ≤ a
  outer_height : ∀ t, H (axialPoint t) ∈ B → b ≤ |t|
  collars : ∃ F : Finset (ℝ →ᵃ[ℝ] R3), ∀ t ∈ band a b, ∃ L ∈ F, H (axialPoint t) = L t
  unknot : ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
    g '' ((A ∪ B) ∪ (H ∘ axialPoint) '' band a b) = DiskSweep.boundaryEdges {u,v,w}

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
