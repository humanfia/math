import Submission.P2M.Sol_957d89f5772c4785a28d687e8474fded
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isEquichordalPoint_iff  (K : Set Plane) (P : Plane) :
    IsEquichordalPoint K P ↔ ∃ L, HasChordLength K P L := by
  first
    | (revert K P; exact @_root_.P2M_Sol_957d89f5772c4785a28d687e8474fded.solution)
    | (revert K P; exact no_implicit_lambda% _root_.P2M_Sol_957d89f5772c4785a28d687e8474fded.solution)
    | (revert K P; exact _root_.P2M_Sol_957d89f5772c4785a28d687e8474fded.solution)
    | (apply _root_.P2M_Sol_957d89f5772c4785a28d687e8474fded.solution <;> assumption)
    | exact _root_.P2M_Sol_957d89f5772c4785a28d687e8474fded.solution
    | (intros; apply _root_.P2M_Sol_957d89f5772c4785a28d687e8474fded.solution <;> assumption)
