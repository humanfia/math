import Submission.P2M.Context_35415c6abf04430db9a494d55084a1bf
import Submission.Definitions.Def_Geometry_Equichordal_Radial
                                                  

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_957d89f5772c4785a28d687e8474fded.solution  (K : Set Plane) (P : Plane) :
    IsEquichordalPoint K P ↔ ∃ L, HasChordLength K P L := by
  constructor
  · rintro ⟨hP, L, hL, hchord⟩
    exact ⟨L, hP, hL, hchord⟩
  · rintro ⟨L, hP, hL, hchord⟩
    exact ⟨hP, L, hL, hchord⟩

