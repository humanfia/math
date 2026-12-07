import Submission.P2M.Context_82f6835a3d3745a283ba4f6e1dbef2aa
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_lineSection_data
                                                  
                                                         

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_1192299e11784ad7a3ad3b1d469f5844.solution {K : Set Plane} {P u : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hu : u ∈ sphere (0 : Plane) 1) :
    ∃! r : ℝ, 0 < r ∧ P + r • u ∈ frontier K := by
  have hu0 : u ≠ 0 := by
    intro hzero
    subst u
    simp at hu
  obtain ⟨α, β, hα, hβ, _hsection, _hinterior, hfrontier⟩ :=
    lineSection_data hK hconv hP hu0
  refine ⟨β, ⟨hβ, (hfrontier β).mpr (Or.inr rfl)⟩, ?_⟩
  intro r hr
  rcases (hfrontier r).mp hr.2 with hrα | hrβ
  · subst r
    linarith
  · exact hrβ

