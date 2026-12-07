import Submission.P2M.Context_735c229077934531b71b4fc87e20f54b
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_lineSection_data
                                                  
                                                         

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_e0834810d2064d6f9c9ca0a56ed8a4d5.solution {K : Set Plane} {P u : Plane} {a : ℝ}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hu : u ∈ sphere (0 : Plane) 1)
    (ha : 0 < a) (hfront : P + a • u ∈ frontier K) :
    a = radialExit K P u := by
  have hu0 : u ≠ 0 := by
    intro hzero
    subst u
    simp at hu
  obtain ⟨α, β, hα, hβ, hsection, _hinterior, hfrontier⟩ :=
    lineSection_data hK hconv hP hu0
  have haβ : a = β := by
    rcases (hfrontier a).mp hfront with haα | haβ
    · subst a
      linarith
    · exact haβ
  have hset : {r : ℝ | 0 ≤ r ∧ P + r • u ∈ K} = Set.Icc 0 β := by
    ext r
    change (0 ≤ r ∧ P + r • u ∈ K) ↔ r ∈ Set.Icc 0 β
    rw [hsection]
    constructor
    · rintro ⟨hr0, _hαr, hrβ⟩
      exact ⟨hr0, hrβ⟩
    · rintro ⟨hr0, hrβ⟩
      exact ⟨hr0, hα.le.trans hr0, hrβ⟩
  rw [haβ]
  simp [radialExit, hset, hβ.le]

