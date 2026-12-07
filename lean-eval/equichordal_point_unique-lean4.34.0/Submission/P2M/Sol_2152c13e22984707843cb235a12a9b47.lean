import Submission.P2M.Context_03b8e7aba25e4f038d305b01a153eeb9
import Submission.Theorems.Thm_Geometry_Equichordal_centeredBoundaryOrbitData_of_central_symmetry
import Submission.Theorems.Thm_Geometry_Equichordal_axisEndpointData_exists
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_axis_center_eq_zero
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_frontier_vertical_and_central_symmetry
                                                                                      
                                                                
                                                                       
                                                                                          

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set

theorem _root_.P2M_Sol_2152c13e22984707843cb235a12a9b47.solution (cfg : GeneralizedConfig) : Nonempty (CenteredBoundaryOrbitData cfg) := by
  obtain ⟨E⟩ := axisEndpointData_exists cfg
  have hc := normalized_axis_center_eq_zero cfg E
  have hs := (normalized_frontier_vertical_and_central_symmetry cfg).2
  have hneg : MapsTo (fun p : Plane ↦ -p) (frontier cfg.K) (frontier cfg.K) := by
    intro p hp
    rw [← hs]
    exact ⟨p, hp, rfl⟩
  exact centeredBoundaryOrbitData_of_central_symmetry cfg E hc hneg

