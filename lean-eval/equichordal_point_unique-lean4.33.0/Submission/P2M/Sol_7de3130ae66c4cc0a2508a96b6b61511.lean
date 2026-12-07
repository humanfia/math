import Submission.P2M.Context_37585776901042f8a0005a83e4083ec4
import Submission.Theorems.Thm_Geometry_Equichordal_encoded_pair_to_generalized
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_exists
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryFanData_raw_trajectory_dynamics
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_nonexistence
                                                                    
                                                               
                                                                                
                                                                           

open Geometry.Equichordal LeanEval.Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_7de3130ae66c4cc0a2508a96b6b61511.solution {K : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty) :
    ¬ ∃ P Q : Plane,
      P ≠ Q ∧ IsEquichordalPoint K P ∧ IsEquichordalPoint K Q := by
  intro hpair
  obtain ⟨cfg⟩ := encoded_pair_to_generalized hK hconv hne hpair
  obtain ⟨D, _⟩ := boundaryFanData_exists cfg 1 zero_lt_one
  obtain ⟨T, _⟩ := boundaryFanData_raw_trajectory_dynamics cfg D
  exact rawBoundaryTrajectory_nonexistence cfg D T

