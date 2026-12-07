import Submission.P2M.Context_82e1ba49dacb48b2afc8292987e8ed0a
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_frontier_reflected_pair
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_reversing_symmetry
import Submission.Theorems.Thm_Geometry_Equichordal_reversing_symmetry_orbit_limits
import Submission.Theorems.Thm_Geometry_Equichordal_endpointStrongPlaques_exists
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_global_dynamics_of_strong_germ
                                                                           
                                                                               
                                                                        
                                                                     
                                                                                           

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_080d0ed67d6d4ac280e967e901ebed80.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    E.center = 0 := by
  obtain ⟨P⟩ := endpointStrongPlaques_exists cfg E
  obtain ⟨T, hT, _hfixed, hforward, hbackward⟩ :=
    normalized_boundary_global_dynamics_of_strong_germ cfg E
      P.stableData P.stableRetraction P.leftCoordinate
      P.stableBoundaryGerm P.stable_real_equation
  by_contra hc
  obtain ⟨p, q, hp, hq, hpq⟩ := normalized_frontier_reflected_pair cfg E hc
  have hpR : p.1 ≠ E.right := by
    intro h
    rw [h, E.right_eq] at hp
    simpa [axisPoint] using hp
  have hqL : q.1 ≠ E.left := by
    intro h
    rw [h, E.left_eq] at hq
    simpa [axisPoint] using hq
  have hcont : Continuous reflectVertical := verticalReflection.continuous
  have heq := reversing_symmetry_orbit_limits T reflectVertical hcont
    (normalized_boundary_reversing_symmetry cfg T hT) p q hpq E.left E.right
    (hforward p hpR) (hbackward q hqL)
  have haxis (a : ℝ) : reflectVertical (axisPoint a) = axisPoint (-a) := by
    ext i
    fin_cases i <;>
      simp [reflectVertical, verticalReflection, axisPoint,
        LinearIsometryEquiv.piLpCongrRight_apply]
  rw [E.left_eq, E.right_eq, haxis] at heq
  have hx := congrArg (fun X : Plane => X 0) heq
  simp [axisPoint] at hx
  apply hc
  linarith

