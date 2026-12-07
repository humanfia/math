import Submission.P2M.Context_8ddb7b62fb874514b35bb07fa0ba4bf8
import Submission.Theorems.Thm_Geometry_Equichordal_centered_boundary_koenigs_pair
import Submission.Theorems.Thm_Geometry_Equichordal_axisEndpointData_exists
import Submission.Theorems.Thm_Geometry_Equichordal_endpointStrongPlaques_exists
import Submission.Theorems.Thm_Geometry_Equichordal_regularBoundaryGerm_of_strong
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_axis_center_eq_zero
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_frontier_vertical_and_central_symmetry
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
                                                                       
                                                                
                                                                     
                                                                      
                                                                       
                                                                                          
                                                              

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set

private noncomputable def planeSphereCircleHomeomorph :
    sphere (0 : Plane) 1 ≃ₜ Circle where
  toFun u := ⟨planeComplexIso u.1, by
    change planeComplexIso u.1 ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, planeComplexIso.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.2⟩
  invFun z := ⟨planeComplexIso.symm z.1, by
    rw [mem_sphere_zero_iff_norm, planeComplexIso.symm.norm_map]
    exact Circle.norm_coe z⟩
  left_inv u := by
    apply Subtype.ext
    exact planeComplexIso.symm_apply_apply u.1
  right_inv z := by
    apply Circle.ext
    exact planeComplexIso.apply_symm_apply z.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact planeComplexIso.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact planeComplexIso.symm.continuous.comp continuous_subtype_val

theorem _root_.P2M_Sol_ea158285190741309e8461aaee8d4551.solution (cfg : GeneralizedConfig) :
    Nonempty (BoundaryKoenigsPair (frontier cfg.K) cfg.b) := by
  obtain ⟨E⟩ := axisEndpointData_exists cfg
  obtain ⟨P⟩ := endpointStrongPlaques_exists cfg E
  have hcenter := normalized_axis_center_eq_zero cfg E
  have hleftAxis : E.left = axisPoint (-1 / 2) := by
    rw [E.left_eq, hcenter]
    congr 1
    norm_num
  have hleft : E.left ∈ frontier cfg.K := by
    have h : E.left ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hcircle : Nonempty (frontier cfg.K ≃ₜ Circle) :=
    ⟨cfg.frontierEquiv.symm.trans planeSphereCircleHomeomorph⟩
  obtain ⟨R⟩ := regularBoundaryGerm_of_strong P.stableData P.stableRetraction
    (frontier cfg.K) E.left P.leftCoordinate hleft hcircle P.leftCoordinate_eq
    P.leftCoordinate_real P.leftCoordinate_inner P.stableBoundaryGerm
  rw [hleftAxis] at R hleft
  have hflip : ∀ p ∈ frontier cfg.K,
      p ∈ flipDomain (axisPoint cfg.b) ∧
      endpointFlip (axisPoint cfg.b) p ∈ frontier cfg.K :=
    fun p hp => endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hp
  have hneg : MapsTo (fun p : Plane => -p) (frontier cfg.K) (frontier cfg.K) := by
    intro p hp
    rw [← (normalized_frontier_vertical_and_central_symmetry cfg).2]
    exact ⟨p, hp, rfl⟩
  exact centered_boundary_koenigs_pair cfg.b_pos cfg.b_lt_half R hleft
    (fun p hp => (hflip p hp).1) (fun p hp => (hflip p hp).2) hneg

