import Submission.P2M.Context_29e31b39898048d5be29d0bab0b28644
import Submission.Theorems.Thm_Geometry_Equichordal_centered_reflectVertical_eventually
import Submission.Theorems.Thm_Geometry_Equichordal_axisEndpointData_exists
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_axis_center_eq_zero
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_global_analytic_dynamics
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_frontier_horizontal_symmetry
import Submission.Theorems.Thm_Geometry_Equichordal_image_mem_of_attracting_orbit
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_reversing_symmetry
                                                                            
                                                                
                                                                       
                                                                                     
                                                                                
                                                                      
                                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

private theorem reflectVertical_involutive (p : Plane) :
    reflectVertical (reflectVertical p) = p := by
  ext i
  fin_cases i <;>
    simp [reflectVertical, verticalReflection,
      LinearIsometryEquiv.piLpCongrRight_apply]

private theorem reflectVertical_axisPoint (a : ℝ) :
    reflectVertical (axisPoint a) = axisPoint (-a) := by
  ext i
  fin_cases i <;>
    simp [reflectVertical, verticalReflection, axisPoint,
      LinearIsometryEquiv.piLpCongrRight_apply]

theorem _root_.P2M_Sol_c95f041545d94017a7a8d56cd591b8ca.solution (cfg : GeneralizedConfig) :
    reflectVertical '' frontier cfg.K = frontier cfg.K ∧
      (fun q : Plane => -q) '' frontier cfg.K = frontier cfg.K := by
  obtain ⟨E⟩ := axisEndpointData_exists cfg
  have hcenter := normalized_axis_center_eq_zero cfg E
  obtain ⟨T, hT, _hfixed, _hforward, hbackward, _hcharts⟩ :=
    normalized_boundary_global_analytic_dynamics cfg E
  have hlocal := centered_reflectVertical_eventually cfg E hcenter T hT hbackward
  have hreverse := normalized_boundary_reversing_symmetry cfg T hT
  have hinverse (q : frontier cfg.K) (hq : reflectVertical q.1 ∈ frontier cfg.K) :
      (T.symm ⟨reflectVertical q.1, hq⟩).1 = reflectVertical (T q).1 := by
    have hq2 : reflectVertical (reflectVertical q.1) ∈ frontier cfg.K := by
      rw [reflectVertical_involutive]
      exact q.2
    have h := hreverse ⟨reflectVertical q.1, hq⟩ hq2
    have hqeq : (⟨reflectVertical (reflectVertical q.1), hq2⟩ : frontier cfg.K) = q :=
      Subtype.ext (reflectVertical_involutive q.1)
    rw [hqeq] at h
    have hh := congrArg reflectVertical h
    simpa only [reflectVertical_involutive] using hh.symm
  have hmap : MapsTo reflectVertical (frontier cfg.K) (frontier cfg.K) := by
    intro q hq
    by_cases hleft : q = E.left
    · have hright : E.right ∈ frontier cfg.K := by
        have h : E.right ∈ ({E.left, E.right} : Set Plane) := by simp
        rw [← E.frontier_axis] at h
        exact h.1
      have hreflect : reflectVertical E.left = E.right := by
        rw [E.left_eq, E.right_eq, hcenter, reflectVertical_axisPoint]
        congr 1
        ring
      rwa [hleft, hreflect]
    · exact image_mem_of_attracting_orbit T.symm T.symm reflectVertical
        hinverse hlocal ⟨q, hq⟩ (hbackward ⟨q, hq⟩ hleft)
  have hvertical : reflectVertical '' frontier cfg.K = frontier cfg.K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact hmap hq
    · intro q hq
      exact ⟨reflectVertical q, hmap hq, reflectVertical_involutive q⟩
  refine ⟨hvertical, ?_⟩
  have hneg : (fun q : Plane => -q) = reflectVertical ∘ reflectHorizontal := by
    funext q
    ext i
    fin_cases i <;>
      simp [Function.comp_apply, reflectVertical, verticalReflection, reflectHorizontal,
        LinearIsometryEquiv.piLpCongrRight_apply]
  rw [hneg]
  change (fun q : Plane => reflectVertical (reflectHorizontal q)) '' frontier cfg.K =
    frontier cfg.K
  rw [← Set.image_image reflectVertical reflectHorizontal,
    normalized_frontier_horizontal_symmetry cfg, hvertical]

