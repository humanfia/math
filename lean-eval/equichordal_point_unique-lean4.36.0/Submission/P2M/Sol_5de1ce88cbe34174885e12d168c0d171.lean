import Submission.P2M.Context_f57a474b8628447bbc143c8e0bf85dcd
import Submission.Theorems.Thm_Geometry_Equichordal_endpointStrongPlaques_exists
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_global_dynamics_of_strong_germ
import Submission.Theorems.Thm_Geometry_Equichordal_regularBoundaryGerm_of_strong
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnalyticChart_of_germ
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnalyticCharts_of_attracting_dynamics
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_analyticOnNhd
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_involution_geometry
import Mathlib.Tactic
                                                                     
                                                                                           
                                                                      
                                                                      
                                                                                      
                                                                   
                                                              
                                                                         
                     

open Geometry.Equichordal LeanEval.Geometry.Equichordal Topology Filter Metric Set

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

theorem _root_.P2M_Sol_5de1ce88cbe34174885e12d168c0d171.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    ∃ T : frontier cfg.K ≃ₜ frontier cfg.K,
      (∀ z, (T z).1 = tdynFormula cfg.b z.1) ∧
      (∀ z, T z = z ↔ z.1 = E.left ∨ z.1 = E.right) ∧
      (∀ z, z.1 ≠ E.right →
        Tendsto (fun n : ℕ ↦ ((T^[n]) z).1) atTop (𝓝 E.left)) ∧
      (∀ z, z.1 ≠ E.left →
        Tendsto (fun n : ℕ ↦ ((T.symm^[n]) z).1) atTop (𝓝 E.right)) ∧
      (∀ z : frontier cfg.K,
        ∃ A : BoundaryAnalyticChart (frontier cfg.K), A.center = z) := by
  let P := Classical.choice (endpointStrongPlaques_exists cfg E)
  obtain ⟨T, hT, hfixed, hforward, hbackward⟩ :=
    normalized_boundary_global_dynamics_of_strong_germ cfg E
      P.stableData P.stableRetraction P.leftCoordinate
      P.stableBoundaryGerm P.stable_real_equation
  have hleft : E.left ∈ frontier cfg.K := by
    have h : E.left ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hright : E.right ∈ frontier cfg.K := by
    have h : E.right ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  let a : frontier cfg.K := ⟨E.left, hleft⟩
  let b : frontier cfg.K := ⟨E.right, hright⟩
  have hcircle : Nonempty (frontier cfg.K ≃ₜ Circle) :=
    ⟨cfg.frontierEquiv.symm.trans planeSphereCircleHomeomorph⟩
  obtain ⟨Ga⟩ := regularBoundaryGerm_of_strong P.stableData P.stableRetraction
    (frontier cfg.K) E.left P.leftCoordinate hleft hcircle P.leftCoordinate_eq
    P.leftCoordinate_real P.leftCoordinate_inner P.stableBoundaryGerm
  obtain ⟨Gb⟩ := regularBoundaryGerm_of_strong P.unstableData P.unstableRetraction
    (frontier cfg.K) E.right P.rightCoordinate hright hcircle P.rightCoordinate_eq
    P.rightCoordinate_real P.rightCoordinate_inner P.unstableBoundaryGerm
  obtain ⟨A, hA⟩ := boundaryAnalyticChart_of_germ (frontier cfg.K) E.left hleft Ga
  obtain ⟨B, hB⟩ := boundaryAnalyticChart_of_germ (frontier cfg.K) E.right hright Gb
  let f : Plane → Plane := tdynFormula cfg.b
  let g : Plane → Plane := fun z ↦ endpointFlip (axisPoint cfg.b)
    (endpointFlip (axisPoint (-cfg.b)) z)
  have hL : ∀ z ∈ frontier cfg.K,
      z ∈ flipDomain (axisPoint (-cfg.b)) ∧
        endpointFlip (axisPoint (-cfg.b)) z ∈ frontier cfg.K :=
    fun z hz ↦ endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_left hz
  have hR : ∀ z ∈ frontier cfg.K,
      z ∈ flipDomain (axisPoint cfg.b) ∧
        endpointFlip (axisPoint cfg.b) z ∈ frontier cfg.K :=
    fun z hz ↦ endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hz
  have hg : ∀ z : frontier cfg.K, (T.symm z).1 = g z.1 := by
    intro z
    let w : frontier cfg.K := ⟨g z.1, (hR _ (hL _ z.2).2).2⟩
    have hTw : T w = z := by
      apply Subtype.ext
      rw [hT]
      change endpointFlip (axisPoint (-cfg.b))
        (endpointFlip (axisPoint cfg.b)
          (endpointFlip (axisPoint cfg.b)
            (endpointFlip (axisPoint (-cfg.b)) z.1))) = z.1
      rw [(endpointFlip_involution_geometry (hR _ (hL _ z.2).2).1).2.2]
      exact (endpointFlip_involution_geometry (hL _ z.2).1).2.2
    have hw : T.symm z = w := by
      apply T.injective
      rw [T.apply_symm_apply, hTw]
    exact congrArg Subtype.val hw
  have hfAnalytic : AnalyticOnNhd ℝ f (frontier cfg.K) := by
    intro z hz
    exact ((endpointFlip_analyticOnNhd (axisPoint (-cfg.b))) _
      (hL _ (hR _ hz).2).1).comp
      ((endpointFlip_analyticOnNhd (axisPoint cfg.b)) z (hR _ hz).1)
  have hgAnalytic : AnalyticOnNhd ℝ g (frontier cfg.K) := by
    intro z hz
    exact ((endpointFlip_analyticOnNhd (axisPoint cfg.b)) _
      (hR _ (hL _ hz).2).1).comp
      ((endpointFlip_analyticOnNhd (axisPoint (-cfg.b))) z (hL _ hz).1)
  have hlimit : ∀ z : frontier cfg.K, z ≠ b →
      Tendsto (fun n : ℕ ↦ (T^[n]) z) atTop (𝓝 a) := by
    intro z hz
    rw [tendsto_subtype_rng]
    exact hforward z (fun h ↦ hz (Subtype.ext h))
  refine ⟨T, hT, hfixed, hforward, hbackward, ?_⟩
  exact boundaryAnalyticCharts_of_attracting_dynamics T f g hT hg
    hfAnalytic hgAnalytic a b A B hA hB hlimit

