import Submission.P2M.Context_919bf8e3c57e41ea82377d166b05dfe7
import Submission.Definitions.Def_Geometry_Equichordal_EndpointPlaques
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_real_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_reflection
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_axis_fixed
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_endpoint_normal_derivatives
import Submission.Theorems.Thm_Geometry_Equichordal_local_invariant_circle_eq_local_basin
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Mathlib.Tactic
                                                           
                                                                  
                                                               
                                                               
                                                                                
                                                                              
                                                              
                                                                   
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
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

theorem _root_.P2M_Sol_910f4e6b2fcb4cf5b14dad258df6a18b.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    ∀ᶠ q in 𝓝 E.left, q ∈ frontier cfg.K ↔
      Tendsto (fun n : ℕ => ((complexTdyn cfg.b)^[n]) (complexifyPoint q))
        atTop (𝓝 (complexifyPoint E.left)) := by
  have hL : E.left ∈ frontier cfg.K := by
    have h : E.left ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hR : E.right ∈ frontier cfg.K := by
    have h : E.right ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hd : dist E.left E.right = 1 := by
    rw [dist_eq_norm, E.left_eq, E.right_eq,
      (endpointFlip_axis_formulas (E.center-1/2) (E.center+1/2)).1]
    rw [show E.center - 1/2 - (E.center+1/2) = -1 by ring]
    norm_num
  have hbf {p : Plane} (hp : p ∈ frontier cfg.K) :=
    endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hp
  have hbl {p : Plane} (hp : p ∈ frontier cfg.K) :=
    endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_left hp
  have hfwd (p : Plane) (hp : p ∈ frontier cfg.K) :
      p ∈ dynDomain cfg.b ∧ tdynFormula cfg.b p ∈ frontier cfg.K := by
    exact ⟨⟨(hbf hp).1, (hbl (hbf hp).2).1⟩, (hbl (hbf hp).2).2⟩
  have hc := abs_lt.mp E.center_bound
  have hneg : -cfg.b ≤ cfg.b := by linarith [cfg.b_pos]
  have hleftCoord : complexifyPoint E.left = (((E.center - 1/2 : ℝ) : ℂ), 0) := by
    simp [E.left_eq, complexifyPoint, axisPoint]
  have hfixL : ∀ᶠ x : ℝ in 𝓝 (E.center-1/2),
      complexTdyn cfg.b ((x : ℂ), 0) = ((x : ℂ), 0) := by
    have hi : E.center-1/2 ∈ Ioo (cfg.b-1) (-cfg.b) := by
      constructor <;> linarith [hc.1, hc.2]
    filter_upwards [isOpen_Ioo.mem_nhds hi] with x hx
    apply (complexTdyn_axis_fixed cfg.b x (Or.inl ?_)).2
    simpa only [max_eq_left hneg, min_eq_right hneg] using hx
  have haxisL : frontier cfg.K ∩ Metric.ball (axisPoint (E.center-1/2)) (1/2) ∩
      {q : Plane | q 1 = 0} = {axisPoint (E.center-1/2)} := by
    rw [← E.left_eq]
    ext q
    constructor
    · rintro ⟨⟨hq, hball⟩, haxis⟩
      have hq' : q ∈ ({E.left, E.right} : Set Plane) := by
        rw [← E.frontier_axis]
        exact ⟨hq, haxis⟩
      rcases hq' with hq' | hq'
      · exact hq'
      · have heq : q = E.right := hq'
        subst q
        have hbad : (1 : ℝ) < 1/2 := by
          simpa [Metric.mem_ball, dist_comm, hd] using hball
        norm_num at hbad
    · rintro rfl
      exact ⟨⟨hL, Metric.mem_ball_self (by norm_num)⟩, by simp [E.left_eq, axisPoint]⟩
  have hcircle : Nonempty (frontier cfg.K ≃ₜ Circle) :=
    ⟨cfg.frontierEquiv.symm.trans planeSphereCircleHomeomorph⟩
  have hder := complexTdyn_endpoint_normal_derivatives cfg E
  have hnormalL : ‖fderiv ℂ (complexTdyn cfg.b)
      (((E.center-1/2 : ℝ) : ℂ), 0) (0, 1)‖ < 1 := by
    rw [← hleftCoord, hder.1]
    simpa [Prod.norm_def, abs_of_pos E.leftMultiplier_contracts.1] using E.leftMultiplier_contracts.2
  have hbasin :=
    local_invariant_circle_eq_local_basin (complexTdyn cfg.b) (E.center-1/2) (1/2)
      (by norm_num) (frontier cfg.K) isClosed_frontier hcircle
      (E.left_eq ▸ hL)
      (hleftCoord ▸ (complexTdyn_real_analytic cfg.b E.left (hfwd E.left hL).1).2)
      hfixL (complexTdyn_reflection cfg.b) hnormalL
      (fun q hq _ ↦ ⟨tdynFormula cfg.b q, (hfwd q hq).2,
        (complexTdyn_real_analytic cfg.b q (hfwd q hq).1).1⟩) haxisL
  simpa only [← E.left_eq, ← hleftCoord] using hbasin

