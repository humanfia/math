import Submission.P2M.Context_7f09165fa5234b89b28992b18f99ee8a
import Submission.Definitions.Def_Geometry_Equichordal_EndpointPlaques
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_real_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_reflection
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_axis_fixed
import Submission.Theorems.Thm_Geometry_Equichordal_complexTdyn_endpoint_normal_derivatives
import Submission.Theorems.Thm_Geometry_Equichordal_local_invariant_circle_strong_leaf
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

 theorem _root_.P2M_Sol_0ba2ba9d964a4f30a93216ff5abd574e.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    Nonempty (EndpointStrongPlaques cfg E) := by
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
  have hback (p : Plane) (hp : p ∈ frontier cfg.K) :
      p ∈ dynDomain (-cfg.b) ∧ tdynFormula (-cfg.b) p ∈ frontier cfg.K := by
    simpa only [dynDomain, tdynFormula, neg_neg, Set.mem_setOf_eq] using
      And.intro (And.intro (hbl hp).1 (hbf (hbl hp).2).1) (hbf (hbl hp).2).2
  have hc := abs_lt.mp E.center_bound
  have hneg : -cfg.b ≤ cfg.b := by linarith [cfg.b_pos]
  have hleftCoord : complexifyPoint E.left = (((E.center - 1/2 : ℝ) : ℂ), 0) := by
    simp [E.left_eq, complexifyPoint, axisPoint]
  have hrightCoord : complexifyPoint E.right = (((E.center + 1/2 : ℝ) : ℂ), 0) := by
    simp [E.right_eq, complexifyPoint, axisPoint]
  have hfixL : ∀ᶠ x : ℝ in 𝓝 (E.center-1/2),
      complexTdyn cfg.b ((x : ℂ), 0) = ((x : ℂ), 0) := by
    have hi : E.center-1/2 ∈ Ioo (cfg.b-1) (-cfg.b) := by
      constructor <;> linarith [hc.1, hc.2]
    filter_upwards [isOpen_Ioo.mem_nhds hi] with x hx
    apply (complexTdyn_axis_fixed cfg.b x (Or.inl ?_)).2
    simpa only [max_eq_left hneg, min_eq_right hneg] using hx
  have hfixR : ∀ᶠ x : ℝ in 𝓝 (E.center+1/2),
      complexTdyn (-cfg.b) ((x : ℂ), 0) = ((x : ℂ), 0) := by
    have hi : E.center+1/2 ∈ Ioo cfg.b (1-cfg.b) := by
      constructor <;> linarith [hc.1, hc.2]
    filter_upwards [isOpen_Ioo.mem_nhds hi] with x hx
    apply (complexTdyn_axis_fixed (-cfg.b) x (Or.inr ?_)).2
    simpa only [neg_neg, max_eq_right hneg, min_eq_left hneg, sub_eq_add_neg] using hx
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
  have haxisR : frontier cfg.K ∩ Metric.ball (axisPoint (E.center+1/2)) (1/2) ∩
      {q : Plane | q 1 = 0} = {axisPoint (E.center+1/2)} := by
    rw [← E.right_eq]
    ext q
    constructor
    · rintro ⟨⟨hq, hball⟩, haxis⟩
      have hq' : q ∈ ({E.left, E.right} : Set Plane) := by
        rw [← E.frontier_axis]
        exact ⟨hq, haxis⟩
      rcases hq' with hq' | hq'
      · have heq : q = E.left := hq'
        subst q
        have hbad : (1 : ℝ) < 1/2 := by
          simpa [Metric.mem_ball, hd] using hball
        norm_num at hbad
      · exact hq'
    · rintro rfl
      exact ⟨⟨hR, Metric.mem_ball_self (by norm_num)⟩, by simp [E.right_eq, axisPoint]⟩
  have hcircle : Nonempty (frontier cfg.K ≃ₜ Circle) :=
    ⟨cfg.frontierEquiv.symm.trans planeSphereCircleHomeomorph⟩
  have hder := complexTdyn_endpoint_normal_derivatives cfg E
  have hnormalL : ‖fderiv ℂ (complexTdyn cfg.b)
      (((E.center-1/2 : ℝ) : ℂ), 0) (0, 1)‖ < 1 := by
    rw [← hleftCoord, hder.1]
    simpa [Prod.norm_def, abs_of_pos E.leftMultiplier_contracts.1] using E.leftMultiplier_contracts.2
  have hnormalR : ‖fderiv ℂ (complexTdyn (-cfg.b))
      (((E.center+1/2 : ℝ) : ℂ), 0) (0, 1)‖ < 1 := by
    change ‖fderiv ℂ (complexTdynInv cfg.b) _ _‖ < 1
    rw [← hrightCoord, hder.2]
    simpa [Prod.norm_def, abs_of_pos E.leftMultiplier_contracts.1] using E.leftMultiplier_contracts.2
  obtain ⟨DS, hTS, hIS, _hTubeS, RS, hGS⟩ :=
    local_invariant_circle_strong_leaf (complexTdyn cfg.b) (E.center-1/2) (1/2)
      (by norm_num) (frontier cfg.K) isClosed_frontier hcircle
      (E.left_eq ▸ hL)
      (hleftCoord ▸ (complexTdyn_real_analytic cfg.b E.left (hfwd E.left hL).1).2)
      hfixL (complexTdyn_reflection cfg.b) hnormalL
      (fun q hq _ ↦ ⟨tdynFormula cfg.b q, (hfwd q hq).2,
        (complexTdyn_real_analytic cfg.b q (hfwd q hq).1).1⟩) haxisL
  obtain ⟨DU, hTU, hIU, _hTubeU, RU, hGU⟩ :=
    local_invariant_circle_strong_leaf (complexTdyn (-cfg.b)) (E.center+1/2) (1/2)
      (by norm_num) (frontier cfg.K) isClosed_frontier hcircle
      (E.right_eq ▸ hR)
      (hrightCoord ▸ (complexTdyn_real_analytic (-cfg.b) E.right (hback E.right hR).1).2)
      hfixR (complexTdyn_reflection (-cfg.b)) hnormalR
      (fun q hq _ ↦ ⟨tdynFormula (-cfg.b) q, (hback q hq).2,
        (complexTdyn_real_analytic (-cfg.b) q (hback q hq).1).1⟩) haxisR
  refine ⟨{
    stableData := DS
    stableRetraction := RS
    unstableData := DU
    unstableRetraction := RU
    leftCoordinate := (E.center-1/2 : ℝ)
    rightCoordinate := (E.center+1/2 : ℝ)
    leftCoordinate_eq := hleftCoord
    rightCoordinate_eq := hrightCoord
    leftCoordinate_real := rfl
    rightCoordinate_real := rfl
    leftCoordinate_inner := by simp [hIS]
    rightCoordinate_inner := by simp [hIU]
    left_in_horn := ?_
    right_in_horn := ?_
    stable_real_equation := ?_
    unstable_real_equation := ?_
    stableBoundaryGerm := E.left_eq.symm ▸ hGS
    unstableBoundaryGerm := E.right_eq.symm ▸ hGU }⟩
  · rw [hleftCoord]
    exact RS.inner_axis_subset _ (by simp [hIS])
  · rw [hrightCoord]
    exact RU.inner_axis_subset _ (by simp [hIU])
  · intro p hp _
    rw [hTS]
    exact (complexTdyn_real_analytic cfg.b p (hfwd p hp).1).1
  · intro p hp _
    rw [hTU]
    simpa only [tdynFormula, neg_neg] using
      (complexTdyn_real_analytic (-cfg.b) p (hback p hp).1).1

