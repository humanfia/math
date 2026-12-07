import Submission.P2M.Context_9cee24e82bb84f17b11500b05b3634bd
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_fderiv_axis
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_isOpen_analytic
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Mathlib.Tactic
                                                                        
                                                                
                                                                   
                                                                               
                                                                            
                                                         
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set

private theorem axisPoint_norm_sub (x o : ℝ) :
    ‖axisPoint x - axisPoint o‖ = |x - o| := (endpointFlip_axis_formulas x o).1

private theorem endpointFlip_axis_of_lt {x o : ℝ} (h : x < o) :
    endpointFlip (axisPoint o) (axisPoint x) = axisPoint (x + 1) :=
  (endpointFlip_axis_formulas x o).2.1 h

private theorem endpointFlip_axis_of_gt {x o : ℝ} (h : o < x) :
    endpointFlip (axisPoint o) (axisPoint x) = axisPoint (x - 1) :=
  (endpointFlip_axis_formulas x o).2.2 h

private theorem complexEndpointFlip_analyticAt (O p : Plane)
    (hp : p ∈ flipDomain O) :
    AnalyticAt ℂ (complexEndpointFlip O) (complexifyPoint p) :=
  (complexEndpointFlip_isOpen_analytic O).2 _
    (complexEndpointFlip_real_compatibility hp).1

private theorem complexEndpointFlip_real (O p : Plane)
    (hp : p ∈ flipDomain O) :
    complexEndpointFlip O (complexifyPoint p) = complexifyPoint (endpointFlip O p) :=
  (complexEndpointFlip_real_compatibility hp).2

private theorem complexEndpointFlip_fderiv_vertical_axis (o x : ℝ)
    (hp : axisPoint x ∈ flipDomain (axisPoint o)) :
    fderiv ℂ (complexEndpointFlip (axisPoint o))
        (complexifyPoint (axisPoint x)) (0, 1) =
      (0, ((-(1 - ‖axisPoint x - axisPoint o‖) /
        ‖axisPoint x - axisPoint o‖ : ℝ) : ℂ)) := by
  simpa using complexEndpointFlip_fderiv_axis o x hp (0, 1)

private theorem endpoint_flip_pair (cfg : GeneralizedConfig)
    (E : AxisEndpointData cfg) :
    endpointFlip (axisPoint cfg.b) E.left = E.right ∧
      endpointFlip (axisPoint (-cfg.b)) E.right = E.left := by
  have hc : -(1 / 2 - cfg.b) < E.center ∧
      E.center < 1 / 2 - cfg.b := by
    simpa only [abs_lt] using E.center_bound
  have hleft : E.center - 1 / 2 < cfg.b := by
    linarith [hc.2, cfg.b_pos]
  have hright : -cfg.b < E.center + 1 / 2 := by
    linarith [hc.1, cfg.b_pos]
  constructor
  · rw [E.left_eq, E.right_eq, endpointFlip_axis_of_lt hleft]
    congr 1
    ring
  · rw [E.left_eq, E.right_eq, endpointFlip_axis_of_gt hright]
    congr 1
    ring

private theorem complexTdyn_fderiv_vertical_left
    (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    fderiv ℂ (complexTdyn cfg.b) (complexifyPoint E.left) (0, 1) =
      (0, (E.leftNormalMultiplier : ℂ)) := by
  have hc : -(1 / 2 - cfg.b) < E.center ∧
      E.center < 1 / 2 - cfg.b := by
    simpa only [abs_lt] using E.center_bound
  have hpair := endpoint_flip_pair cfg E
  have hrightMem : E.right ∈ flipDomain (axisPoint (-cfg.b)) := by
    simpa [hpair.1] using E.left_in_dynDomain.2
  have hmid : complexEndpointFlip (axisPoint cfg.b)
      (complexifyPoint E.left) = complexifyPoint E.right := by
    rw [complexEndpointFlip_real _ _ E.left_in_dynDomain.1, hpair.1]
  have hinner := (complexEndpointFlip_analyticAt
    (axisPoint cfg.b) E.left E.left_in_dynDomain.1).differentiableAt.hasFDerivAt
  have houter := (complexEndpointFlip_analyticAt
    (axisPoint (-cfg.b)) E.right hrightMem).differentiableAt.hasFDerivAt
  rw [← hmid] at houter
  have hcomp := houter.comp (complexifyPoint E.left) hinner
  have hcompDeriv : fderiv ℂ (complexTdyn cfg.b)
      (complexifyPoint E.left) =
        (fderiv ℂ (complexEndpointFlip (axisPoint (-cfg.b)))
          (complexEndpointFlip (axisPoint cfg.b) (complexifyPoint E.left))).comp
          (fderiv ℂ (complexEndpointFlip (axisPoint cfg.b))
            (complexifyPoint E.left)) := by
    unfold complexTdyn
    exact hcomp.fderiv
  have hleftAxis : E.left = axisPoint (E.center - 1 / 2) := E.left_eq
  have hrightAxis : E.right = axisPoint (E.center + 1 / 2) := E.right_eq
  have hdInner := complexEndpointFlip_fderiv_vertical_axis cfg.b
    (E.center - 1 / 2) (by simpa [hleftAxis] using E.left_in_dynDomain.1)
  have hdOuter := complexEndpointFlip_fderiv_vertical_axis (-cfg.b)
    (E.center + 1 / 2) (by simpa [hrightAxis] using hrightMem)
  have hdInnerE :
      fderiv ℂ (complexEndpointFlip (axisPoint cfg.b))
          (complexifyPoint E.left) (0, 1) =
        (0, ((-(1 - ‖E.left - axisPoint cfg.b‖) /
          ‖E.left - axisPoint cfg.b‖ : ℝ) : ℂ)) := by
    simpa only [hleftAxis] using hdInner
  have hdOuterE :
      fderiv ℂ (complexEndpointFlip (axisPoint (-cfg.b)))
          (complexifyPoint E.right) (0, 1) =
        (0, ((-(1 - ‖E.right - axisPoint (-cfg.b)‖) /
          ‖E.right - axisPoint (-cfg.b)‖ : ℝ) : ℂ)) := by
    simpa only [hrightAxis] using hdOuter
  have hdistLeft : ‖E.left - axisPoint cfg.b‖ =
      1 / 2 + cfg.b - E.center := by
    rw [hleftAxis, axisPoint_norm_sub]
    have hneg : E.center - 1 / 2 - cfg.b < 0 := by
      linarith [hc.2, cfg.b_pos]
    rw [abs_of_neg hneg]
    ring
  have hdistRight : ‖E.right - axisPoint (-cfg.b)‖ =
      1 / 2 + cfg.b + E.center := by
    rw [hrightAxis, axisPoint_norm_sub]
    have hpos : 0 < E.center + 1 / 2 - -cfg.b := by
      linarith [hc.1, cfg.b_pos]
    rw [abs_of_pos hpos]
    ring
  have hdenLeft : 0 < 1 / 2 + cfg.b - E.center := by
    linarith [hc.2, cfg.b_pos]
  have hdenRight : 0 < 1 / 2 + cfg.b + E.center := by
    linarith [hc.1, cfg.b_pos]
  have hscalar :
      (-(1 - ‖E.left - axisPoint cfg.b‖) /
          ‖E.left - axisPoint cfg.b‖) *
        (-(1 - ‖E.right - axisPoint (-cfg.b)‖) /
          ‖E.right - axisPoint (-cfg.b)‖) =
        E.leftNormalMultiplier := by
    rw [hdistLeft, hdistRight, E.leftMultiplier_eq]
    field_simp [hdenLeft.ne', hdenRight.ne']
    ring
  rw [hcompDeriv, ContinuousLinearMap.comp_apply]
  rw [hdInnerE]
  have hsmul : (0, ((-(1 - ‖E.left - axisPoint cfg.b‖) /
      ‖E.left - axisPoint cfg.b‖ : ℝ) : ℂ)) =
      ((-(1 - ‖E.left - axisPoint cfg.b‖) /
        ‖E.left - axisPoint cfg.b‖ : ℝ) : ℂ) •
        ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [hsmul, map_smul, hmid, hdOuterE]
  apply Prod.ext
  · simp
  · simp
    have hscalar' :
        (‖E.left - axisPoint cfg.b‖ - 1) /
            ‖E.left - axisPoint cfg.b‖ *
          ((‖E.right - axisPoint (-cfg.b)‖ - 1) /
            ‖E.right - axisPoint (-cfg.b)‖) =
          E.leftNormalMultiplier := by
      simpa only [neg_sub] using hscalar
    exact_mod_cast hscalar'

private theorem complexTdynInv_fderiv_vertical_right
    (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    fderiv ℂ (complexTdynInv cfg.b) (complexifyPoint E.right) (0, 1) =
      (0, (E.leftNormalMultiplier : ℂ)) := by
  have hc : -(1 / 2 - cfg.b) < E.center ∧
      E.center < 1 / 2 - cfg.b := by
    simpa only [abs_lt] using E.center_bound
  have hpair := endpoint_flip_pair cfg E
  have hrightMem : E.right ∈ flipDomain (axisPoint (-cfg.b)) := by
    simpa [hpair.1] using E.left_in_dynDomain.2
  have hmid : complexEndpointFlip (axisPoint (-cfg.b))
      (complexifyPoint E.right) = complexifyPoint E.left := by
    rw [complexEndpointFlip_real _ _ hrightMem, hpair.2]
  have hinner := (complexEndpointFlip_analyticAt
    (axisPoint (-cfg.b)) E.right hrightMem).differentiableAt.hasFDerivAt
  have houter := (complexEndpointFlip_analyticAt
    (axisPoint cfg.b) E.left E.left_in_dynDomain.1).differentiableAt.hasFDerivAt
  rw [← hmid] at houter
  have hcomp := houter.comp (complexifyPoint E.right) hinner
  have hcompDeriv : fderiv ℂ (complexTdynInv cfg.b)
      (complexifyPoint E.right) =
        (fderiv ℂ (complexEndpointFlip (axisPoint cfg.b))
          (complexEndpointFlip (axisPoint (-cfg.b)) (complexifyPoint E.right))).comp
          (fderiv ℂ (complexEndpointFlip (axisPoint (-cfg.b)))
            (complexifyPoint E.right)) := by
    unfold complexTdynInv complexTdyn
    simp only [neg_neg]
    exact hcomp.fderiv
  have hleftAxis : E.left = axisPoint (E.center - 1 / 2) := E.left_eq
  have hrightAxis : E.right = axisPoint (E.center + 1 / 2) := E.right_eq
  have hdInner := complexEndpointFlip_fderiv_vertical_axis (-cfg.b)
    (E.center + 1 / 2) (by simpa [hrightAxis] using hrightMem)
  have hdOuter := complexEndpointFlip_fderiv_vertical_axis cfg.b
    (E.center - 1 / 2) (by simpa [hleftAxis] using E.left_in_dynDomain.1)
  have hdInnerE :
      fderiv ℂ (complexEndpointFlip (axisPoint (-cfg.b)))
          (complexifyPoint E.right) (0, 1) =
        (0, ((-(1 - ‖E.right - axisPoint (-cfg.b)‖) /
          ‖E.right - axisPoint (-cfg.b)‖ : ℝ) : ℂ)) := by
    simpa only [hrightAxis] using hdInner
  have hdOuterE :
      fderiv ℂ (complexEndpointFlip (axisPoint cfg.b))
          (complexifyPoint E.left) (0, 1) =
        (0, ((-(1 - ‖E.left - axisPoint cfg.b‖) /
          ‖E.left - axisPoint cfg.b‖ : ℝ) : ℂ)) := by
    simpa only [hleftAxis] using hdOuter
  have hdistLeft : ‖E.left - axisPoint cfg.b‖ =
      1 / 2 + cfg.b - E.center := by
    rw [hleftAxis, axisPoint_norm_sub]
    have hneg : E.center - 1 / 2 - cfg.b < 0 := by
      linarith [hc.2, cfg.b_pos]
    rw [abs_of_neg hneg]
    ring
  have hdistRight : ‖E.right - axisPoint (-cfg.b)‖ =
      1 / 2 + cfg.b + E.center := by
    rw [hrightAxis, axisPoint_norm_sub]
    have hpos : 0 < E.center + 1 / 2 - -cfg.b := by
      linarith [hc.1, cfg.b_pos]
    rw [abs_of_pos hpos]
    ring
  have hdenLeft : 0 < 1 / 2 + cfg.b - E.center := by
    linarith [hc.2, cfg.b_pos]
  have hdenRight : 0 < 1 / 2 + cfg.b + E.center := by
    linarith [hc.1, cfg.b_pos]
  have hscalar :
      (-(1 - ‖E.right - axisPoint (-cfg.b)‖) /
          ‖E.right - axisPoint (-cfg.b)‖) *
        (-(1 - ‖E.left - axisPoint cfg.b‖) /
          ‖E.left - axisPoint cfg.b‖) =
        E.leftNormalMultiplier := by
    rw [hdistLeft, hdistRight, E.leftMultiplier_eq]
    field_simp [hdenLeft.ne', hdenRight.ne']
    ring
  rw [hcompDeriv, ContinuousLinearMap.comp_apply, hdInnerE]
  have hsmul : (0, ((-(1 - ‖E.right - axisPoint (-cfg.b)‖) /
      ‖E.right - axisPoint (-cfg.b)‖ : ℝ) : ℂ)) =
      ((-(1 - ‖E.right - axisPoint (-cfg.b)‖) /
        ‖E.right - axisPoint (-cfg.b)‖ : ℝ) : ℂ) •
        ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [hsmul, map_smul, hmid, hdOuterE]
  apply Prod.ext
  · simp
  · simp
    have hscalar' :
        (‖E.right - axisPoint (-cfg.b)‖ - 1) /
            ‖E.right - axisPoint (-cfg.b)‖ *
          ((‖E.left - axisPoint cfg.b‖ - 1) /
            ‖E.left - axisPoint cfg.b‖) =
          E.leftNormalMultiplier := by
      simpa only [neg_sub] using hscalar
    exact_mod_cast hscalar'

theorem _root_.P2M_Sol_3dc9005d5d844061987c057bb77edb8f.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    fderiv ℂ (complexTdyn cfg.b) (complexifyPoint E.left) (0, 1) =
      (0, (E.leftNormalMultiplier : ℂ)) ∧
    fderiv ℂ (complexTdynInv cfg.b) (complexifyPoint E.right) (0, 1) =
      (0, (E.leftNormalMultiplier : ℂ)) :=
  ⟨complexTdyn_fderiv_vertical_left cfg E, complexTdynInv_fderiv_vertical_right cfg E⟩

