import Submission.P2M.Context_3d1deb720dcf4083af733888f5547816
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Mathlib.Tactic
                                                                
                                                                               
                                                                   
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set

private theorem axis_domain (x b : ℝ) (hx : |x-b| < 1) (hne : x ≠ b) :
    axisPoint x ∈ flipDomain (axisPoint b) := by
  change 0 < ‖axisPoint x - axisPoint b‖ ∧ ‖axisPoint x - axisPoint b‖ < 1
  rw [(endpointFlip_axis_formulas x b).1]
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr hne), hx⟩

 theorem _root_.P2M_Sol_d61ee011230e4a29a034910b9c4ad12f.solution (b x : ℝ)
    (hx : x ∈ Ioo (max b (-b) - 1) (min b (-b)) ∪
      Ioo (max b (-b)) (1 + min b (-b))) :
    axisPoint x ∈ dynDomain b ∧
      complexTdyn b ((x : ℂ), 0) = ((x : ℂ), 0) := by
  have hbmax : b ≤ max b (-b) := le_max_left _ _
  have hnbmax : -b ≤ max b (-b) := le_max_right _ _
  have hminb : min b (-b) ≤ b := min_le_left _ _
  have hminnb : min b (-b) ≤ -b := min_le_right _ _
  have hdata : axisPoint x ∈ dynDomain b ∧ tdynFormula b (axisPoint x) = axisPoint x := by
    rcases hx with hx | hx
    · have hxb : x < b := hx.2.trans_le hminb
      have hn : -b < x + 1 := by linarith [hx.1]
      have hfirst := (endpointFlip_axis_formulas x b).2.1 hxb
      have hsecond := (endpointFlip_axis_formulas (x+1) (-b)).2.2 hn
      constructor
      · constructor
        · apply axis_domain x b (abs_lt.mpr ?_) hxb.ne
          constructor <;> linarith [hx.1]
        · rw [hfirst]
          apply axis_domain (x+1) (-b) (abs_lt.mpr ?_) hn.ne'
          constructor <;> linarith [hx.2]
      · rw [tdynFormula, hfirst, hsecond]
        congr 1
        ring
    · have hxb : b < x := hbmax.trans_lt hx.1
      have hn : x - 1 < -b := by linarith [hx.2]
      have hfirst := (endpointFlip_axis_formulas x b).2.2 hxb
      have hsecond := (endpointFlip_axis_formulas (x-1) (-b)).2.1 hn
      constructor
      · constructor
        · apply axis_domain x b (abs_lt.mpr ?_) hxb.ne'
          constructor <;> linarith [hx.2]
        · rw [hfirst]
          apply axis_domain (x-1) (-b) (abs_lt.mpr ?_) hn.ne
          constructor <;> linarith [hx.1]
      · rw [tdynFormula, hfirst, hsecond]
        congr 1
        ring
  refine ⟨hdata.1, ?_⟩
  have h₁ := (complexEndpointFlip_real_compatibility hdata.1.1).2
  have h₂ := (complexEndpointFlip_real_compatibility hdata.1.2).2
  have hh : complexTdyn b (complexifyPoint (axisPoint x)) =
      complexifyPoint (axisPoint x) := by
    rw [complexTdyn, h₁, h₂]
    change complexifyPoint (tdynFormula b (axisPoint x)) = _
    rw [hdata.2]
  simpa [complexifyPoint, axisPoint] using hh

