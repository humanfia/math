import Submission.P2M.Context_fe3cf57667784f4a8a47be1610f3eb60
import Submission.Definitions.Def_Geometry_Equichordal_FanComposition
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_analytic_derivative
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic
                                                          
                                                                           
                                                                       
                                                
                     

open Geometry.Equichordal Metric Set Topology Filter

theorem _root_.P2M_Sol_84a853aeb79445ee97b890fdc74129a8.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) (w : List Bool) (k : ℤ) :
    fanWordMap (b : ℂ) w (fanHalfCenter k, 0) =
      (fanHalfCenter (fanWordIndex k w), 0) ∧
    AnalyticAt ℂ (fanWordMap (b : ℂ) w) (fanHalfCenter k, 0) ∧
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      ∀ p ∈ ball (fanHalfCenter k, (0 : ℂ)) r,
      ∀ q ∈ ball (fanHalfCenter k, (0 : ℂ)) r,
        ‖fanWordMap (b : ℂ) w p - fanWordMap (b : ℂ) w q‖ ≤ L * ‖p - q‖ := by
  have hbase : ∀ w : List Bool,
      fanWordMap (b : ℂ) w (fanHalfCenter k, 0) =
        (fanHalfCenter (fanWordIndex k w), 0) ∧
      AnalyticAt ℂ (fanWordMap (b : ℂ) w) (fanHalfCenter k, 0) := by
    intro w
    induction w with
    | nil => exact ⟨rfl, analyticAt_id⟩
    | cons s w ih =>
      have hcenter := fan_half_integer_center_bounds b hb hb1 (fanWordIndex k w)
      have hnonzero : fanHalfCenter (fanWordIndex k w) + (b : ℂ) ≠ 0 := by
        exact norm_pos_iff.mp ((sub_pos.mpr hb1).trans_le hcenter.2.2.2.1)
      obtain ⟨hdom, hvalue, _⟩ := (fanPredecessor_analytic_derivative (b : ℂ) s).2.2
        (fanHalfCenter (fanWordIndex k w)) hnonzero
      constructor
      · simp only [fanWordMap, Function.comp_apply, ih.1, hvalue, fanWordIndex]
        rw [hcenter.2.2.2.2.2 s]
      · exact ((fanPredecessor_analytic_derivative (b : ℂ) s).2.1 _
          (ih.1.symm ▸ hdom)).comp ih.2
  obtain ⟨hvalue, han⟩ := hbase w
  obtain ⟨K, U, hU, hK⟩ := han.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨hvalue, han, r, (K : ℝ) + 1, hr, by positivity, ?_⟩
  intro p hp q hq
  exact (lipschitzOnWith_iff_norm_sub_le.mp hK (hball hp) (hball hq)).trans
    (by nlinarith [norm_nonneg (p - q)])

