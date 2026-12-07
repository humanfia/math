import Submission.P2M.Context_c01b75f5a5cc4e7c9dbeaccd9875e1f6
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic
                                                          
                                                  
                                                
                                                         
                     

open Geometry.Equichordal Metric Set

private theorem direction_square (w : ℂ) (hw : ‖w‖ < 1) :
    fanDirectionFunction w ^ 2 * (1 + w ^ 2) = 1 := by
  have hx : 1 + w ^ 2 ≠ 0 := by
    intro h
    have hw2 : w ^ 2 = -1 := by linear_combination h
    have hn := congrArg norm hw2
    simp only [norm_pow, norm_neg, norm_one] at hn
    nlinarith [norm_nonneg w]
  unfold fanDirectionFunction
  rw [Complex.cpow_eq_pow]
  rw [← Complex.cpow_mul_nat (1 + w ^ 2) (-(1 : ℂ) / 2) 2]
  norm_num
  rw [Complex.cpow_neg_one]
  exact inv_mul_cancel₀ hx

private theorem direction_analytic :
    AnalyticOnNhd ℂ fanDirectionFunction (ball 0 1) := by
  unfold fanDirectionFunction
  apply AnalyticOnNhd.cpow
    (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)) analyticOnNhd_const
  intro w hw
  apply Complex.mem_slitPlane_of_norm_lt_one
  change ‖w ^ 2‖ < 1
  have hw' : ‖w‖ < 1 := by simpa using hw
  rw [norm_pow]
  nlinarith [norm_nonneg w]

theorem _root_.P2M_Sol_b3d53e60042e4559899fde4aba4ee319.solution :
    AnalyticOnNhd ℂ fanDirectionFunction (ball 0 1) ∧
    fanDirectionFunction 0 = 1 ∧
    HasDerivAt fanDirectionFunction 0 0 ∧
    (∀ w : ℂ, fanDirectionFunction (-w) = fanDirectionFunction w) ∧
    ∀ w : ℂ, ‖w‖ < 1 →
      fanDirectionFunction w ^ 2 * (1 + w ^ 2) = 1 := by
  refine ⟨direction_analytic, by simp [fanDirectionFunction], ?_, ?_, direction_square⟩
  · have ha := direction_analytic 0 (by simp : (0 : ℂ) ∈ ball 0 1)
    have heven : (fun w : ℂ => fanDirectionFunction (-w)) = fanDirectionFunction := by
      funext w
      simp [fanDirectionFunction]
    have hd := ha.differentiableAt.hasDerivAt
    have hd' : HasDerivAt fanDirectionFunction (deriv fanDirectionFunction 0)
        (-(0 : ℂ)) := by simpa using hd
    have hc := hd'.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    rw [show (fanDirectionFunction ∘ fun x : ℂ => -x) =
      fanDirectionFunction from heven] at hc
    have hz : deriv fanDirectionFunction 0 = 0 := by
      have hh := hc.unique hd
      linear_combination -hh / 2
    simpa only [hz] using hd
  · intro w
    simp [fanDirectionFunction]

