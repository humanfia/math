import Submission.P2M.Context_c69f9de186cb4441aadbbe0f6b6baadd
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic
                                                               
                                              
                     

open Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_245afacc80334433a6e5ab5ce4ea103a.solution (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (ha : ∀ w : List Bool,
      AnalyticOnNhd ℂ (fanWordCurve b μ φ w) (ball (0 : ℂ) r))
    (n : ℕ) (w : Fin n → Bool) :
    AnalyticOnNhd ℂ (fanHistory b μ φ w) (ball (0 : ℂ) r) := by
  apply AnalyticOnNhd.pi
  intro j
  have hcoord : (fun z ↦ fanHistory b μ φ w z j) = fun z ↦
      semiProjectivePoint b
        (fanWordCurve b μ φ ((List.ofFn w).drop j.val) ((μ : ℂ) ^ j.val * z)).1
        (fanWordCurve b μ φ ((List.ofFn w).drop j.val) ((μ : ℂ) ^ j.val * z)).2 :=
    funext fun z ↦ (fanHistory_coordinates b μ φ n w z).2 j
  rw [hcoord]
  intro z hz
  have hz' : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hz
  have hscaled : ‖(μ : ℂ) ^ j.val * z‖ < r := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
    exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hμ hμ1)).trans_lt hz'
  have H := ha ((List.ofFn w).drop j.val) ((μ : ℂ) ^ j.val * z)
    (by simpa only [mem_ball, dist_zero_right] using hscaled)
  have Hcomp := H.comp (analyticAt_const.mul analyticAt_id)
  have Hfst := analyticAt_fst.comp Hcomp
  have Hsnd := analyticAt_snd.comp Hcomp
  exact Hfst.prod ((Hfst.sub analyticAt_const).mul Hsnd)

