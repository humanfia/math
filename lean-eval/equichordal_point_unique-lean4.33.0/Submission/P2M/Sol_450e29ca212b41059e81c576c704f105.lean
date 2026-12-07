import Submission.P2M.Context_c8d2253552b54f938f3f1d73b789724b
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_exists_common_disk
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_characteristic_bound
import Mathlib.Tactic
                                                                   
                                                                          
                     

open Geometry.Equichordal Metric Set Filter Topology

-- The common analytic radius is chosen before the finite signed word.
theorem _root_.P2M_Sol_450e29ca212b41059e81c576c704f105.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hx : (deriv φ 0).1 = 0)
    (R : ℝ) (hR : 0 < R) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ w : List Bool,
        AnalyticOnNhd ℂ (fanWordCurve (b : ℂ) μ φ w) (ball 0 r) ∧
        ∀ z : ℂ, ‖z‖ < r →
          ‖(fanWordCurve (b : ℂ) μ φ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
            C * fanWordCharacteristic b w * ‖z‖ ^ 2 ∧
          ‖(fanWordCurve (b : ℂ) μ φ w z).2‖ ≤
            C * fanWordCharacteristic b w * ‖z‖ := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  obtain ⟨P, Q, A, R₀, hP, hQ, hA, hR₀, hR₀R, hsmall, hwords⟩ :=
    fanWord_exists_common_disk b hb hb1 0 φ R hR hφ hφ0 hx
  have hfamily : ∀ (w : List Bool) (z : ℂ), ‖z‖ < R₀ →
      ‖(fanWordCurve (b : ℂ) μ φ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
        (4 * P) * ‖z‖ ^ 2 ∧
      ‖(fanWordCurve (b : ℂ) μ φ w z).2‖ ≤ (2 * Q) * ‖z‖ := by
    intro w z hz
    have hs : ‖z‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg z]
    have hd : 1 / 2 ≤ 1 - A * ‖z‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs hA.le]
    have hdp : 0 < 1 - A * ‖z‖ ^ 2 := by linarith
    obtain ⟨hxb, hwb⟩ := (hwords w).2.1 z hz
    constructor
    · apply hxb.trans
      apply (div_le_iff₀ (sq_pos_of_pos hdp)).2
      have hd2 : 1 / 4 ≤ (1 - A * ‖z‖ ^ 2) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hd2 (mul_nonneg hP.le (sq_nonneg ‖z‖))]
    · apply hwb.trans
      apply (div_le_iff₀ hdp).2
      nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hQ.le (norm_nonneg z))]
  obtain ⟨r, C, hr, hrR₀, hC, hbound⟩ := fanWordCurve_characteristic_bound
    b hb hb1 φ (4 * P) (2 * Q) R₀ (by positivity) (by positivity) hR₀ hfamily
  refine ⟨r, C, hr, hrR₀.trans hR₀R, hC, ?_⟩
  intro w
  exact ⟨(hwords w).1.mono (ball_subset_ball hrR₀.le), hbound w⟩

