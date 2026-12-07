import Submission.P2M.Context_03a9df4067bc480d9706a79ed1917d41
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_analytic_identities
import Mathlib.Tactic
                                                                                 
                     

open Geometry.Equichordal Topology Filter Metric Set

theorem _root_.P2M_Sol_69c7a817d00c4a4593757d390f8a71a0.solution : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ w : ℂ, ‖w‖ < r → ‖fanDirectionFunction w - 1‖ ≤ 4 * ‖w‖ ^ 2 := by
  have hA := fanDirectionFunction_analytic_identities
  have hc : ContinuousAt (fun w : ℂ => ‖fanDirectionFunction w - 1‖) 0 :=
    ((hA.1 0 (by simp)).continuousAt.sub continuousAt_const).norm
  have hev : ∀ᶠ w : ℂ in 𝓝 0, ‖fanDirectionFunction w - 1‖ < 1 / 2 :=
    hc.eventually (gt_mem_nhds (by simp [hA.2.1]))
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min δ 1, lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro w hw
  have hwδ : w ∈ ball 0 δ := by
    simpa using hw.trans_le (min_le_left δ 1)
  have hw1 : ‖w‖ < 1 := hw.trans_le (min_le_right δ 1)
  have hs := hδball w hwδ
  have hplus : 1 ≤ ‖fanDirectionFunction w + 1‖ := by
    have hh := norm_sub_le (fanDirectionFunction w + 1) (fanDirectionFunction w - 1)
    rw [show fanDirectionFunction w + 1 - (fanDirectionFunction w - 1) =
      (2 : ℂ) by ring] at hh
    norm_num at hh
    linarith
  have hnorm : ‖fanDirectionFunction w‖ ≤ 2 := by
    have hh := norm_add_le (fanDirectionFunction w - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at hh
    linarith
  have hid : (fanDirectionFunction w - 1) * (fanDirectionFunction w + 1) =
      -(fanDirectionFunction w ^ 2 * w ^ 2) := by
    linear_combination hA.2.2.2.2 w hw1
  have hn : ‖fanDirectionFunction w - 1‖ * ‖fanDirectionFunction w + 1‖ =
      ‖fanDirectionFunction w‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← norm_mul, hid, norm_neg, norm_mul, norm_pow, norm_pow]
  calc
    ‖fanDirectionFunction w - 1‖ ≤
        ‖fanDirectionFunction w - 1‖ * ‖fanDirectionFunction w + 1‖ := by
      nlinarith [norm_nonneg (fanDirectionFunction w - 1)]
    _ = ‖fanDirectionFunction w‖ ^ 2 * ‖w‖ ^ 2 := hn
    _ ≤ 4 * ‖w‖ ^ 2 := by
      have hsq : ‖fanDirectionFunction w‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (fanDirectionFunction w)]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖w‖)

