import Submission.Obl.iharm_three_point_localization.AffineBounds
import Submission.Obl.iharm_three_point_localization.Localization

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Submission.Obl.iharm_three_point_localization

theorem localization (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : E → ℝ, ContDiff ℝ 2 B ∧ (∀ z : E, δ / 2 ≤ B z) ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ ε : ℝ, 0 < ε ∧
        ∀ (U : E → ℝ) (P : E) (a : ℝ) (Ψ : (Fin 3 → E) → ℝ),
          Ψ = (fun v => inner ℝ P (v 0) + inner ℝ P (v 1) - 2 * inner ℝ P (v 2) +
            (B ((1 / 2 : ℝ) • (v 0 + v 1)) *
              (‖v 0 - v 1‖ - ‖v 0 - v 1‖ * Real.sqrt ‖v 0 - v 1‖ / 8) +
              ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ^ 2 / ‖v 0 - v 1‖ ^ 2)) →
          ContinuousOn U (ball 0 1) →
          (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |U x - U y| ≤ L * ‖x - y‖) →
          (∀ x ∈ ball (0 : E) 1, |U x - inner ℝ P x - a| ≤ ε) →
          ∀ x ∈ ball (0 : E) (1 / 4), ∀ y ∈ ball (0 : E) (1 / 4),
            δ * ‖x - y‖ < U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y)) →
            ∃ v : Fin 3 → E, (∀ j, v j ∈ ball (0 : E) 1) ∧ ‖P‖ ≤ C ∧
              ‖(1 / 2 : ℝ) • (v 0 + v 1)‖ ≤ 1 / 2 ∧
              0 < ‖v 0 - v 1‖ ∧ ‖v 0 - v 1‖ < ρ ∧
              ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ≤ C * ‖v 0 - v 1‖ ^ 2 ∧
              IsLocalMax (fun v => U (v 0) + U (v 1) - 2 * U (v 2) - Ψ v) v := by
  let Q : ℝ := |L| + 4
  let C₀ : ℝ := |L| + Q
  let C : ℝ := 2 * C₀ + Q + 1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hQC : Q ≤ C := by dsimp [C]; linarith
  have hC₀C : 2 * C₀ ≤ C := by dsimp [C]; linarith
  let Bout := 2 * (C₀ + 2 * C₀ ^ 2) + δ + 1
  have hBout : 2 * (C₀ + 2 * C₀ ^ 2) < Bout := by dsimp [Bout]; linarith
  obtain ⟨B, hBsmooth, hBlower, hBinner, hBouter⟩ :=
    exists_localizer (E := E) δ Bout (by dsimp [Bout]; nlinarith [sq_nonneg C₀])
  refine ⟨C, hC, B, hBsmooth, hBlower, ?_⟩
  intro ρ hρ
  obtain ⟨ε₀, hε₀, hloc⟩ := localized_maximum hC₀ hδ hBsmooth.continuous hBlower hBinner hBout hBouter hρ
  refine ⟨min 1 ε₀, lt_min (by norm_num) hε₀, ?_⟩
  intro U P a Ψ hΨ hu hlip hflat x hx y hy hdef
  let w : E → ℝ := fun z => U z - inner ℝ P z - a
  have hP : ‖P‖ ≤ Q := affine_slope_bound (min_le_left 1 ε₀) hlip hflat
  have hclosed : closedBall (0 : E) (3 / 4) ⊆ ball 0 1 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    linarith
  have hsmall (z : E) (hz : ‖z‖ ≤ 3 / 4) : z ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hwc : ContinuousOn w (closedBall (0 : E) (3 / 4)) :=
    ((hu.mono hclosed).sub (by fun_prop : Continuous fun z : E => inner ℝ P z).continuousOn).sub continuousOn_const
  have hwl : ∀ z, ‖z‖ ≤ 3 / 4 → ∀ z', ‖z'‖ ≤ 3 / 4 → |w z - w z'| ≤ C₀ * ‖z - z'‖ :=
    fun z hz z' hz' => affine_residual_lipschitz (a := a) hP hlip z (hsmall z hz) z' (hsmall z' hz')
  have hwf : ∀ z, ‖z‖ ≤ 3 / 4 → |w z| ≤ ε₀ :=
    fun z hz => (hflat z (hsmall z hz)).trans (min_le_right _ _)
  have hxy : x ≠ y := by
    intro hxy
    subst y
    have hm : (1 / 2 : ℝ) • (x + x) = x := by module
    rw [hm, sub_self, norm_zero, mul_zero] at hdef
    linarith
  have hx' : ‖x‖ < 1 / 4 := by simpa [mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 / 4 := by simpa [mem_ball, dist_zero_right] using hy
  have hwdef : δ * ‖x - y‖ < w x + w y - 2 * w ((1 / 2 : ℝ) • (x + y)) := by
    simpa only [w, affine_midpoint_defect] using hdef
  obtain ⟨v, hi, hc, hr, hrρ, hh, hmax⟩ := hloc w hwc hwl hwf ⟨x, y, hx', hy', hxy, hwdef⟩
  refine ⟨v, (fun j => hsmall (v j) (hi j).le), hP.trans hQC, hc.le, hr, hrρ, ?_, ?_⟩
  · exact hh.trans (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg (radius v)))
  · have heq : objective w B = fun v => U (v 0) + U (v 1) - 2 * U (v 2) - Ψ v := by
      funext z
      rw [hΨ]
      dsimp [objective, penalty, profile, radius, center, displacement, w]
      ring
    rwa [← heq]

end Submission.Obl.iharm_three_point_localization
