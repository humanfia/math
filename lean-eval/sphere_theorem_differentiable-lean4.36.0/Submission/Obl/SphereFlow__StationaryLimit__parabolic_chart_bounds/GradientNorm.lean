import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.FrameError

/-! Recovering the norm of the first derivative from the frame gradient. -/

open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

theorem elliptic_frame_gradient_bound {f : R2 → ℝ} {z : R2}
    (hf : ContDiffAt ℝ ∞ f z) (X Y : R2 → R2) {μ : ℝ} (hμ : 0 ≤ μ)
    (hell : ∀ v : Fin 2 → ℝ, μ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j,
      ((X z) i * (X z) j + (Y z) i * (Y z) j) * v i * v j) :
    μ * ‖fderiv ℝ f z‖ ^ 2 ≤ 2 * frameQ X Y f z := by
  have he := hell (fun i => pd (eb i) f z)
  have hq : frameQ X Y f z = ∑ i : Fin 2, ∑ j : Fin 2,
      ((X z) i * (X z) j + (Y z) i * (Y z) j) * pd (eb i) f z * pd (eb j) f z := by
    dsimp only [frameQ, fieldD]
    rw [fderiv_basis_sum f z (X z), fderiv_basis_sum f z (Y z)]
    simp only [Fin.sum_univ_two]
    ring
  rw [← hq] at he
  have hn := norm_sq_le_hs2 1 f z
  have hs : hs2 1 f z = ∑ i : Fin 2, pd (eb i) f z ^ 2 := by
    have hdw (w : Fin 0 → Fin 2) : dw w f = f := by
      funext y
      simp [dw]
    rw [show (1 : ℕ) = 0 + 1 from rfl, hs2_succ hf]
    simp [hdw]
  rw [norm_iteratedFDeriv_one, hs, pow_one] at hn
  have hm := mul_le_mul_of_nonneg_left hn hμ
  nlinarith only [hm, he]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
