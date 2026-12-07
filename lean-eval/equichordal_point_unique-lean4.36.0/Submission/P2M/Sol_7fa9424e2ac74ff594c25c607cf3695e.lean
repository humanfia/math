import Submission.P2M.Context_ccf88b0b5e3e4cc7b2722d5f1c578b2c
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic
                                         
                     

open Topology Filter Metric Set

theorem _root_.P2M_Sol_7fa9424e2ac74ff594c25c607cf3695e.solution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f g : E → F} {x : E} {R C : ℝ}
    (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall x R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall x R))
    (hC : ∀ w ∈ Metric.closedBall x R, ‖f w - g w‖ ≤ C)
    (hCnonneg : 0 ≤ C) :
    ‖fderiv ℂ f x - fderiv ℂ g x‖ ≤ C / R := by
  let A : E →L[ℂ] F := fderiv ℂ f x - fderiv ℂ g x
  apply ContinuousLinearMap.opNorm_le_bound A (div_nonneg hCnonneg hR.le)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let u : E := (↑‖v‖ : ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  let line : ℂ → E := fun t ↦ x + t • u
  let φ : ℂ → F := (f ∘ line) - (g ∘ line)
  have hline : ∀ t : ℂ, HasDerivAt line u t := by
    intro t
    simpa [line] using ((hasDerivAt_id t).smul_const u).const_add x
  have hlineClosed : MapsTo line (Metric.closedBall 0 R)
      (Metric.closedBall x R) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [line, add_sub_cancel_left, norm_smul, hu, mul_one]
    exact ht
  have hφDiff : DifferentiableOn ℂ φ (Metric.closedBall 0 R) := by
    intro t ht
    have hft : DifferentiableAt ℂ f (line t) :=
      (hf (line t) (hlineClosed ht)).differentiableAt
    have hgt : DifferentiableAt ℂ g (line t) :=
      (hg (line t) (hlineClosed ht)).differentiableAt
    exact ((hft.comp t (hline t).differentiableAt).sub
      (hgt.comp t (hline t).differentiableAt)).differentiableWithinAt
  have hφCl : DiffContOnCl ℂ φ (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    exact hφDiff.mono Metric.closure_ball_subset_closedBall
  have hφBound : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖φ t‖ ≤ C := by
    intro t ht
    apply hC
    apply hlineClosed
    exact Metric.sphere_subset_closedBall ht
  have hcauchy : ‖deriv φ 0‖ ≤ C / R :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hφCl hφBound
  have hderiv : deriv φ 0 = A u := by
    have hf0 : HasDerivAt (fun t : ℂ ↦ f (line t))
        (fderiv ℂ f x u) 0 := by
      have hx : x ∈ Metric.closedBall x R := by simpa using hR.le
      have hfx : HasFDerivAt f (fderiv ℂ f x) (line 0) := by
        simpa only [line, zero_smul, add_zero] using
          (hf x hx).differentiableAt.hasFDerivAt
      exact hfx.comp_hasDerivAt 0 (hline 0)
    have hg0 : HasDerivAt (fun t : ℂ ↦ g (line t))
        (fderiv ℂ g x u) 0 := by
      have hx : x ∈ Metric.closedBall x R := by simpa using hR.le
      have hgx : HasFDerivAt g (fderiv ℂ g x) (line 0) := by
        simpa only [line, zero_smul, add_zero] using
          (hg x hx).differentiableAt.hasFDerivAt
      exact hgx.comp_hasDerivAt 0 (hline 0)
    change deriv ((fun t ↦ f (line t)) - fun t ↦ g (line t)) 0 =
      (fderiv ℂ f x - fderiv ℂ g x) u
    simpa only [Pi.sub_apply, sub_apply] using (hf0.sub hg0).deriv
  have hAu : ‖A u‖ ≤ C / R := by
    rw [← hderiv]
    exact hcauchy
  have hvrep : v = (↑‖v‖ : ℂ) • u := by
    simp [u, hv]
  calc
    ‖A v‖ = ‖A ((↑‖v‖ : ℂ) • u)‖ := by rw [← hvrep]
    _ = ‖v‖ * ‖A u‖ := by
      rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
    _ ≤ ‖v‖ * (C / R) :=
      mul_le_mul_of_nonneg_left hAu (norm_nonneg _)
    _ = (C / R) * ‖v‖ := mul_comm _ _


