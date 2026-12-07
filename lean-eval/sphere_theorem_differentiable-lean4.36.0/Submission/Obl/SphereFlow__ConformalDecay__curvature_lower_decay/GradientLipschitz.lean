import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.RiemannianGradient

open Set Filter Topology Metric
open scoped ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E}

/-- A bounded geometric gradient gives a uniform local Lipschitz constant in
fixed coordinates. -/
theorem exists_chart_lipschitz (hc : CoeffHyp b P Γ Ω) {z₀ : E} (hz₀ : z₀ ∈ Ω)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ closedBall z₀ r ⊆ Ω ∧
      ∀ f : E → ℝ, ContDiffOn ℝ ∞ f Ω →
        (∀ z ∈ Ω, gradSq b P f z ≤ B) →
        ∀ z ∈ ball z₀ r, ∀ y ∈ ball z₀ r, |f z - f y| ≤ L * ‖z - y‖ := by
  let A := |Glo_m b P Γ (fun _ => 0) z₀| + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmc := (Glo_m_contOn hc (contDiffOn_const (c := (0 : ℝ)))).continuousAt
    (hc.isOpen.mem_nhds hz₀)
  have hN : {z | z ∈ Ω ∧ Glo_m b P Γ (fun _ => 0) z < A} ∈ 𝓝 z₀ :=
    inter_mem (hc.isOpen.mem_nhds hz₀)
      (hmc.eventually_lt (continuousAt_const (y := A)) (by
        dsimp [A]
        linarith [le_abs_self (Glo_m b P Γ (fun _ => 0) z₀)]))
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨D, hD, hDnorm⟩ := b.exists_opNorm_le (F := ℝ)
  let L := D * (1 + 2 * (A * B))
  have hL : 0 < L := by dsimp [L]; positivity
  have hsub : closedBall z₀ (a / 2) ⊆ ball z₀ a := closedBall_subset_ball (by linarith)
  refine ⟨a / 2, L, by positivity, hL, fun z hz => (hball (hsub hz)).1, ?_⟩
  intro f hf hgrad z hz y hy
  have hΩ : ball z₀ (a / 2) ⊆ Ω := fun u hu => (hball (hsub (ball_subset_closedBall hu))).1
  have hdiff : ∀ u ∈ ball z₀ (a / 2), DifferentiableAt ℝ f u :=
    fun u hu => (hf.contDiffAt (hc.isOpen.mem_nhds (hΩ hu))).differentiableAt (by simp)
  have hn : ∀ u ∈ ball z₀ (a / 2), ‖fderiv ℝ f u‖ ≤ L := by
    intro u hu
    have hum := (hball (hsub (ball_subset_closedBall hu))).2.le
    have hs := (Glo_m_bounds hc (hΩ hu) hum).2.2.2.2 (fun i => dd f (b i) u)
    change (dd f (b 0) u) ^ 2 + (dd f (b 1) u) ^ 2 ≤ A * gradSq b P f u at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_left (hgrad u (hΩ hu)) hA)
    have ha' := (Glo_sum_abs_bound (fun i => dd f (b i) u)).trans
      (by linarith : 1 + 2 * ((dd f (b 0) u) ^ 2 + (dd f (b 1) u) ^ 2) ≤ 1 + 2 * (A * B))
    apply hDnorm (by positivity)
    intro i
    fin_cases i
    · change |dd f (b 0) u| ≤ 1 + 2 * (A * B)
      linarith [abs_nonneg (dd f (b 1) u)]
    · change |dd f (b 1) u| ≤ 1 + 2 * (A * B)
      linarith [abs_nonneg (dd f (b 0) u)]
  simpa only [Real.norm_eq_abs] using
    (convex_ball z₀ (a / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hn hy hz

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
