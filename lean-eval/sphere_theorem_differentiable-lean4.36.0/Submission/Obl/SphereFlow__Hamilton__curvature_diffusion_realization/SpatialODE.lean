import Mathlib

open Set Filter
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function with zero derivative throughout a neighborhood is constant there. -/
theorem eventually_eq_of_hasDerivAt_zero {f : ℝ → V} {x : ℝ}
    (hf : ∀ᶠ r in 𝓝 x, HasDerivAt f 0 r) : f =ᶠ[𝓝 x] fun _ => f x := by
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp hf
  have hc : ∀ y ∈ Metric.ball x ε, f y = f x := by
    intro y hy
    apply Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x ε).isPreconnected
      (fun z hz => (hh (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (hh (Metric.mem_ball.mp hz)).deriv) hy (Metric.mem_ball_self hε)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy using hc y hy

/-- A local linear ODE through a prescribed vector, on both sides of its initial time. -/
theorem exists_local_linear_solution [CompleteSpace V]
    (A : ℝ → V →L[ℝ] V) (hA : ContDiffAt ℝ 1 A 0) (v : V) :
    ∃ f : ℝ → V, f 0 = v ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt f (A r (f r)) r := by
  let F : ℝ × V → ℝ × V := fun p => (1, A p.1 p.2)
  have hF : ContDiffAt ℝ 1 F (0, v) :=
    contDiffAt_const.prodMk ((hA.comp (f := Prod.fst) (0, v) contDiffAt_fst).clm_apply contDiffAt_snd)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hfirst : (fun r => (α r).1) =ᶠ[𝓝 (0 : ℝ)] fun r => r := by
    have he : (fun r => (α r).1 - r) =ᶠ[𝓝 (0 : ℝ)] fun _ => (α 0).1 - 0 := by
      apply eventually_eq_of_hasDerivAt_zero
      filter_upwards [Ioo_mem_nhds (show 0 - ε < 0 by linarith)
        (show 0 < 0 + ε by linarith)] with r hr
      simpa [F, Function.comp_def, Pi.sub_apply, id_eq] using (((ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt r (hα r hr)).fun_sub (hasDerivAt_id r))
    filter_upwards [he] with r hr
    simpa only [hα0, sub_zero, sub_eq_zero] using hr
  refine ⟨fun r => (α r).2, congrArg Prod.snd hα0, ?_⟩
  filter_upwards [hfirst, Ioo_mem_nhds (show 0 - ε < 0 by linarith)
    (show 0 < 0 + ε by linarith)] with r hr hεr
  simpa [F, Function.comp_def, hr] using (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt r (hα r hεr)

/-- Parallel solutions preserve a varying bilinear form when its connection is metric. -/
theorem local_parallel_preserves_metric
    (G G' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (A : ℝ → V →L[ℝ] V)
    (v w : ℝ → V)
    (hG : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt G (G' r) r)
    (hv : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt v (A r (v r)) r)
    (hw : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt w (A r (w r)) r)
    (hmet : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x y,
      G' r x y + G r (A r x) y + G r x (A r y) = 0) :
    (fun r => G r (v r) (w r)) =ᶠ[𝓝 (0 : ℝ)] fun _ => G 0 (v 0) (w 0) := by
  apply eventually_eq_of_hasDerivAt_zero
  filter_upwards [hG, hv, hw, hmet] with r hr hvr hwr hmr
  convert (hr.clm_apply hvr).clm_apply hwr using 1
  simpa only [add_apply] using (hmr (v r) (w r)).symm

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
