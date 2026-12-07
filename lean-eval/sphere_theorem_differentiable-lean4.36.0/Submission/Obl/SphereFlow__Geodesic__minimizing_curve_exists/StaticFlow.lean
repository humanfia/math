import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.EuclideanGauge

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- A solution of a smooth autonomous ODE is smooth in time. -/
theorem contDiff_of_autonomous_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : ContDiff ℝ ∞ f) {α : ℝ → E}
    (hα : ∀ t, HasDerivAt α (f (α t)) t) : ContDiff ℝ ∞ α := by
  have hd : Differentiable ℝ α := fun t => (hα t).differentiableAt
  have heq : deriv α = f ∘ α := funext (fun t => (hα t).deriv)
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨hd, by simp, ?_⟩
      rw [heq]
      exact (hf.of_le (by simp)).comp ih

namespace StaticFlow

open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)

/-- Package a compactly supported smooth static vector field for the pinned flow constructor. -/
noncomputable def field : SmoothTimeField (Icc (0 : ℝ) 1) E E :=
  EuclideanGauge.compactSmoothField (fun (_t : Icc (0 : ℝ) 1) x => f x)
    (hf.continuous.comp continuous_snd) (fun _ => hf)
    (fun n => (hf.continuous_iteratedFDeriv (by simp)).comp continuous_snd)
    (tsupport f) hcompact.isCompact (fun _ => subset_tsupport f)

/-- The globally defined solution flow of the cutoff vector field. -/
noncomputable def flow (t : ℝ) (x : E) : E :=
  (EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hcompact)).forward t x

private theorem velocity_eq (t : ℝ) (x : E) :
    (EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hcompact)).velocity t x = f x := rfl

theorem initial (x : E) : flow f hf hcompact 0 x = x :=
  (EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hcompact)).forward_zero x

theorem hasDerivAt (t : ℝ) (x : E) :
    HasDerivAt (fun s => flow f hf hcompact s x) (f (flow f hf hcompact t x)) t := by
  simpa only [flow, velocity_eq] using
    (EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hcompact)).forward_hasDerivAt t x

theorem continuous : Continuous (Function.uncurry (flow f hf hcompact)) :=
  (EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hcompact)).forward_joint_continuous

theorem time_contDiff (x : E) : ContDiff ℝ ∞ (fun t => flow f hf hcompact t x) :=
  contDiff_of_autonomous_ode hf (fun t => hasDerivAt f hf hcompact t x)

theorem spatial_contDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (flow f hf hcompact t) :=
  EulerSmoothBanachFlow.forward_contDiff 1 zero_le_one (field f hf hcompact) ⟨t, ht⟩

theorem fixed (x : E) (hx : f x = 0) (t : ℝ) : flow f hf hcompact t x = x := by
  let V := EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hcompact)
  have hconst : (fun _ : ℝ => x) = fun s => V.flow 0 s x :=
    V.flow_unique 0 x (fun _ => x) (fun s => by
      rw [show V.velocity s x = f x from velocity_eq f hf hcompact s x, hx]
      exact hasDerivAt_const s x) rfl
  exact (congrFun hconst t).symm

/-- Nearby initial data remain in any prescribed neighborhood of a fixed point over a
compact time interval. -/
theorem eventually_stays_near_fixed (x : E) (hx : f x = 0)
    {V : Set E} (hV : V ∈ 𝓝 x) (a b : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc a b, flow f hf hcompact t y ∈ V := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _ht
  have hc : ContinuousAt (fun z : E × ℝ => flow f hf hcompact z.2 z.1) (x, t) :=
    ((continuous f hf hcompact).comp continuous_swap).continuousAt
  change Tendsto (fun z : E × ℝ => flow f hf hcompact z.2 z.1) (𝓝 (x, t))
    (𝓝 (flow f hf hcompact t x)) at hc
  rw [fixed f hf hcompact x hx t] at hc
  exact hc.eventually hV

end StaticFlow

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
