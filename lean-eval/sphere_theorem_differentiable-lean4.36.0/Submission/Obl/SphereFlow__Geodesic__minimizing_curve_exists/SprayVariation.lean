import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalExponential

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The cutoff agrees locally with the spray at every point of every sufficiently small
trajectory, so their spatial derivatives agree there as well. -/
theorem eventually_local_spray (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (q : E)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (heq : f =ᶠ[𝓝 (q, 0)] spray Γ) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ t ∈ Icc (0 : ℝ) 1,
      f =ᶠ[𝓝 (StaticFlow.flow f hf hc t (q, v))] spray Γ := by
  have hzero : f (q, 0) = 0 := heq.eq_of_nhds.trans (spray_zero Γ q)
  obtain ⟨W, hWsub, hWopen, hWmem⟩ :=
    mem_nhds_iff.mp (show {p : E × E | f p = spray Γ p} ∈ 𝓝 (q, 0) from heq)
  have hn := StaticFlow.eventually_stays_near_fixed f hf hc (q, 0) hzero
    (hWopen.mem_nhds hWmem) 0 1
  have hp : Tendsto (fun v : E => (q, v)) (𝓝 0) (𝓝 (q, 0)) :=
    continuous_const.continuousAt.prodMk continuous_id.continuousAt
  filter_upwards [hp.eventually hn] with v hv
  intro t ht
  exact Filter.mem_of_superset (hWopen.mem_nhds (hv t ht)) hWsub

/-- The position component of the linearized spray is the velocity component. -/
theorem fderiv_fst_apply (f : E × E → E × E) (hf : Differentiable ℝ f)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p : E × E}
    (heq : f =ᶠ[𝓝 p] spray Γ) (w : E × E) :
    (fderiv ℝ f p w).1 = w.2 := by
  have hs : HasFDerivAt (fun z => (f z).1) (ContinuousLinearMap.snd ℝ E E) p := by
    apply hasFDerivAt_snd.congr_of_eventuallyEq
    filter_upwards [heq] with z hz
    simp only [hz, spray]
  have hd := (hf p).hasFDerivAt.fst
  have h := congrArg (fun L : (E × E) →L[ℝ] E => L w) (hd.unique hs)
  exact h

/-- The position variation differentiates in time to the velocity variation. -/
theorem position_variation_hasDerivWithinAt
    (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (q v w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (heq : f =ᶠ[𝓝 (StaticFlow.flow f hf hc t (q, v))] spray Γ) :
    HasDerivWithinAt (fun s => (StaticFlow.jacobian f hf hc (q, v) s (0, w)).1)
      (StaticFlow.jacobian f hf hc (q, v) t (0, w)).2 (Icc (0 : ℝ) 1) t := by
  have h := hasDerivWithinAt_fst
    (StaticFlow.jacobian_hasDerivWithinAt f hf hc (q, v) (0, w) t ht)
  rw [fderiv_fst_apply f (hf.differentiable (by simp)) heq] at h
  exact h

/-- Spatial variations of the trajectory with respect to its initial velocity. -/
theorem velocity_label_hasFDerivAt
    (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (q v : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (fun w : E => StaticFlow.flow f hf hc t (q, w))
      ((StaticFlow.jacobian f hf hc (q, v) t).comp (ContinuousLinearMap.inr ℝ E E)) v := by
  exact (StaticFlow.hasFDerivAt_label f hf hc (q, v) t ht).comp v
    ((hasFDerivAt_const q v).prodMk (hasFDerivAt_id v))

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
