import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.StaticJacobian
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Spray
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.SmoothCutoff

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The endpoint of the cutoff geodesic equation at time one. -/
noncomputable def exponential (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (q : E) (v : E) : E :=
  (StaticFlow.flow f hf hcompact 1 (q, v)).1

theorem exponential_contDiff (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (q : E) :
    ContDiff ℝ ∞ (exponential f hf hcompact q) :=
  contDiff_fst.comp ((StaticFlow.spatial_contDiff f hf hcompact 1 ⟨zero_le_one, le_rfl⟩).comp
    (contDiff_const.prodMk contDiff_id))

theorem exponential_zero (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (q : E) (hzero : f (q, 0) = 0) :
    exponential f hf hcompact q 0 = q := by
  unfold exponential
  rw [StaticFlow.fixed f hf hcompact (q, 0) hzero]

/-- In one common neighborhood of the zero initial velocity, the cutoff trajectories solve
the original geodesic equation for the entire unit time interval. -/
theorem eventually_geodesic (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (q : E)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (heq : f =ᶠ[𝓝 (q, 0)] spray Γ)
    {U : Set E} (hU : U ∈ 𝓝 q) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ t ∈ Icc (0 : ℝ) 1,
      (StaticFlow.flow f hf hcompact t (q, v)).1 ∈ U ∧
      HasDerivAt (fun s => StaticFlow.flow f hf hcompact s (q, v))
        (spray Γ (StaticFlow.flow f hf hcompact t (q, v))) t := by
  have hzero : f (q, 0) = 0 := heq.eq_of_nhds.trans (spray_zero Γ q)
  have hV : {p : E × E | p.1 ∈ U ∧ f p = spray Γ p} ∈ 𝓝 (q, 0) :=
    Filter.inter_mem ((continuous_fst.tendsto (q, (0 : E))).eventually hU) heq
  have hn := StaticFlow.eventually_stays_near_fixed f hf hcompact (q, 0) hzero hV 0 1
  have hp : Tendsto (fun v : E => (q, v)) (𝓝 0) (𝓝 (q, 0)) :=
    continuous_const.continuousAt.prodMk continuous_id.continuousAt
  filter_upwards [hp.eventually hn] with v hv
  intro t ht
  refine ⟨(hv t ht).1, ?_⟩
  rw [← (hv t ht).2]
  exact StaticFlow.hasDerivAt f hf hcompact t (q, v)

theorem exponential_hasFDerivAt_zero (f : E × E → E × E) (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (q : E) (hzero : f (q, 0) = 0)
    (hd : HasFDerivAt f zeroVelocityLinearization (q, 0)) :
    HasFDerivAt (exponential f hf hcompact q) (ContinuousLinearMap.id ℝ E) 0 := by
  have hF := ((StaticFlow.spatial_contDiff f hf hcompact 1 ⟨zero_le_one, le_rfl⟩).differentiable
    (by simp) (q, 0)).hasFDerivAt
  rw [StaticFlow.fderiv_fixed_square_zero f hf hcompact (q, 0) hzero
    zeroVelocityLinearization hd.fderiv linearization_square_zero 1 ⟨zero_le_one, le_rfl⟩,
    one_smul] at hF
  have hi : HasFDerivAt (fun v : E => (q, v)) (ContinuousLinearMap.inr ℝ E E) 0 :=
    (hasFDerivAt_const q (0 : E)).prodMk (hasFDerivAt_id 0)
  have hh := (hF.comp 0 hi).fst
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change ((0, v) + zeroVelocityLinearization (0, v)).1 = v
  simp

/-- A smooth coordinate spray has a global cutoff whose exponential has identity derivative
at zero. The cutoff agrees with the original spray on a neighborhood. -/
theorem exists_cutoff [FiniteDimensional ℝ E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) {q : E} (hq : q ∈ U) :
    ∃ (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
      f =ᶠ[𝓝 (q, 0)] spray Γ ∧ f (q, 0) = 0 ∧
      HasFDerivAt f zeroVelocityLinearization (q, 0) ∧
      HasFDerivAt (exponential f hf hc q) (ContinuousLinearMap.id ℝ E) 0 := by
  obtain ⟨f, hf, hc, heq⟩ := exists_compact_smooth_eventuallyEq
    (hU.prod isOpen_univ) (show (q, (0 : E)) ∈ U ×ˢ univ from ⟨hq, mem_univ _⟩)
    (contDiffOn_spray hΓ)
  have hzero : f (q, 0) = 0 := heq.eq_of_nhds.trans (spray_zero Γ q)
  have hd := (hasFDerivAt_zero ((hΓ.contDiffAt (hU.mem_nhds hq)).differentiableAt
    (by simp))).congr_of_eventuallyEq heq
  exact ⟨f, hf, hc, heq, hzero, hd, exponential_hasFDerivAt_zero f hf hc q hzero hd⟩

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
