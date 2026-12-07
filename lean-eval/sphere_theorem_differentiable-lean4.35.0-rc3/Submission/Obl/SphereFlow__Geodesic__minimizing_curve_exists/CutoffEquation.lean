import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.SupportedCutoff

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- A local equation along a continuous curve can be replaced near one time by a globally
smooth compactly supported equation, vanishing outside the prescribed ambient domain. -/
theorem exists_compact_cutoff_equation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set ℝ} {γ : ℝ → E} {t δ : ℝ} (hδ : 0 < δ)
    (hγ : ContinuousWithinAt γ S t) {V U : Set E} (hV : IsOpen V)
    (hVU : V ⊆ U) (htV : γ t ∈ V) {f : E → E} (hf : ContDiffOn ℝ ∞ f V)
    (hode : ∀ r ∈ S, |r - t| < δ → HasDerivWithinAt γ (f (γ r)) S r) :
    ∃ η > 0, ∃ F : E → E, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ z ∉ U, F z = 0) ∧
      ∀ r ∈ S, |r - t| < η → HasDerivWithinAt γ (F (γ r)) S r := by
  obtain ⟨F, hF, hc, heq, hzero⟩ := exists_compact_smooth_eventuallyEq_supported hV htV hf
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp
    (show {z | F z = f z} ∈ 𝓝 (γ t) from heq)
  obtain ⟨ε, hε, hεmap⟩ := (Metric.continuousWithinAt_iff.mp hγ) ρ hρ
  refine ⟨min δ ε, lt_min hδ hε, F, hF, hc, ?_, ?_⟩
  · intro z hz
    exact hzero z (fun hzV => hz (hVU hzV))
  · intro r hr hsmall
    have hdist : dist r t < ε := by
      rw [Real.dist_eq]
      exact hsmall.trans_le (min_le_right _ _)
    have hFr : F (γ r) = f (γ r) := hρsub (hεmap hr hdist)
    rw [hFr]
    exact hode r hr (hsmall.trans_le (min_le_left _ _))

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
