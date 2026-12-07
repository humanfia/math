import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.EuclideanRegularity
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LinearMetricTransport
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LinearSegmentTransport

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

/-- Coordinate regularity in any universe, by finite-dimensional linear transport. -/
theorem segment_smooth_extension_general
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {γ : ℝ → E} {L : ℝ} (H : CoordinateLength.IsSegment g U γ L) (hL : 0 < L) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ EqOn c γ (Icc 0 L) ∧
      (∀ t, c t ∈ U) ∧ ∀ t ∈ Icc 0 L, g (c t) (deriv c t) (deriv c t) = 1 := by
  classical
  let F := Fin (Module.finrank ℝ E) → ℝ
  let e : E ≃L[ℝ] F := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let k := LinearMetricTransport.metric e g
  let Ξ := LinearMetricTransport.spray e Γ
  let V := e.symm ⁻¹' U
  have he : MapsTo e U V := by
    intro z hz
    simpa only [V, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz
  have he' : MapsTo e.symm V U := fun _ hz => hz
  have hmetric (z : E) (hz : z ∈ U) (v : E) : k (e z) (e v) (e v) = g z v v := by
    simp only [k, LinearMetricTransport.metric_apply, ContinuousLinearEquiv.symm_apply_apply]
  have H' : CoordinateLength.IsSegment k V (fun t => e (γ t)) L :=
    H.mapLinear e he he' hmetric
  have hsymm' : ∀ z ∈ V, ∀ a b, k z a b = k z b a :=
    fun z hz a b => hsymm (e.symm z) hz (e.symm a) (e.symm b)
  have hpos' : ∀ z ∈ V, ∀ v : F, v ≠ 0 → 0 < k z v v := by
    intro z hz v hv
    apply hpos (e.symm z) hz
    intro heq
    apply hv
    have heq' : e (e.symm v) = e 0 := congrArg e heq
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using heq' 
  have hΓsymm' : ∀ z ∈ V, ∀ a b, Ξ z a b = Ξ z b a := by
    intro z hz a b
    exact congrArg e (hΓsymm (e.symm z) hz (e.symm a) (e.symm b))
  obtain ⟨c', hc', heq', hc'U, hunit⟩ := segment_smooth_extension k Ξ
    (hU.preimage e.symm.continuous) (LinearMetricTransport.metric_smooth e hg)
    (LinearMetricTransport.spray_smooth e hΓ) hsymm' hpos' hΓsymm'
    (LinearMetricTransport.compatible e hU hg hcompat) H' hL
  refine ⟨fun t => e.symm (c' t), e.symm.contDiff.comp hc', ?_, hc'U, ?_⟩
  · intro t ht
    change e.symm (c' t) = γ t
    rw [heq' ht, e.symm_apply_apply]
  · intro t ht
    have hd : deriv (fun r => e.symm (c' r)) t = e.symm (deriv c' t) :=
      (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hc'.differentiable (by simp) t).hasDerivAt).deriv
    rw [hd]
    exact hunit t ht

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
