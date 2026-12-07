import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalRadius
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.QuadraticTangency

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {U : Set E}

/-- Exact radial distances together with a supporting distance function force a continuous
curve to have the unit radial tangent, including at one-sided endpoints. -/
theorem hasDerivWithinAt_of_normal_radii
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    {γ : ℝ → E} {S : Set ℝ} (hγ : ContinuousWithinAt γ S 0)
    (P : NormalNeighborhood g Γ U (γ 0)) {q : E} (Q : NormalNeighborhood g Γ U q)
    (hpQ : γ 0 ∈ Q.chart.target) (hpq : γ 0 ≠ q)
    {a : ℝ} (ha : a ^ 2 = 1)
    (himage : ∀ᶠ t in 𝓝[S] (0 : ℝ), γ t ∈ P.chart.target)
    (hradius : ∀ᶠ t in 𝓝[S] (0 : ℝ), P.radius (γ t) = |t|)
    (hsupport : ∀ᶠ t in 𝓝[S] (0 : ℝ), Q.radius (γ t) = Q.radius (γ 0) + a * t) :
    HasDerivWithinAt γ (a • Q.unitRadial (γ 0)) S 0 := by
  have hpU := P.target_subset P.center_mem
  have hqU := Q.target_subset Q.center_mem
  let v := a • Q.unitRadial (γ 0)
  let z : ℝ → E := fun t => P.chart.symm (γ t)
  let F : E → ℝ := fun w => a * Q.radius (P.chart w)
  have hv : g (γ 0) v v = 1 := by
    simp only [v, map_smul, smul_apply, smul_eq_mul]
    rw [Q.unitRadial_energy hg hcompat (hpos q hqU) hpQ hpq]
    nlinarith [ha]
  have hF : HasFDerivAt F (g (γ 0) v) 0 := by
    have hQ : HasFDerivAt Q.radius (g (γ 0) (Q.unitRadial (γ 0))) (P.chart 0) := by
      simpa only [P.chart_zero] using
        Q.radius_hasFDerivAt (hsymm q hqU) (hpos q hqU) hpQ hpq
    have h := (hQ.comp 0 P.chart_deriv_zero).const_mul a
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, v, map_smul, smul_apply]
  have hz0 : z 0 = 0 := P.inverse_center
  have hzcont : ContinuousWithinAt z S 0 :=
    (P.inverse_smooth.contDiffAt (P.chart.open_target.mem_nhds P.center_mem)).continuousAt.comp_continuousWithinAt hγ
  have hquad : ∀ᶠ t in 𝓝[S] (0 : ℝ), g (γ 0) (z t) (z t) = t ^ 2 := by
    filter_upwards [hradius] with t ht
    have hsq := Real.sq_sqrt (P.radiusSq_nonneg (hpos (γ 0) hpU) (γ t))
    change (P.radius (γ t)) ^ 2 = g (γ 0) (z t) (z t) at hsq
    rw [ht, sq_abs] at hsq
    exact hsq.symm
  have hvalue : ∀ᶠ t in 𝓝[S] (0 : ℝ), F (z t) = F 0 + t := by
    filter_upwards [himage, hsupport] with t ht hs
    simp only [F, z, P.chart.right_inv ht, P.chart_zero, hs]
    calc
      a * (Q.radius (γ 0) + a * t) = a * Q.radius (γ 0) + a ^ 2 * t := by ring
      _ = a * Q.radius (γ 0) + t := by rw [ha, one_mul]
  have hzder := hasDerivWithinAt_of_quadratic_support (g (γ 0)) (hsymm (γ 0) hpU)
    (hpos (γ 0) hpU) hz0 hzcont hv hF hquad hvalue
  have hPder : HasFDerivAt P.chart (ContinuousLinearMap.id ℝ E) (z 0) := by
    rw [hz0]
    exact P.chart_deriv_zero
  have hder := hPder.comp_hasDerivWithinAt 0 hzder
  apply hder.congr_of_eventuallyEq
  · filter_upwards [himage] with t ht
    exact (P.chart.right_inv ht).symm
  · change γ 0 = P.chart (z 0)
    rw [hz0, P.chart_zero]

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
