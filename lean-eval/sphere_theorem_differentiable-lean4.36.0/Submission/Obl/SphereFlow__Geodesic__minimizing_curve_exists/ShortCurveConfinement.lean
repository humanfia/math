import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.FirstCrossing
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.EuclideanLength

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve shorter than the coercive distance to the boundary cannot leave a coordinate
ball. Only the metric inside that ball needs a uniform lower bound. -/
theorem stays_in_ball_of_length_lt
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : ContinuousOn g U)
    {q : E} {R c : ℝ} (hc : 0 < c) (hball : Metric.closedBall q R ⊆ U)
    (hcoerce : ∀ z ∈ Metric.closedBall q R, ∀ v, c * ‖v‖ ≤ Real.sqrt (g z v v))
    {σ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (himage : MapsTo σ (Icc a b) U) (hstart : ‖σ a - q‖ < R)
    (hlen : (∫ t in a..b, Real.sqrt (g (σ t) (deriv σ t) (deriv σ t))) <
      c * (R - ‖σ a - q‖)) :
    MapsTo σ (Icc a b) (Metric.ball q R) := by
  have hi : IntervalIntegrable (fun t => Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)))
      volume a b := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using integrableOn_speed hg hab hσ himage
  intro t ht
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra hnot
  have hf : ContinuousOn (fun s => ‖σ s - q‖) (Icc a t) :=
    (hσ.continuousOn.sub continuousOn_const).norm.mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨s, hs, hsR, hstay⟩ := exists_first_crossing ht.1 hf hstart (le_of_not_gt hnot)
  have hsb : s ≤ b := hs.2.trans ht.2
  have hsimage : MapsTo σ (Icc a s) (Metric.closedBall q R) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hstay u hu
  have hlower := norm_sub_le_length (hg.mono hball) hc hcoerce hs.1
    (hσ.mono (Icc_subset_Icc le_rfl hsb)) hsimage
  have hmono : (∫ t in a..s, Real.sqrt (g (σ t) (deriv σ t) (deriv σ t))) ≤
      ∫ t in a..b, Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)) :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hsb
      (Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)) hi
  have htri : ‖σ s - q‖ ≤ ‖σ s - σ a‖ + ‖σ a - q‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (σ s - σ a) (σ a - q)
  rw [hsR] at htri
  have hbound : c * (R - ‖σ a - q‖) ≤ c * ‖σ s - σ a‖ :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  exact (not_lt_of_ge (hbound.trans (hlower.trans hmono))) hlen

end CoordinateLength
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
