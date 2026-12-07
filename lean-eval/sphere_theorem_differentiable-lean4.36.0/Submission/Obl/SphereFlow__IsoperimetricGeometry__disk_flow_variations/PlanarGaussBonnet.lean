import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.DiskStokes
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskTurning

/-!
The integral step of disk Gauss--Bonnet. Curvature and geodesic curvature
are represented in one frame by their connection and angular-speed formulas.
Identifying these formulas with the given manifold covariant derivative is
a separate local geometric step.
-/

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

theorem planar_gaussBonnet_connection
    {P Q : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U)
    (hP : ContDiffOn ℝ 2 P U) (hQ : ContDiffOn ℝ 2 Q U)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (haend : a (2 * Real.pi) = a 0) (hbend : b (2 * Real.pi) = b 0)
    (hpos : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      0 < -Real.sin t * a t + Real.cos t * b t) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
      fderiv ℝ P p (0, 1) - fderiv ℝ Q p (1, 0)) +
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        (a t * deriv b t - b t * deriv a t) / (a t ^ 2 + b t ^ 2) +
          (P (Real.cos t, Real.sin t) * (-Real.sin t) +
            Q (Real.cos t, Real.sin t) * Real.cos t)) = 2 * Real.pi := by
  let angular := fun t =>
    (a t * deriv b t - b t * deriv a t) / (a t ^ 2 + b t ^ 2)
  let connection := fun t => P (Real.cos t, Real.sin t) * (-Real.sin t) +
    Q (Real.cos t, Real.sin t) * Real.cos t
  have hnorm : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), a t ^ 2 + b t ^ 2 ≠ 0 := by
    intro t ht hn
    have haz : a t = 0 := by nlinarith [sq_nonneg (b t)]
    have hbz : b t = 0 := by nlinarith [sq_nonneg (a t)]
    have := hpos t ht
    simp [haz, hbz] at this
  have hcAngular : ContinuousOn angular (Icc (0 : ℝ) (2 * Real.pi)) :=
    ((ha.continuous.mul hb.continuous_deriv_one).sub
      (hb.continuous.mul ha.continuous_deriv_one)).continuousOn.div
      ((ha.continuous.pow 2).add (hb.continuous.pow 2)).continuousOn hnorm
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hiAngular : IntervalIntegrable angular volume 0 (2 * Real.pi) :=
    (by simpa only [uIcc_of_le hle] using hcAngular :
      ContinuousOn angular (uIcc 0 (2 * Real.pi))).intervalIntegrable
  have hcircle : ∀ t : ℝ, (Real.cos t, Real.sin t) ∈ U := by
    intro t
    apply hD
    change Real.cos t ^ 2 + Real.sin t ^ 2 ≤ 1
    exact (Real.cos_sq_add_sin_sq t).le
  have hcP : Continuous (fun t => P (Real.cos t, Real.sin t)) :=
    hP.continuousOn.comp_continuous (by fun_prop) hcircle
  have hcQ : Continuous (fun t => Q (Real.cos t, Real.sin t)) :=
    hQ.continuousOn.comp_continuous (by fun_prop) hcircle
  have hcConnection : Continuous connection :=
    (hcP.mul Real.continuous_sin.neg).add (hcQ.mul Real.continuous_cos)
  have hiConnection : IntervalIntegrable connection volume 0 (2 * Real.pi) :=
    hcConnection.intervalIntegrable _ _
  have hstokes := Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.integral_disk_curl_local hU hD hP hQ
  have hturn := integral_angularSpeed_of_tangent_pairing ha hb haend hbend hpos
  have hcurvature :
      (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        fderiv ℝ P p (0, 1) - fderiv ℝ Q p (1, 0)) =
      -(∫ t in (0 : ℝ)..(2 * Real.pi), connection t) := by
    rw [← hstokes]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with p
    ring
  change _ + (∫ t in (0 : ℝ)..(2 * Real.pi), angular t + connection t) = _
  rw [hcurvature, intervalIntegral.integral_add hiAngular hiConnection]
  change _ + ((∫ t in (0 : ℝ)..(2 * Real.pi),
    (a t * deriv b t - b t * deriv a t) / (a t ^ 2 + b t ^ 2)) + _) = _
  rw [hturn]
  ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
