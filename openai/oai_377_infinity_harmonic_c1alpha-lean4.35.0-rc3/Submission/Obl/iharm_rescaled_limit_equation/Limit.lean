import Submission.Obl.iharm_rescaled_limit_equation.Stability

open Filter Set Topology

namespace Submission.Obl.iharm_rescaled_limit_equation

open Submission.Seed.IHarm Submission.Lib.IHarmTransform

/-- On domains exhausting the product space, the rescaled equations converge to the
space-time equation. Continuity is required only on each equation domain. -/
lemma limit_on_exhausting_domains {m : ℕ}
    {a : ℕ → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (ha : Tendsto a atTop (𝓝 0)) (hu : TendstoLocallyUniformly u g atTop)
    (hdom : ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop,
      Metric.ball (0 : EuclideanSpace ℝ (Fin m) × ℝ) K ⊆ Ω n)
    (hs : ∀ n, ContinuousOn (u n) (Ω n) ∧
      IsDirSubsolution (direction (a n)) (Ω n) (u n) ∧
      IsDirSubsolution (fun L => direction (a n) (-L)) (Ω n) (fun w => -u n w)) :
    IsSpaceTimeSolution g := by
  have hξ : TendstoLocallyUniformly (fun n => direction (E := EuclideanSpace ℝ (Fin m)) (a n))
      (direction 0) atTop := direction_tendsto ha
  have hcξ : Continuous (direction (E := EuclideanSpace ℝ (Fin m)) 0) :=
    continuous_direction.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  intro y φ hφ htouch
  let K : ℝ := ‖y‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m) × ℝ) K := by
    simp [Metric.mem_ball, dist_zero_right, K]
  have hc : ∀ᶠ n in atTop, ContinuousOn (u n)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m) × ℝ) K) := by
    filter_upwards [hdom K hK] with n hn
    exact (hs n).1.mono hn
  have hup : ∀ᶠ n in atTop, IsDirSubsolution (direction (a n))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m) × ℝ) K) (u n) := by
    filter_upwards [hdom K hK] with n hn
    exact fun z hz => (hs n).2.1 z (hn hz)
  have hlo : ∀ᶠ n in atTop, IsDirSubsolution (fun L => direction (a n) (-L))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m) × ℝ) K) (fun w => -u n w) := by
    filter_upwards [hdom K hK] with n hn
    exact fun z hz => (hs n).2.2 z (hn hz)
  have hlim := eventual_dirSubsolution_limit Metric.isOpen_ball hc
    hu.tendstoLocallyUniformlyOn hcξ hξ hup
  have hlimNeg := eventual_dirSubsolution_limit Metric.isOpen_ball
    (hc.mono fun n hn => hn.neg)
    (uniformContinuous_neg.comp_tendstoLocallyUniformly hu).tendstoLocallyUniformlyOn
    (hcξ.comp continuous_neg) (hξ.comp Neg.neg continuous_neg) hlo
  constructor
  · intro habove
    simpa only [direction, zero_mul, add_zero, spaceTimeDir] using
      hlim y hy φ hφ htouch habove
  · intro hbelow
    simpa only [direction, zero_mul, add_zero, spaceTimeDir] using
      (dirSubsolution_neg_iff.mp hlimNeg) y hy φ hφ htouch hbelow

end Submission.Obl.iharm_rescaled_limit_equation
