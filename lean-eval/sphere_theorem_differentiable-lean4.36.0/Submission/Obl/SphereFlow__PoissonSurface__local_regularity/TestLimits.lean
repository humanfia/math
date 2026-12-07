import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.WeakH2
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.WeakCompactness

open Set MeasureTheory Filter
open scoped Topology Convolution

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

theorem compact_continuous_norm_bound
    {V : Type*} [NormedAddCommGroup V] {f : R2 → V}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hfc.isCompact_range hf).isBounded.subset_closedBall 0
  have hb (x : R2) : ‖f x‖ ≤ C := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hC (mem_range_self x)
  exact ⟨C, (norm_nonneg _).trans (hb 0), hb⟩

/-- An even smoothing kernel is self-adjoint in the integral pairing. -/
theorem mollify_pairing {u K ψ : R2 → ℝ} (hu : Integrable u)
    (hK : Continuous K) (hKc : HasCompactSupport K) (hKneg : ∀ x, K (-x) = K x)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, mollify volume K u x * ψ x = ∫ y, u y * mollify volume K ψ y := by
  obtain ⟨C, hC0, hC⟩ := compact_continuous_norm_bound hψ hψc
  have hKi : Integrable K := hK.integrable_of_hasCompactSupport hKc
  have hi : Integrable (fun p : R2 × R2 => (u p.2 * K (p.1 - p.2)) * ψ p.1)
      (volume.prod volume) :=
    (hu.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hKi).mul_bdd
      (hψ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hC p.1)
  have hs (x y : R2) : K (y - x) = K (x - y) := by
    rw [← neg_sub x y, hKneg]
  calc
    ∫ x, mollify volume K u x * ψ x = ∫ x, ∫ y, (u y * K (x - y)) * ψ x := by
      simp only [mollify, integral_mul_const]
    _ = ∫ y, ∫ x, (u y * K (x - y)) * ψ x := integral_integral_swap hi
    _ = ∫ y, u y * mollify volume K ψ y := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [mollify, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hs x y]
      ring

theorem mollify_uniform_approximation {ψ : R2 → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ x : R2,
      |mollify volume (mollA ε) ψ x - ψ x| ≤ C * ε := by
  obtain ⟨L, hL0, hL⟩ := compact_continuous_norm_bound
    (hψ.continuous_fderiv (by simp)) (hψc.fderiv ℝ)
  refine ⟨2 * L, by positivity, ?_⟩
  intro ε hε x
  have hs : Function.support (mollA ε) ⊆ Metric.ball 0 (2 * ε) :=
    (subset_tsupport _).trans ((mollA_tsupport hε).trans
      (Metric.closedBall_subset_ball (by linarith)))
  have hlocal (y : R2) (hy : y ∈ Metric.ball x (2 * ε)) :
      dist (ψ y) (ψ x) ≤ 2 * L * ε := by
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hψ.differentiable (by simp) z) (fun z _ => hL z)
      convex_univ (mem_univ x) (mem_univ y)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [dist_eq_norm]
    calc
      _ ≤ L * ‖y - x‖ := hh
      _ ≤ L * (2 * ε) := mul_le_mul_of_nonneg_left hy.le hL0
      _ = _ := by ring
  have hh := dist_convolution_le (show 0 ≤ 2 * L * ε by positivity) hs
    (mollA_nonneg ε) (mollA_integral hε) hψ.continuous.aestronglyMeasurable hlocal
  simpa only [convolution_lsmul_swap, smul_eq_mul, mul_comm, mollify,
    dist_eq_norm, Real.norm_eq_abs] using hh

set_option maxHeartbeats 20000000 in
/-- Mollification converges in the pairing with every smooth compact test,
even when the function being smoothed is only integrable. -/
theorem mollify_pairing_tendsto {u ψ : R2 → ℝ} (hu : Integrable u)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hεpos : ∀ n, 0 < ε n) :
    Tendsto (fun n => ∫ x, mollify volume (mollA (ε n)) u x * ψ x)
      atTop (𝓝 (∫ x, u x * ψ x)) := by
  obtain ⟨C, hC0, hC⟩ := mollify_uniform_approximation hψ hψc
  obtain ⟨M, hM0, hM⟩ := compact_continuous_norm_bound hψ.continuous hψc
  have hψi : Integrable (fun x => u x * ψ x) :=
    hu.mul_bdd hψ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have hm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollify volume (mollA (ε n)) ψ) :=
    contDiff_mollify (mollA_smooth _) (mollA_hcs (hεpos n)) hψ.continuous.locallyIntegrable
  have hmi (n : ℕ) : Integrable (fun x => u x * mollify volume (mollA (ε n)) ψ x) := by
    have hmc : HasCompactSupport (mollify volume (mollA (ε n)) ψ) := by
      have h := hψc.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (mollA_hcs (hεpos n))
      exact h
    obtain ⟨D, hD0, hD⟩ := compact_continuous_norm_bound (hm n).continuous hmc
    exact hu.mul_bdd (hm n).continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have hbound (n : ℕ) :
      |(∫ x, mollify volume (mollA (ε n)) u x * ψ x) - ∫ x, u x * ψ x| ≤
        C * ε n * ∫ x, |u x| := by
    rw [mollify_pairing hu (mollA_smooth _).continuous (mollA_hcs (hεpos n))
      (mollA_even _) hψ.continuous hψc, ← integral_sub (hmi n) hψi]
    have hi : Integrable (fun x => |u x| * (C * ε n)) := by
      simpa only [Real.norm_eq_abs] using hu.norm.mul_const (C * ε n)
    calc
      _ ≤ ∫ x, |u x| * (C * ε n) := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le hi
        filter_upwards [] with x
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _ (hεpos n) x) (abs_nonneg _)
      _ = _ := by rw [integral_mul_const]; ring
  have hzero : Tendsto (fun n => C * ε n * ∫ x, |u x|) atTop (𝓝 0) := by
    simpa using (hε.const_mul C).mul_const (∫ x, |u x|)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [hzero.eventually (gt_mem_nhds hδ)] with n hn
  simpa only [Real.dist_eq] using (hbound n).trans_lt hn

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
