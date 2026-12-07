-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Pullback/Coercivity.lean, DifferentialGeometry/Geometry/HarmonicMap/WeakGradientBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.CompactDerivative
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Retraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/Coercivity.lean ======
section


noncomputable section
open Manifold Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem norm_sq_le_pullbackMetricCoefficients_of_fixed_derivative
    (g : SmoothRiemannianMetric I M) {Φ : M → F} {r : F → M} {y : F}
    (hΦ : MDifferentiableAt I 𝓘(ℝ, F) Φ (r y))
    (hr : MDifferentiableAt 𝓘(ℝ, F) I r y) {C : ℝ≥0}
    (hC : ∀ v : TangentSpace I (r y),
      ‖(mfderiv I 𝓘(ℝ, F) Φ (r y) v : F)‖ ≤ C * Real.sqrt (g.inner (r y) v v))
    {v : F} (hv : fderiv ℝ (Φ ∘ r) y v = v) :
    ‖v‖ ^ 2 ≤ (C : ℝ) ^ 2 * pullbackMetricCoefficients g r y v v := by
  have hchain : fderiv ℝ (Φ ∘ r) y =
      (mfderiv I 𝓘(ℝ, F) Φ (r y)).comp (mfderiv 𝓘(ℝ, F) I r y) := by
    have h := mfderiv_comp y hΦ hr
    rw [mfderiv_eq_fderiv] at h
    apply ContinuousLinearMap.ext
    intro w
    have hw := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (r y))
      (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using! hw
  have hnorm := hC (mfderiv 𝓘(ℝ, F) I r y v)
  have heq : (mfderiv I 𝓘(ℝ, F) Φ (r y)) (mfderiv 𝓘(ℝ, F) I r y v) = v := by
    rw [hchain] at hv
    exact hv
  rw [heq] at hnorm
  have hs := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
  simpa only [mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g (r y) _),
    pullbackMetricCoefficients_apply] using hs

theorem exists_norm_sq_le_pullbackMetricCoefficients_of_fixed_derivative
    [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {Φ : M → F}
    (hΦ : ContMDiff I 𝓘(ℝ, F) 1 Φ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (r : F → M) (y : F),
      MDifferentiableAt 𝓘(ℝ, F) I r y → ∀ v : F,
      fderiv ℝ (Φ ∘ r) y v = v →
        ‖v‖ ^ 2 ≤ (C : ℝ) ^ 2 * pullbackMetricCoefficients g r y v v := by
  obtain ⟨B, hB⟩ := exists_metric_mfderiv_bound g hΦ
  refine ⟨B + 1, by positivity, ?_⟩
  intro r y hr v hv
  apply norm_sq_le_pullbackMetricCoefficients_of_fixed_derivative g
    (hΦ.mdifferentiableAt one_ne_zero) hr _ hv
  intro w
  exact (hB (r y) w).trans
    (mul_le_mul_of_nonneg_right (by simp) (Real.sqrt_nonneg _))

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/Coercivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/WeakGradientBound.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι]

theorem exists_weak_gradient_norm_sq_le_pullback_metric_on_ball
    (g : SmoothRiemannianMetric I M) {Φ : M → EuclideanSpace ℝ ι}
    (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ Φ)
    {r : EuclideanSpace ℝ ι → M} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ ι) I ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen Ω → ∀ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
        (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω),
      (∀ᵐ x ∂volume.restrict Ω, f x ∈ range Φ) →
      ∀ (c : EuclideanSpace ℝ (Fin d)) (a : ℝ), Metric.closedBall c a ⊆ Ω →
      ∀ j : Fin d, ∀ᵐ x ∂volume.restrict (Metric.ball c a),
        ‖(WithLp.toLp 2 (fun i => (hf i).weakGrad x j) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
          (C : ℝ) ^ 2 * pullbackMetricCoefficients g r (f x)
            (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)) := by
  obtain ⟨C, hC, hnorm⟩ := exists_norm_sq_le_pullbackMetricCoefficients_of_fixed_derivative
    g (hΦ.of_le (by simp))
  refine ⟨C, hC, ?_⟩
  intro d Ω hΩ f hf hfK c a hball j
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hR : ContDiffOn ℝ ∞ (Φ ∘ r) U := (hΦ.comp_contMDiffOn hr).contDiffOn
  have hfix : ∀ y ∈ range Φ, (Φ ∘ r) y = y := by
    rintro y ⟨p, rfl⟩
    exact congrArg Φ (hleft p)
  have hgrad :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.weakGrad_fixed_by_fderiv_retraction_on_ball
      hK hU hΦU (Φ ∘ r) hR hfix hΩ hf hfK hball j
  have hfKB : ∀ᵐ x ∂volume.restrict (Metric.ball c a), f x ∈ range Φ :=
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hball) hfK
  filter_upwards [hgrad, hfKB] with x hx hxK
  exact hnorm r (f x)
    ((hr.contMDiffAt (hU.mem_nhds (hΦU hxK))).mdifferentiableAt (by simp)) _ hx

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/WeakGradientBound.lean ======
