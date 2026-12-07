-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/Poincare/Lipschitz.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ScalarProbe.lean, DifferentialGeometry/Geometry/Measure/Area/DiskExtensionSupport.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/DistanceMoments.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/MetricTargetCompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Submission.DG.Analysis.Sobolev.Euclidean.LipschitzWitness
import Submission.DG.Analysis.Sobolev.Euclidean.Poincare
import Submission.DG.External.DeGiorgi.SobolevSpace.Approximation
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskDifferential
import Submission.DG.Geometry.Metric.InfinitesimalDistance
import Submission.DG.Geometry.Metric.Euclidean
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Measure.Area.ManifoldRademacher
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Uniform
import Submission.DG.Geometry.Measure.Area.EuclideanDisk
import Submission.DG.Analysis.Calculus.DiskTraceApproximation
import Mathlib.Analysis.InnerProductSpace.Dual
import Submission.DG.Topology.EMetricSpace.FiniteDistanceLipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
import Submission.DG.Geometry.Metric.Distance.CompactImage
import Mathlib.Topology.MetricSpace.ProperSpace
import Submission.DG.Geometry.Metric.Completeness.ConnectedComponent
import Submission.DG.Geometry.Comparison.HopfRinow.Component
import Submission.DG.Topology.LoopSpace.ManifoldComponent
import Submission.DG.Analysis.Sobolev.MetricTarget.Compactness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Poincare/Lipschitz.lean ======
section


section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_integral_sq_le_mul_integral_norm_fderiv_sq_of_lipschitz
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → ℝ} {K : ℝ≥0},
      LipschitzWith K f → HasCompactSupport f → tsupport f ⊆ Ω →
        (∫ x in Ω, f x ^ 2) ≤ C * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hP⟩ := exists_poincare_constant hd hΩ hΩbdd
  refine ⟨C ^ 2, sq_nonneg _, ?_⟩
  intro f K hf hcompact hsupport
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩbdd.measure_lt_top.ne
  have hfm : MemLp f 2 (volume.restrict Ω) :=
    (hf.continuous.memLp_of_hasCompactSupport hcompact).restrict Ω
  have hdfm : MemLp (fderiv ℝ f) 2 (volume.restrict Ω) :=
    MemLp.of_bound
      ((measurable_fderiv ℝ f).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      K (Filter.Eventually.of_forall fun x => norm_fderiv_le_of_lipschitz ℝ hf)
  obtain ⟨hw, _, hnorm⟩ := exists_memW1pWitness_fderiv_of_lipschitz hf hfm hdfm
  have hw0 : DeGiorgi.MemW01p 2 f Ω := by
    simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset
      hΩ (p := 2) (by norm_num) (by simpa using hw.memW1p) hcompact hsupport
  have hp := hP hw0 hw
  have hsq : ‖hw.memLp.toLp f‖ ^ 2 = ∫ x in Ω, f x ^ 2 := by
    rw [Lp.norm_toLp]
    exact (DifferentialGeometry.Analysis.Integration.integral_sq_eq_l2 hfm).symm
  have hgrad : ‖DeGiorgi.gradLpOfWitness hw‖ ^ 2 =
      ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 := by
    rw [DeGiorgi.gradLpOfWitness, Lp.norm_toLp, hnorm]
    rw [← eLpNorm_norm (fderiv ℝ f) hdfm.aestronglyMeasurable]
    exact (DifferentialGeometry.Analysis.Integration.integral_sq_eq_l2 hdfm.norm).symm
  have hp2 := (sq_le_sq₀ (norm_nonneg (hw.memLp.toLp f))
    (mul_nonneg hC (norm_nonneg (DeGiorgi.gradLpOfWitness hw)))).mpr hp
  rw [mul_pow, hsq, hgrad] at hp2
  exact hp2

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev

theorem exists_integral_sq_le_mul_integral_norm_fderiv_sq_complex_ball_of_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℂ → ℝ} {K : ℝ≥0},
      LipschitzWith K f → HasCompactSupport f → tsupport f ⊆ ball 0 1 →
        (∫ z in ball (0 : ℂ) 1, f z ^ 2) ≤
          C * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hball : e ⁻¹' ball (0 : ℂ) 1 = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, e.norm_map]
  have hint (q : ℂ → ℝ) :
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, q (e x)) =
        ∫ z in ball (0 : ℂ) 1, q z := by
    simpa only [hball] using e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding q (ball (0 : ℂ) 1)
  obtain ⟨C, hC, hP⟩ := Euclidean.exists_integral_sq_le_mul_integral_norm_fderiv_sq_of_lipschitz
    (d := 2) (Ω := ball 0 1) (by norm_num) isOpen_ball isBounded_ball
  refine ⟨C, hC, ?_⟩
  intro f K hf hcompact hsupport
  have hfe : LipschitzWith K (f ∘ e) := by
    simpa only [mul_one] using hf.comp e.lipschitzWith
  have hcompacte : HasCompactSupport (f ∘ e) := hcompact.comp_homeomorph e.toHomeomorph
  have hsupporte : tsupport (f ∘ e) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← hball]
    exact (tsupport_comp_subset_preimage f e.continuous).trans (preimage_mono hsupport)
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) :
      ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
    change ‖fderiv ℝ (f ∘ (e.toContinuousLinearEquiv : _ → _)) x‖ = _
    rw [e.toContinuousLinearEquiv.comp_right_fderiv]
    exact (fderiv ℝ f (e x)).opNorm_comp_linearIsometryEquiv e
  have hp := hP hfe hcompacte hsupporte
  calc
    (∫ z in ball (0 : ℂ) 1, f z ^ 2) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (f ∘ e) x ^ 2 := by
      simpa only [Function.comp_apply] using (hint (fun z => f z ^ 2)).symm
    _ ≤ C * ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖fderiv ℝ (f ∘ e) x‖ ^ 2 := hp
    _ = C * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2 := by
      rw [show (fun x => ‖fderiv ℝ (f ∘ e) x‖ ^ 2) =
        (fun x => ‖fderiv ℝ f (e x)‖ ^ 2) by
          funext x; rw [hnorm]]
      congr 1
      exact hint (fun z => ‖fderiv ℝ f z‖ ^ 2)

end DifferentialGeometry.Analysis.Sobolev

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Poincare/Lipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ScalarProbe.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem norm_fderiv_le_sqrt_metric_of_edist_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {f : ℂ → ℝ} {z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (hf : DifferentiableAt ℝ f z)
    (hbound : ∀ w, edist (f z) (f w) ≤ riemannianEDistOf g (U z) (U w))
    (v : ℂ) :
    ‖fderiv ℝ f z v‖ ≤ Real.sqrt (g.inner (U z)
      (diskMapPartial U z v) (diskMapPartial U z v)) := by
  let : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have hmetric (x y : ℝ) : riemannianEDistOf (euclideanMetric (E := ℝ)) x y = edist x y := by
    exact (IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)) x y).symm
  have h := metric_differential_le_of_edist_le g (euclideanMetric (E := ℝ))
    (L := 1) hU hf.mdifferentiableAt (fun w => by
      rw [hmetric, ENNReal.coe_one, one_mul]
      exact hbound w) v
  rw [mfderiv_eq_fderiv] at h
  change Real.sqrt ((fderiv ℝ f z v) * (fderiv ℝ f z v)) ≤ _ at h
  simpa only [← sq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, NNReal.coe_one, one_mul,
    diskMapPartial] using h

theorem fderiv_partials_sq_le_two_mul_diskMapEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {f : ℂ → ℝ} {z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (hf : DifferentiableAt ℝ f z)
    (hbound : ∀ w, edist (f z) (f w) ≤ riemannianEDistOf g (U z) (U w)) :
    (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 ≤
      2 * diskMapEnergyDensity g U z := by
  have hsq (v : ℂ) : (fderiv ℝ f z v) ^ 2 ≤
      g.inner (U z) (diskMapPartial U z v) (diskMapPartial U z v) := by
    have h := norm_fderiv_le_sqrt_metric_of_edist_le g hU hf hbound v
    have hh := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h
    rw [Real.sq_sqrt (metric_inner_self_nonneg _ _ _)] at hh
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  unfold diskMapEnergyDensity
  linarith [hsq 1, hsq Complex.I]

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem ae_fderiv_partials_sq_le_two_mul_diskMapEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {f : ℂ → ℝ} {C : ℝ≥0}
    (hU : ∀ z w, riemannianEDistOf g (U z) (U w) ≤ (C : ℝ≥0∞) * edist z w)
    (hcontract : ∀ z w, edist (f z) (f w) ≤ riemannianEDistOf g (U z) (U w)) :
    ∀ᵐ z ∂volume, (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 ≤
      2 * diskMapEnergyDensity g U z := by
  have hf : LipschitzWith C f := fun z w => (hcontract z w).trans (hU z w)
  have hmd : ∀ᵐ z ∂(volume : Measure ℂ), MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z :=
    ae_mdifferentiableAt_of_metric_lipschitz g hU
  filter_upwards [hmd, hf.ae_differentiableAt] with z hz hzf
  exact fderiv_partials_sq_le_two_mul_diskMapEnergyDensity g hz hzf (hcontract z)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ScalarProbe.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/DiskExtensionSupport.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set Metric
open DifferentialGeometry.Topology
open scoped Topology NNReal

namespace DifferentialGeometry.Geometry

private theorem norm_diskRetraction_of_one_le_norm (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖(diskRetraction z : ℂ)‖ = 1 := by
  let w : ℂ := diskRetraction z
  have hw : ‖w‖ ≤ 1 := by
    simpa only [w, Metric.mem_closedBall, dist_zero_right] using (diskRetraction z).property
  apply le_antisymm hw
  by_contra hn
  have hwlt : ‖w‖ < 1 := lt_of_not_ge hn
  have hd : z - w ≠ 0 := by
    intro he
    have hzw := sub_eq_zero.mp he
    rw [hzw] at hz
    exact (not_lt_of_ge hz) hwlt
  let t : ℝ := (1 - ‖w‖) / (2 * (‖z - w‖ + 1))
  have hden : 0 < 2 * (‖z - w‖ + 1) := by positivity
  have ht : 0 < t := div_pos (sub_pos.mpr hwlt) hden
  have htmul : t * (2 * (‖z - w‖ + 1)) = 1 - ‖w‖ := by
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have htnorm : ‖w‖ + t * ‖z - w‖ < 1 := by
    nlinarith [norm_nonneg (z - w)]
  have hy : w + t • (z - w) ∈ closedDisk := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖w + t • (z - w)‖ ≤ ‖w‖ + ‖t • (z - w)‖ := norm_add_le _ _
      _ = ‖w‖ + t * ‖z - w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ 1 := htnorm.le
  have hvar := convexProjection_variational
    (E := ℂ) ⟨0, by simp⟩ isClosed_closedBall.isComplete (convex_closedBall (0 : ℂ) 1)
    z ⟨w + t • (z - w), hy⟩
  change inner ℝ (z - w) (w + t • (z - w) - w) ≤ 0 at hvar
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvar
  exact (not_le_of_gt (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hd)))) hvar

variable {Y : Type*} [PseudoMetricSpace Y]

theorem diskExtension_dist_le_of_one_le_norm
    (u : C(closedDisk, Y)) (p : Y) {R : ℝ}
    (hboundary : ∀ θ : loopCircle, dist (u (diskBoundary θ)) p ≤ R)
    (z : ℂ) (hz : 1 ≤ ‖z‖) : dist (diskExtension u z) p ≤ R := by
  obtain ⟨θ, hθ⟩ := exists_diskBoundary_eq_of_norm_eq_one
    (norm_diskRetraction_of_one_le_norm z hz)
  have he : diskBoundary θ = diskRetraction z := Subtype.ext hθ
  change dist (u (diskRetraction z)) p ≤ R
  rw [← he]
  exact hboundary θ

theorem tsupport_diskExtension_dist_excess_subset_ball
    (u : C(closedDisk, Y)) (p : Y) {R R' : ℝ} (hRR' : R < R')
    (hboundary : ∀ θ : loopCircle, dist (u (diskBoundary θ)) p ≤ R) :
    tsupport (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) ⊆
      Metric.ball (0 : ℂ) 1 := by
  have hc : Continuous (fun z : ℂ => dist (diskExtension u z) p) :=
    (u.continuous.comp diskRetraction_lipschitz.continuous).dist continuous_const
  have hsub : tsupport (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) ⊆
      {z | R' ≤ dist (diskExtension u z) p} := by
    apply closure_minimal
    · intro z hz
      by_contra hn
      have hlt : dist (diskExtension u z) p < R' := lt_of_not_ge hn
      exact hz (max_eq_right (sub_nonpos.mpr hlt.le))
    · exact isClosed_le continuous_const hc
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hn
  have hge : 1 ≤ ‖z‖ := le_of_not_gt hn
  have hlo := hsub hz
  have hhi := diskExtension_dist_le_of_one_le_norm u p hboundary z hge
  exact (not_le_of_gt hRR') (hlo.trans hhi)

theorem hasCompactSupport_diskExtension_dist_excess
    (u : C(closedDisk, Y)) (p : Y) {R R' : ℝ} (hRR' : R < R')
    (hboundary : ∀ θ : loopCircle, dist (u (diskBoundary θ)) p ≤ R) :
    HasCompactSupport (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
  exact (tsupport_diskExtension_dist_excess_subset_ball u p hRR' hboundary).trans
    Metric.ball_subset_closedBall

theorem lipschitzWith_diskExtension_dist_excess
    (u : closedDisk → Y) (p : Y) {L : ℝ≥0}
    (hu : LipschitzWith L u) (R' : ℝ) :
    LipschitzWith L (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) := by
  have hd : LipschitzWith L (fun z : ℂ => dist (diskExtension u z) p) := by
    simpa only [one_mul, Function.comp_def] using
      (LipschitzWith.dist_left p).comp (diskExtension_lipschitz hu)
  simpa only [add_zero] using (hd.sub (LipschitzWith.const R')).max_const 0

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/DiskExtensionSupport.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/DistanceMoments.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

private theorem norm_sq_complex_dual (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  simpa [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two] using
    Complex.orthonormalBasisOneI.norm_dual L

private theorem ball_integral_eq_closedBall (f : ℂ → ℝ) :
    (∫ z in ball (0 : ℂ) 1, f z) = ∫ z in closedBall (0 : ℂ) 1, f z := by
  have hrestrict : (volume.restrict (closedBall (0 : ℂ) 1)).restrict (ball 0 1) =
      volume.restrict (closedBall (0 : ℂ) 1) :=
    Measure.restrict_eq_self_of_ae_mem ae_disk_interior
  rw [Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr ball_subset_closedBall] at hrestrict
  rw [hrestrict]

private theorem excess_sq_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 ≤ 2 * (max (a - b) 0) ^ 2 + 2 * b ^ 2 := by
  have hq : 0 ≤ max (a - b) 0 := le_max_right _ _
  have hsum : a ≤ max (a - b) 0 + b := by linarith [le_max_left (a - b) 0]
  have hsq := sq_le_sq₀ ha (add_nonneg hq hb) |>.mpr hsum
  nlinarith [sq_nonneg (max (a - b) 0 - b)]

private theorem scalar_disk_moment_bound
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ {f : ℂ → ℝ} {K : ℝ≥0}, LipschitzWith K f →
      HasCompactSupport f → tsupport f ⊆ ball 0 1 →
      (∫ z in ball (0 : ℂ) 1, f z ^ 2) ≤ C * ∫ z in ball (0 : ℂ) 1,
        ‖fderiv ℝ f z‖ ^ 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (d : C(closedDisk, ℝ)) {L : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hd : ∀ z w, edist (d z) (d w) ≤ riemannianEDistOf g (u z) (u w))
    (hd0 : ∀ z, 0 ≤ d z) {R : ℝ} (hR : 0 ≤ R)
    (hboundary : ∀ θ : loopCircle, d (diskBoundary θ) ≤ R) :
    (∫ z in closedBall (0 : ℂ) 1, diskExtension d z ^ 2) ≤
      4 * C * (∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z) +
      2 * (R + 1) ^ 2 * volume.real (closedBall (0 : ℂ) 1) := by
  let q : ℂ → ℝ := fun z => max (diskExtension d z - (R + 1)) 0
  have hdLip : LipschitzWith L d := fun z w => (hd z w).trans (hu z w)
  have hde : LipschitzWith L (diskExtension d) := diskExtension_lipschitz hdLip
  have hqeq : q = fun z => max (dist (diskExtension d z) 0 - (R + 1)) 0 := by
    funext z
    change max (d (diskRetraction z) - (R + 1)) 0 =
      max (dist (d (diskRetraction z)) 0 - (R + 1)) 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 (diskRetraction z))]
  have hb : ∀ θ : loopCircle, dist (d (diskBoundary θ)) 0 ≤ R := by
    intro θ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 _)]
    exact hboundary θ
  have hqLip : LipschitzWith L q := by
    rw [hqeq]
    exact lipschitzWith_diskExtension_dist_excess d 0 hdLip (R + 1)
  have hqcomp : HasCompactSupport q := by
    rw [hqeq]
    exact hasCompactSupport_diskExtension_dist_excess d 0 (by linarith : R < R + 1) hb
  have hqsupport : tsupport q ⊆ ball (0 : ℂ) 1 := by
    rw [hqeq]
    exact tsupport_diskExtension_dist_excess_subset_ball d 0 (by linarith : R < R + 1) hb
  have hqc : ∀ z w, edist (q z) (q w) ≤
      riemannianEDistOf g (diskExtension u z) (diskExtension u w) := by
    intro z w
    have hmax : LipschitzWith 1 (fun s : ℝ => max (s - (R + 1)) 0) := by
      simpa using ((LipschitzWith.id.sub (LipschitzWith.const (R + 1))).max_const 0)
    exact (hmax (diskExtension d z) (diskExtension d w)).trans (by
      simp only [ENNReal.coe_one, one_mul]
      exact hd (diskRetraction z) (diskRetraction w))
  have hae := ae_fderiv_partials_sq_le_two_mul_diskMapEnergyDensity g
    (diskExtension_riemannian_lipschitz g hu) hqc
  have henergy : IntegrableOn (diskMapEnergyDensity g (diskExtension u))
      (closedBall (0 : ℂ) 1) := integrable_diskMapEnergyDensity g hu
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
  have hqm : MemLp (fderiv ℝ q) 2 (volume.restrict (closedBall (0 : ℂ) 1)) :=
    MemLp.of_bound
      ((measurable_fderiv ℝ q).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      L (Eventually.of_forall fun z => norm_fderiv_le_of_lipschitz ℝ hqLip)
  have hgrad : (∫ z in closedBall (0 : ℂ) 1, ‖fderiv ℝ q z‖ ^ 2) ≤
      2 * ∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hqm.norm.integrable_sq) (henergy.const_mul 2)
    filter_upwards [ae_restrict_of_ae (s := closedBall (0 : ℂ) 1) hae] with z hz
    rwa [norm_sq_complex_dual]
  have hqp := hP hqLip hqcomp hqsupport
  rw [ball_integral_eq_closedBall, ball_integral_eq_closedBall] at hqp
  have hqintegrable : IntegrableOn (fun z => q z ^ 2) (closedBall (0 : ℂ) 1) :=
    ((hqLip.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1))
  have hdintegrable : IntegrableOn (fun z => diskExtension d z ^ 2)
      (closedBall (0 : ℂ) 1) :=
    ((hde.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1))
  have hp := integral_mono_ae hdintegrable
    ((hqintegrable.const_mul 2).add (integrable_const (2 * (R + 1) ^ 2)))
    (Eventually.of_forall fun z => excess_sq_bound (hd0 _) (by linarith : 0 ≤ R + 1))
  simp only [Pi.add_apply] at hp
  rw [integral_add (hqintegrable.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const] at hp
  have hqp' := hqp.trans (mul_le_mul_of_nonneg_left hgrad hC)
  change _ ≤ 2 * (∫ z in closedBall (0 : ℂ) 1, q z ^ 2) +
    (volume.restrict (closedBall (0 : ℂ) 1)).real univ * (2 * (R + 1) ^ 2) at hp
  simp only [Measure.restrict_apply_univ, Measure.real] at hp ⊢
  nlinarith [hqp']

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_disk_distance_moment_constant :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
        (p : M) {R : ℝ} {L : ℝ≥0}, 0 ≤ R →
        (∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) →
        (∀ θ : loopCircle, riemannianEDistOf g (u (diskBoundary θ)) p ≤ ENNReal.ofReal R) →
        (∫ z in closedBall (0 : ℂ) 1,
          (riemannianEDistOf g (diskExtension u z) p).toReal ^ 2) ≤
        C * ((∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z) +
          (R + 1) ^ 2) := by
  obtain ⟨C, hC, hP⟩ :=
    Analysis.Sobolev.exists_integral_sq_le_mul_integral_norm_fderiv_sq_complex_ball_of_lipschitz
  let V : ℝ := volume.real (closedBall (0 : ℂ) 1)
  refine ⟨4 * C + 2 * V, by dsimp [V]; positivity, ?_⟩
  intro g u p R L hR hu hb
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hedist (x y : M) : edist x y = riemannianEDistOf g x y := rfl
  have hfin : ∀ z : closedDisk, edist (u z) p ≠ ⊤ := by
    intro z
    have hpfin : edist (u (diskBoundary 0)) p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb 0)
    have hpair : edist (u z) (u (diskBoundary 0)) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) (hu z (diskBoundary 0))
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hpair, hpfin⟩)
      (edist_triangle (u z) (u (diskBoundary 0)) p)
  have hLip : LipschitzWith L (fun z : closedDisk => (edist (u z) p).toReal) :=
    EMetric.lipschitzWith_toReal_edist_comp (U := u) (L := L)
      (fun z w => hu z w) p hfin
  let d : C(closedDisk, ℝ) := ⟨fun z => (edist (u z) p).toReal, hLip.continuous⟩
  have hd : ∀ z w, edist (d z) (d w) ≤ riemannianEDistOf g (u z) (u w) := by
    intro z w
    rw [edist_dist, Real.dist_eq]
    exact EMetric.ofReal_abs_toReal_edist_sub_le_of_edist_ne_top (hfin z) (hfin w)
  have hdb : ∀ θ : loopCircle, d (diskBoundary θ) ≤ R := by
    intro θ
    change (riemannianEDistOf g (u (diskBoundary θ)) p).toReal ≤ R
    exact (ENNReal.toReal_le_toReal (hfin _) ENNReal.ofReal_ne_top).mpr (hb θ) |>.trans_eq
      (ENNReal.toReal_ofReal hR)
  have hm := scalar_disk_moment_bound hC hP g u d hu hd
    (fun _ => ENNReal.toReal_nonneg) hR hdb
  have henergy : 0 ≤ ∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension u) z := by
    apply integral_nonneg
    intro z
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg _ _ _)
      (metric_inner_self_nonneg _ _ _)) (by norm_num)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  change (∫ z in closedBall (0 : ℂ) 1,
      (riemannianEDistOf g (diskExtension u z) p).toReal ^ 2) ≤
    4 * C * (∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z) +
      2 * (R + 1) ^ 2 * V at hm
  have hmul1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hV) henergy
  have hmul2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC) (sq_nonneg (R + 1))
  nlinarith

theorem exists_disk_distance_moment_constant_of_trace :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
        (u : C(closedDisk, M)) (σ : C(loopCircle, loopCircle))
        (p : M) {R : ℝ} {L : ℝ≥0}, 0 ≤ R →
        (∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) →
        diskTrace u = γ.comp σ →
        (∀ θ : loopCircle, riemannianEDistOf g (γ θ) p ≤ ENNReal.ofReal R) →
        (∫ z in closedBall (0 : ℂ) 1,
          (riemannianEDistOf g (diskExtension u z) p).toReal ^ 2) ≤
        C * ((∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z) +
          (R + 1) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_disk_distance_moment_constant (E := E) (M := M)
  refine ⟨C, hC, ?_⟩
  intro g γ u σ p R L hR hu htrace hγ
  apply hbound g u p hR hu
  intro θ
  have hpoint : u (diskBoundary θ) = γ (σ θ) :=
    congrArg (fun v : freeLoop M => v θ) htrace
  rw [hpoint]
  exact hγ (σ θ)

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem integrable_disk_distance_sq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (p : M) {L : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hfinite : ∃ z : closedDisk, riemannianEDistOf g (u z) p ≠ ⊤) :
    IntegrableOn (fun z : ℂ =>
      (riemannianEDistOf g (diskExtension u z) p).toReal ^ 2)
      (closedBall (0 : ℂ) 1) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  obtain ⟨z₀, hz₀⟩ := hfinite
  have hf : ∀ z : closedDisk, edist (u z) p ≠ ⊤ := by
    intro z
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) (hu z z₀), hz₀⟩)
      (edist_triangle (u z) (u z₀) p)
  have hd : LipschitzWith L (fun z : closedDisk => (edist (u z) p).toReal) :=
    EMetric.lipschitzWith_toReal_edist_comp (U := u) (L := L) (fun z w => hu z w) p hf
  exact ((diskExtension_lipschitz hd).continuous.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem lintegral_disk_distance_sq_eq_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (p : M) {L : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hfinite : ∃ z : closedDisk, riemannianEDistOf g (u z) p ≠ ⊤) :
    (∫⁻ z in closedBall (0 : ℂ) 1,
      riemannianEDistOf g (diskExtension u z) p ^ 2) =
      ENNReal.ofReal (∫ z in closedBall (0 : ℂ) 1,
        (riemannianEDistOf g (diskExtension u z) p).toReal ^ 2) := by
  obtain ⟨z₀, hz₀⟩ := hfinite
  have hf : ∀ z : closedDisk, riemannianEDistOf g (u z) p ≠ ⊤ := by
    intro z
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) (hu z z₀), hz₀⟩)
      (riemannianEDistOf_triangle g (u z) (u z₀) p)
  calc
    _ = ∫⁻ z in closedBall (0 : ℂ) 1,
        ENNReal.ofReal ((riemannianEDistOf g (diskExtension u z) p).toReal ^ 2) := by
      apply lintegral_congr
      intro z
      have hfin : riemannianEDistOf g (diskExtension u z) p ≠ ⊤ := hf (diskRetraction z)
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal
      (integrable_disk_distance_sq g u p hu ⟨z₀, hz₀⟩)
      (Eventually.of_forall fun _ => sq_nonneg _)).symm

theorem exists_uniform_disk_distance_moment_bound_of_energy_le
    {ι : Type*} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (u : ι → C(closedDisk, M)) (p : M) {R A : ℝ}
    (hR : 0 ≤ R)
    (hγ : ∀ θ : loopCircle, riemannianEDistOf g (γ θ) p ≤ ENNReal.ofReal R)
    (hu : ∀ i, ∃ L : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u i z) (u i w) ≤ (L : ℝ≥0∞) * edist z w)
    (ht : ∀ i, ∃ σ : C(loopCircle, loopCircle), diskTrace (u i) = γ.comp σ)
    (he : ∀ i, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u i)) z) ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      (∫ z in closedBall (0 : ℂ) 1,
        (riemannianEDistOf g (diskExtension (u i) z) p).toReal ^ 2) ≤ B := by
  obtain ⟨C, hC, hc⟩ := exists_disk_distance_moment_constant_of_trace (E := E) (M := M)
  refine ⟨C * (max A 0 + (R + 1) ^ 2),
    mul_nonneg hC (add_nonneg (le_max_right A 0) (sq_nonneg _)), ?_⟩
  intro i
  obtain ⟨L, hL⟩ := hu i
  obtain ⟨σ, hσ⟩ := ht i
  exact (hc g γ (u i) σ p hR hL hσ hγ).trans
    (mul_le_mul_of_nonneg_left (add_le_add ((he i).trans (le_max_left A 0)) le_rfl) hC)

theorem exists_uniform_disk_distance_sq_lintegral_bound_of_energy_le
    {ι : Type*} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (u : ι → C(closedDisk, M)) (p : M) {R A : ℝ}
    (hR : 0 ≤ R)
    (hγ : ∀ θ : loopCircle, riemannianEDistOf g (γ θ) p ≤ ENNReal.ofReal R)
    (hu : ∀ i, ∃ L : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u i z) (u i w) ≤ (L : ℝ≥0∞) * edist z w)
    (ht : ∀ i, ∃ σ : C(loopCircle, loopCircle), diskTrace (u i) = γ.comp σ)
    (he : ∀ i, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u i)) z) ≤ A) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ i,
      (∫⁻ z in closedBall (0 : ℂ) 1,
        riemannianEDistOf g (diskExtension (u i) z) p ^ 2) ≤ B := by
  obtain ⟨B, -, hB⟩ :=
    exists_uniform_disk_distance_moment_bound_of_energy_le g γ u p hR hγ hu ht he
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  intro i
  obtain ⟨L, hL⟩ := hu i
  obtain ⟨σ, hσ⟩ := ht i
  have hpoint : u i (diskBoundary 0) = γ (σ 0) :=
    congrArg (fun v : freeLoop M => v 0) hσ
  have hfin : riemannianEDistOf g (u i (diskBoundary 0)) p ≠ ⊤ := by
    rw [hpoint]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hγ (σ 0))
  rw [lintegral_disk_distance_sq_eq_integral g (u i) p hL ⟨diskBoundary 0, hfin⟩]
  exact ENNReal.ofReal_le_ofReal (hB i)

theorem exists_uniform_disk_distance_sq_lintegral_bound_of_trace
    {ι : Type*} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (u : ι → C(closedDisk, M)) {A : ℝ}
    (hu : ∀ i, ∃ L : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u i z) (u i w) ≤ (L : ℝ≥0∞) * edist z w)
    (ht : ∀ i, ∃ σ : C(loopCircle, loopCircle), diskTrace (u i) = γ.comp σ)
    (he : ∀ i, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u i)) z) ≤ A) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ i,
      (∫⁻ z in closedBall (0 : ℂ) 1,
        riemannianEDistOf g (diskExtension (u i) z) (γ 0) ^ 2) ≤ B := by
  obtain ⟨R, hR, hγ⟩ := exists_uniform_riemannianEDistOf_bound_on_loop g γ
  exact exists_uniform_disk_distance_sq_lintegral_bound_of_energy_le
    g γ u (γ 0) hR hγ hu ht he

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

omit [T3Space M] in
private theorem disk_distance_ne_top
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (p : M) {L : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hfinite : ∃ z : closedDisk, riemannianEDistOf g (u z) p ≠ ⊤) :
    ∀ z : closedDisk, riemannianEDistOf g (u z) p ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hfinite
  intro z
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) (hu z z₀), hz₀⟩)
    (riemannianEDistOf_triangle g (u z) (u z₀) p)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lipschitzWith_disk_distance
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (p : M) {L : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hfinite : ∃ z : closedDisk, riemannianEDistOf g (u z) p ≠ ⊤) :
    LipschitzWith L (fun z : ℂ => (riemannianEDistOf g (diskExtension u z) p).toReal) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hf := disk_distance_ne_top g u p hu hfinite
  have hd : LipschitzWith L (fun z : closedDisk => (edist (u z) p).toReal) :=
    EMetric.lipschitzWith_toReal_edist_comp (U := u) (L := L) (fun z w => hu z w) p hf
  exact diskExtension_lipschitz hd

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem integral_norm_fderiv_disk_distance_sq_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    (p : M) {L : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hfinite : ∃ z : closedDisk, riemannianEDistOf g (u z) p ≠ ⊤) :
    (∫ z in closedBall (0 : ℂ) 1,
      ‖fderiv ℝ (fun w : ℂ => (riemannianEDistOf g (diskExtension u w) p).toReal) z‖ ^ 2) ≤
      2 * ∫ z in closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let f : ℂ → ℝ := fun z => (riemannianEDistOf g (diskExtension u z) p).toReal
  have hfin := disk_distance_ne_top g u p hu hfinite
  have hcontract : ∀ z w, edist (f z) (f w) ≤
      riemannianEDistOf g (diskExtension u z) (diskExtension u w) := by
    intro z w
    rw [edist_dist, Real.dist_eq]
    change ENNReal.ofReal |(edist (u (diskRetraction z)) p).toReal -
      (edist (u (diskRetraction w)) p).toReal| ≤
        edist (u (diskRetraction z)) (u (diskRetraction w))
    exact EMetric.ofReal_abs_toReal_edist_sub_le_of_edist_ne_top
      (x := u (diskRetraction z)) (y := u (diskRetraction w)) (p := p)
      (hfin (diskRetraction z)) (hfin (diskRetraction w))
  have hae := ae_fderiv_partials_sq_le_two_mul_diskMapEnergyDensity g
    (diskExtension_riemannian_lipschitz g hu) hcontract
  have hLip := lipschitzWith_disk_distance g u p hu hfinite
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
  have hfm : MemLp (fderiv ℝ f) 2 (volume.restrict (closedBall (0 : ℂ) 1)) :=
    MemLp.of_bound
      ((measurable_fderiv ℝ f).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      L (Eventually.of_forall fun z => norm_fderiv_le_of_lipschitz ℝ hLip)
  have he := integrable_diskMapEnergyDensity g hu
  rw [← integral_const_mul]
  apply integral_mono_ae hfm.norm.integrable_sq (he.const_mul 2)
  filter_upwards [ae_restrict_of_ae (s := closedBall (0 : ℂ) 1) hae] with z hz
  have hnorm : ‖fderiv ℝ f z‖ ^ 2 =
      (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 := by
    simpa [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two] using
      Complex.orthonormalBasisOneI.norm_dual (fderiv ℝ f z)
  rwa [hnorm]

theorem exists_uniform_disk_distance_moment_bound_at_point
    {ι : Type*} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (u : ι → C(closedDisk, M)) (p : M)
    (hp : riemannianEDistOf g (γ 0) p ≠ ⊤) {A : ℝ}
    (hu : ∀ i, ∃ L : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u i z) (u i w) ≤ (L : ℝ≥0∞) * edist z w)
    (ht : ∀ i, ∃ σ : C(loopCircle, loopCircle), diskTrace (u i) = γ.comp σ)
    (he : ∀ i, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u i)) z) ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      (∫ z in closedBall (0 : ℂ) 1,
        (riemannianEDistOf g (diskExtension (u i) z) p).toReal ^ 2) ≤ B := by
  obtain ⟨R, hR, hγ⟩ := exists_uniform_riemannianEDistOf_bound_on_loop g γ
  let S : ℝ := R + (riemannianEDistOf g (γ 0) p).toReal
  have hS : 0 ≤ S := add_nonneg hR ENNReal.toReal_nonneg
  have hγp : ∀ θ : loopCircle, riemannianEDistOf g (γ θ) p ≤ ENNReal.ofReal S := by
    intro θ
    calc
      riemannianEDistOf g (γ θ) p ≤
          riemannianEDistOf g (γ θ) (γ 0) + riemannianEDistOf g (γ 0) p :=
        riemannianEDistOf_triangle g (γ θ) (γ 0) p
      _ ≤ ENNReal.ofReal R + riemannianEDistOf g (γ 0) p := add_le_add (hγ θ) le_rfl
      _ = ENNReal.ofReal S := by
        rw [show S = R + (riemannianEDistOf g (γ 0) p).toReal from rfl,
          ENNReal.ofReal_add hR ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp]
  exact exists_uniform_disk_distance_moment_bound_of_energy_le g γ u p hS hγp hu ht he

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/DistanceMoments.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/MetricTargetCompactness.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Sobolev
  (exists_aemeasurable_ae_tendsto_subseq_complex_of_dist_energy_bounded)
open scoped Bundle Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry

private theorem integral_openDisk_eq_closedDisk (F : ℂ → ℝ) :
    (∫ z in ball (0 : ℂ) 1, F z) = ∫ z in closedBall (0 : ℂ) 1, F z := by
  have hrestrict : (volume.restrict (closedBall (0 : ℂ) 1)).restrict (ball 0 1) =
      volume.restrict (closedBall (0 : ℂ) 1) :=
    Measure.restrict_eq_self_of_ae_mem ae_disk_interior
  rw [Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr ball_subset_closedBall] at hrestrict
  rw [hrestrict]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_aemeasurable_ae_tendsto_subseq_of_disk_energy_bounded
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M)) {A : ℝ}
    (hLip : ∀ n, ∃ L : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (L : ℝ≥0∞) * edist z w)
    (htrace : ∀ n, ∃ σ : C(loopCircle, loopCircle), diskTrace (u n) = γ.comp σ)
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A) :
    let : MeasurableSpace M := borel M
    ∃ (φ : ℕ → ℕ) (v : ℂ → M), StrictMono φ ∧
      AEMeasurable v (volume.restrict (ball (0 : ℂ) 1)) ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
        Tendsto (fun n => diskExtension (u (φ n)) z) atTop (𝓝 (v z)) := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let p₀ : C := connectedComponentPoint (I := 𝓘(ℝ, E)) (γ 0)
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) (γ 0)
  let : SigmaCompactSpace C := sigmaCompactSpace_connectedComponent_of_riemannianMetric g (γ 0)
  let : IsManifold 𝓘(ℝ, E) 1 C :=
    IsManifold.of_le (I := 𝓘(ℝ, E)) (M := C) (n := ∞) (by decide)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let eC : EMetricSpace C := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) C
  let : EMetricSpace C := eC
  let mC : MetricSpace C := EMetricSpace.toMetricSpace
    (fun x y : C => DifferentialGeometry.Analysis.edist_ne_top_of_preconnected x y)
  let : MetricSpace C := mC
  let : UniformSpace C := mC.toUniformSpace
  have hedist (x y : C) : edist x y = riemannianEDistOf g (x : M) (y : M) :=
    Metric.edistOf_restrictOpen_connCompOpen g (γ 0) x y
  have hdist (x y : C) : dist x y = (riemannianEDistOf g (x : M) (y : M)).toReal := by
    rw [dist_edist, hedist]
  let : ProperSpace C := by
    apply ProperSpace.of_isCompact_closedBall_of_le (α := C) 0
    intro q r hr
    have heq : closedBall q r = {x : C |
        riemannianEDistOf g (q : M) (x : M) ≤ ENNReal.ofReal r} := by
      ext x
      change dist x q ≤ r ↔ _
      rw [hdist, riemannianEDistOf_comm g (x : M) (q : M)]
      exact (ENNReal.le_ofReal_iff_toReal_le
        (by rw [← hedist]; exact edist_ne_top _ _) hr).symm
    rw [heq]
    exact hg.isCompact_intrinsicClosedBall_connectedComponent g (γ 0) q r
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq C
  have ht := htrace
  choose σ hσ using ht
  let uC : ℕ → C(closedDisk, C) := fun n => diskInLoopComponent γ (σ n) (u n) (hσ n)
  let U : ℕ → ℂ → C := fun n => diskExtension (uC n)
  have hU (n : ℕ) (z : ℂ) : (U n z : M) = diskExtension (u n) z := rfl
  have hprobe (n i : ℕ) : (fun z => dist (U n z) (a i)) =
      (fun z => (riemannianEDistOf g (diskExtension (u n) z) (a i : M)).toReal) := by
    funext z
    rw [hdist, hU]
  have hanchor (i : ℕ) : riemannianEDistOf g (γ 0) (a i : M) ≠ ⊤ := by
    change riemannianEDistOf g (p₀ : M) (a i : M) ≠ ⊤
    rw [← hedist]
    exact edist_ne_top _ _
  have hfinite (n i : ℕ) : ∃ z : closedDisk, riemannianEDistOf g (u n z) (a i : M) ≠ ⊤ := by
    refine ⟨diskBoundary 0, ?_⟩
    change riemannianEDistOf g (uC n (diskBoundary 0) : M) (a i : M) ≠ ⊤
    rw [← hedist]
    exact edist_ne_top _ _
  have hULip : ∀ n i, ∃ L : ℝ≥0, LipschitzWith L (fun z => dist (U n z) (a i)) := by
    intro n i
    obtain ⟨L, hL⟩ := hLip n
    refine ⟨L, ?_⟩
    rw [hprobe]
    exact lipschitzWith_disk_distance g (u n) (a i : M) hL (hfinite n i)
  have hmoment : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∫ z in closedBall (0 : ℂ) 1,
        (riemannianEDistOf g (diskExtension (u n) z) (a i : M)).toReal ^ 2) ≤ B :=
    fun i => exists_uniform_disk_distance_moment_bound_at_point g γ u (a i : M)
      (hanchor i) hLip htrace henergy
  choose B hBnonneg hB using hmoment
  have hA : ∀ n i, (∫ z in ball (0 : ℂ) 1, dist (U n z) (a i) ^ 2) ≤ B i := by
    intro n i
    have heq : (fun z => dist (U n z) (a i) ^ 2) =
        (fun z => (riemannianEDistOf g (diskExtension (u n) z) (a i : M)).toReal ^ 2) :=
      funext fun z => congrArg (fun t : ℝ => t ^ 2) (congrFun (hprobe n i) z)
    rw [heq]
    rw [integral_openDisk_eq_closedDisk]
    exact hB i n
  have hD : ∀ n i, (∫ z in ball (0 : ℂ) 1,
      ‖fderiv ℝ (fun w => dist (U n w) (a i)) z‖ ^ 2) ≤ 2 * A := by
    intro n i
    obtain ⟨L, hL⟩ := hLip n
    rw [hprobe, integral_openDisk_eq_closedDisk]
    exact (integral_norm_fderiv_disk_distance_sq_le g (u n) (a i : M)
      hL (hfinite n i)).trans (mul_le_mul_of_nonneg_left (henergy n) (by norm_num))
  obtain ⟨φ, v, hφ, hvm, hv⟩ :=
    exists_aemeasurable_ae_tendsto_subseq_complex_of_dist_energy_bounded
      ha U hULip hA hD
  refine ⟨φ, fun z => (v z : M), hφ, ?_, ?_⟩
  · exact measurable_subtype_coe.comp_aemeasurable hvm
  · filter_upwards [hv] with z hz
    exact (continuous_subtype_val.tendsto (v z)).comp hz

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/MetricTargetCompactness.lean ======
