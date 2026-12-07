-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/CompactPlaneEnergy.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Subsets.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/BoundaryCap.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundaryEnergy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Submission.DG.Analysis.Integration.Lp.QuadraticDomination
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Composition
import Submission.DG.Geometry.Metric.Pullback.Retraction
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.LocalComparison
import Submission.DG.Topology.MetricSpace.LipschitzExtension
import Submission.DG.Analysis.Integration.BallBoundary
import Submission.DG.Analysis.Sobolev.Euclidean.Replacement.BoundaryCap
import Submission.DG.Topology.LoopSpace.AffineLift
import Submission.DG.Analysis.Sobolev.Euclidean.Trace.Crosscut
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Rotation
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.EmbeddedSequence
import Submission.DG.Analysis.Asymptotics.LimsupDecay

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/CompactPlaneEnergy.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [SecondCountableTopology F]

private theorem memLp_fderiv_apply_of_lipschitz_of_isCompact
    {q : ℂ → F} {L : ℝ≥0} (hq : LipschitzWith L q)
    {s : Set ℂ} (hs : IsCompact s) (w : ℂ) :
    MemLp (fun z => fderiv ℝ q z w) 2 (volume.restrict s) := by
  borelize F
  let : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_ne_top
  apply MemLp.of_bound (measurable_fderiv_apply_const ℝ q w).aestronglyMeasurable
    ((L : ℝ) * ‖w‖)
  exact Eventually.of_forall fun z =>
    ((fderiv ℝ q z).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq) (norm_nonneg w))

theorem exists_uniform_integral_plane_quadratic_bound_of_isCompact
    {K : Set F} (hK : IsCompact K) (A : F → F →L[ℝ] F →L[ℝ] ℝ)
    (hA : ContinuousOn A K) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ (∀ y ∈ K, ‖A y‖ ≤ Λ) ∧
      ∀ (q : ℂ → F) (L : ℝ≥0), LipschitzWith L q →
      ∀ (s : Set ℂ), IsCompact s → MapsTo q s K →
        IntegrableOn (fun z =>
          (A (q z) (fderiv ℝ q z 1) (fderiv ℝ q z 1) +
            A (q z) (fderiv ℝ q z Complex.I) (fderiv ℝ q z Complex.I)) / 2) s ∧
        IntegrableOn (fun z =>
          (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) s ∧
        |∫ z in s,
          (A (q z) (fderiv ℝ q z 1) (fderiv ℝ q z 1) +
            A (q z) (fderiv ℝ q z Complex.I) (fderiv ℝ q z Complex.I)) / 2| ≤
          Λ * ∫ z in s, (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2 := by
  have hnorm : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hnorm).bddAbove
  let Λ := max 0 R
  have hAK : ∀ y ∈ K, ‖A y‖ ≤ Λ := fun y hy =>
    (hR (mem_image_of_mem (fun y => ‖A y‖) hy)).trans (le_max_right 0 R)
  refine ⟨Λ, le_max_left 0 R, hAK, ?_⟩
  intro q L hq s hs hqK
  have ha := memLp_fderiv_apply_of_lipschitz_of_isCompact hq hs (1 : ℂ)
  have hb := memLp_fderiv_apply_of_lipschitz_of_isCompact hq hs Complex.I
  have hcomp : ContinuousOn (fun z => A (q z)) s :=
    hA.comp hq.continuous.continuousOn hqK
  have hmeas (v w : F) :
      AEStronglyMeasurable (fun z => A (q z) v w) (volume.restrict s) :=
    ((hcomp.clm_apply continuousOn_const).clm_apply continuousOn_const).integrableOn_compact hs
      |>.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume.restrict s, ‖A (q z)‖ ≤ Λ := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
    exact hAK (q z) (hqK hz)
  have hia := integrable_bilinear_of_apply_aestronglyMeasurable
    (fun z => A (q z)) hmeas hbound ha ha
  have hib := integrable_bilinear_of_apply_aestronglyMeasurable
    (fun z => A (q z)) hmeas hbound hb hb
  have hsa := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hsb := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  refine ⟨(hia.add hib).div_const 2, (hsa.add hsb).div_const 2, ?_⟩
  simpa only [Real.norm_eq_abs] using
    norm_integral_quadratic_add_div_two_le (fun z => A (q z)) hmeas hbound ha hb

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/CompactPlaneEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Subsets.lean ======
section


noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

section Retraction

variable [T3Space M]

theorem diskMapEnergyDensity_ae_eq_pullback_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (K : ℝ≥0∞) * edist x y) :
    diskMapEnergyDensity g u =ᵐ[volume] fun z =>
      (pullbackMetricCoefficients g r (Φ (u z))
          (fderiv ℝ (Φ ∘ u) z 1) (fderiv ℝ (Φ ∘ u) z 1) +
        pullbackMetricCoefficients g r (Φ (u z))
          (fderiv ℝ (Φ ∘ u) z Complex.I) (fderiv ℝ (Φ ∘ u) z Complex.I)) / 2 := by
  filter_upwards [ae_mdifferentiableAt_of_riemannian_lipschitz g hu] with z hz
  have hΦz : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (u z) :=
    hΦ.mdifferentiableAt one_ne_zero
  have hrz : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (Φ (u z)) :=
    ((hr (Φ (u z)) (hΦN (mem_range_self (u z)))).contMDiffAt
      (hN.mem_nhds (hΦN (mem_range_self (u z))))).mdifferentiableAt one_ne_zero
  rw [pullbackMetricCoefficients_comp_fderiv_of_leftInverse g hΦz hrz hleft hz,
    pullbackMetricCoefficients_comp_fderiv_of_leftInverse g hΦz hrz hleft hz]
  rfl

end Retraction

variable [T2Space M] [CompactSpace M] [CompleteSpace F]

theorem exists_integral_norm_fderiv_comp_diskExtension_sq_le_on_subsets
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : closedDisk → M) (K : ℝ≥0),
      (∀ x y, riemannianEDistOf g (u x) (u y) ≤ (K : ℝ≥0∞) * edist x y) →
      LipschitzWith (C * K) (Φ ∘ diskExtension u) ∧
      ∀ (S : Set ℂ), S ⊆ closedBall (0 : ℂ) 1 →
        IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ diskExtension u) z‖ ^ 2) S ∧
        IntegrableOn (diskMapEnergyDensity g (diskExtension u)) S ∧
        (∫ z in S, ‖fderiv ℝ (Φ ∘ diskExtension u) z‖ ^ 2) ≤
          4 * (C : ℝ) ^ 2 * ∫ z in S, diskMapEnergyDensity g (diskExtension u) z := by
  obtain ⟨C, hC, hpoint⟩ := exists_lipschitzWith_comp_and_ae_norm_fderiv_sq_le g hΦ
  refine ⟨C, hC, fun u K hu => ?_⟩
  obtain ⟨hLip, hpointu⟩ := hpoint (diskExtension u) K (diskExtension_riemannian_lipschitz g hu)
  refine ⟨hLip, fun S hSD => ?_⟩
  have he : IntegrableOn (diskMapEnergyDensity g (diskExtension u)) S :=
    (integrable_diskMapEnergyDensity g hu).mono_set hSD
  have hi : IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ diskExtension u) z‖ ^ 2) S := by
    apply (he.const_mul (4 * (C : ℝ) ^ 2)).mono'
      ((measurable_fderiv ℝ (Φ ∘ diskExtension u)).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae (s := S) hpointu] with z hz
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hz
  refine ⟨hi, he, ?_⟩
  simpa only [integral_const_mul] using
    integral_mono_ae hi (he.const_mul (4 * (C : ℝ) ^ 2)) (ae_restrict_of_ae hpointu)

theorem exists_integral_norm_fderiv_comp_diskExtension_sq_le_pullback_on_subsets
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : closedDisk → M) (K : ℝ≥0),
      (∀ x y, riemannianEDistOf g (u x) (u y) ≤ (K : ℝ≥0∞) * edist x y) →
      LipschitzWith (C * K) (Φ ∘ diskExtension u) ∧
      ∀ (S : Set ℂ), S ⊆ closedBall (0 : ℂ) 1 →
        let e : ℂ → ℝ := fun z =>
          (pullbackMetricCoefficients g r (Φ (diskExtension u z))
              (fderiv ℝ (Φ ∘ diskExtension u) z 1) (fderiv ℝ (Φ ∘ diskExtension u) z 1) +
            pullbackMetricCoefficients g r (Φ (diskExtension u z))
              (fderiv ℝ (Φ ∘ diskExtension u) z Complex.I)
              (fderiv ℝ (Φ ∘ diskExtension u) z Complex.I)) / 2
        IntegrableOn (fun z => ‖fderiv ℝ (Φ ∘ diskExtension u) z‖ ^ 2) S ∧
        IntegrableOn e S ∧
        (∫ z in S, diskMapEnergyDensity g (diskExtension u) z) = (∫ z in S, e z) ∧
        (∫ z in S, ‖fderiv ℝ (Φ ∘ diskExtension u) z‖ ^ 2) ≤
          4 * (C : ℝ) ^ 2 * ∫ z in S, e z := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_norm_fderiv_comp_diskExtension_sq_le_on_subsets g hΦ
  refine ⟨C, hC, fun u K hu => ⟨(hbound u K hu).1, fun S hSD => ?_⟩⟩
  obtain ⟨hi, he, hle⟩ := (hbound u K hu).2 S hSD
  have heq := ae_restrict_of_ae (s := S)
    (diskMapEnergyDensity_ae_eq_pullback_of_lipschitz g hΦ hN hr hΦN hleft
      (diskExtension_riemannian_lipschitz g hu))
  have hint := integral_congr_ae heq
  exact ⟨hi, he.congr heq, hint, hle.trans_eq (congrArg (fun x => 4 * (C : ℝ) ^ 2 * x) hint)⟩

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Subsets.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/BoundaryCap.lean ======
section


noncomputable section

open Manifold Set MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem integrable_pullback_energy_and_inf_le_of_lipschitzOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} {τ : C(loopCircle, loopCircle)} (hτ : IsWeaklyMonotoneOnce τ)
    {z : ℂ → F} {L : ℝ≥0} (hz : LipschitzOnWith L z (Metric.closedBall (0 : ℂ) 1))
    (hzΦ : MapsTo z (Metric.closedBall (0 : ℂ) 1) (range Φ))
    (htrace : ∀ θ, z (diskBoundary θ) = Φ (γ (τ θ))) :
    let e : ℂ → ℝ := fun x =>
      (pullbackMetricCoefficients g r (z x) (fderiv ℝ z x 1) (fderiv ℝ z x 1) +
        pullbackMetricCoefficients g r (z x)
          (fderiv ℝ z x Complex.I) (fderiv ℝ z x Complex.I)) / 2
    IntegrableOn e (Metric.closedBall (0 : ℂ) 1) ∧
      sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ) ≤ ∫ x in Metric.closedBall (0 : ℂ) 1, e x := by
  obtain ⟨w, C, hw, hzw⟩ := hz.exists_lipschitz_extension
  have hwΦ : MapsTo w (Metric.closedBall (0 : ℂ) 1) (range Φ) := by
    intro x hx
    rw [← hzw hx]
    exact hzΦ hx
  have hwtrace (θ : loopCircle) : w (diskBoundary θ) = Φ (γ (τ θ)) := by
    rw [← hzw (diskBoundary θ).property]
    exact htrace θ
  obtain ⟨D, hD⟩ := exists_riemannian_lipschitz_disk_of_lipschitz_retraction
    g hΦ hU hr hΦU hleft
  obtain ⟨_, _, _, _, _, _, hwi, _⟩ := hD w C hw hwΦ γ τ hwtrace
  have hinf := disk_energy_inf_le_pullback_integral_of_lipschitz g hΦ hU hr
    hΦU hleft hτ hw hwΦ hwtrace
  have heq : (fun x =>
      (pullbackMetricCoefficients g r (w x) (fderiv ℝ w x 1) (fderiv ℝ w x 1) +
        pullbackMetricCoefficients g r (w x)
          (fderiv ℝ w x Complex.I) (fderiv ℝ w x Complex.I)) / 2) =ᵐ[
      volume.restrict (Metric.closedBall (0 : ℂ) 1)]
      (fun x => (pullbackMetricCoefficients g r (z x) (fderiv ℝ z x 1) (fderiv ℝ z x 1) +
        pullbackMetricCoefficients g r (z x)
          (fderiv ℝ z x Complex.I) (fderiv ℝ z x Complex.I)) / 2) := by
    filter_upwards [ae_mem_ball_of_measure_sphere_eq_zero
      (Measure.addHaar_sphere volume (0 : ℂ) 1)] with x hx
    have hgerm : z =ᶠ[𝓝 x] w := by
      filter_upwards [Metric.closedBall_mem_nhds_of_mem hx] with y hy
      exact hzw hy
    rw [hgerm.eq_of_nhds, hgerm.fderiv_eq]
  exact ⟨hwi.congr heq, hinf.trans_eq (integral_congr_ae heq)⟩

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem pullback_energy_boundaryLens_le_of_attachBoundaryCap
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} {σ τ : C(loopCircle, loopCircle)}
    (hσ : IsWeaklyMonotoneOnce σ) (hτ : IsWeaklyMonotoneOnce τ)
    (u q : ℂ → F) (ρ : ℝ) {Lu Lq : ℝ≥0}
    (hu : LipschitzOnWith Lu u (Metric.closedBall (0 : ℂ) 1))
    (hq : LipschitzOnWith Lq q (Metric.closedBall (0 : ℂ) 1))
    (huK : MapsTo u (Metric.closedBall (0 : ℂ) 1) (range Φ))
    (hqK : MapsTo q (boundaryLens ρ) (range Φ))
    (hglue : EqOn q u (Metric.closedBall (0 : ℂ) 1 ∩ Metric.sphere (-1) ρ))
    (hutrace : ∀ θ, u (diskBoundary θ) = Φ (γ (σ θ)))
    (htrace : ∀ θ, attachBoundaryCap u q ρ (diskBoundary θ) = Φ (γ (τ θ))) :
    let A := pullbackMetricCoefficients g r
    let e : (ℂ → F) → ℂ → ℝ := fun f z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
    (∫ z in boundaryLens ρ, e u z) ≤
      (∫ z in boundaryLens ρ, e q z) +
        ((∫ z in Metric.closedBall (0 : ℂ) 1, e u z) -
          sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
            weaklyMonotoneDiskCompetitors g γ)) := by
  let A := pullbackMetricCoefficients g r
  let e : (ℂ → F) → ℂ → ℝ := fun f z =>
    (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
  let w := attachBoundaryCap u q ρ
  have hw := attachBoundaryCap_lipschitzOn hu hq hglue
  have hwK : MapsTo w (Metric.closedBall (0 : ℂ) 1) (range Φ) := by
    intro z hz
    by_cases hi : ‖z + 1‖ ≤ ρ
    · rw [show w z = q z from attachBoundaryCap_inner u q ρ hi]
      exact hqK ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hi, hz⟩
    · rw [show w z = u z from attachBoundaryCap_outside u q ρ (lt_of_not_ge hi)]
      exact huK hz
  obtain ⟨hwi, hInf⟩ := integrable_pullback_energy_and_inf_le_of_lipschitzOn
    g hΦ hU hr hΦU hleft hτ hw hwK htrace
  have hui := (integrable_pullback_energy_and_inf_le_of_lipschitzOn
    g hΦ hU hr hΦU hleft hσ hu huK hutrace).1
  have hwdecomp := integral_quadratic_fderiv_attachBoundaryCap A u q ρ hwi
  have hudecomp := integral_inter_add_sdiff (t := Metric.closedBall (-1 : ℂ) ρ)
    measurableSet_closedBall hui
  rw [inter_comm] at hudecomp
  change (∫ z in boundaryLens ρ, e u z) +
    (∫ z in Metric.closedBall (0 : ℂ) 1 \ Metric.closedBall (-1) ρ, e u z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1, e u z at hudecomp
  change (∫ z in Metric.closedBall (0 : ℂ) 1, e w z) =
    (∫ z in boundaryLens ρ, e q z) +
      ∫ z in Metric.closedBall (0 : ℂ) 1 \ Metric.closedBall (-1) ρ, e u z at hwdecomp
  change sInf _ ≤ ∫ z in Metric.closedBall (0 : ℂ) 1, e w z at hInf
  change (∫ z in boundaryLens ρ, e u z) ≤
    (∫ z in boundaryLens ρ, e q z) +
      ((∫ z in Metric.closedBall (0 : ℂ) 1, e u z) - _)
  linarith

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_uniform_metric_boundary_cap_comparison
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ))) :
    let A := pullbackMetricCoefficients g r
    let e : (ℂ → F) → ℂ → ℝ := fun f z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
    ∃ Λ : ℝ, 0 ≤ Λ ∧ (∀ y ∈ range Φ, ‖A y‖ ≤ Λ) ∧
      ∀ (f : ℂ → F) (Kf : ℝ≥0), LipschitzWith Kf f →
      MapsTo f (closedBall (0 : ℂ) 1) (range Φ) →
      ∀ (ψ : CircleDeg1Lift), Continuous ψ →
      (∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Φ (γ ((ψ t : ℝ) : loopCircle))) →
      ∀ (ρ : ℝ), 0 < ρ → ρ < 1 →
      ψ (1 - Real.arccos (ρ / 2) / Real.pi) -
        ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3 →
      ∀ (U : Set F) (η : ℝ),
      closedBall (f (circleMap (-1) ρ (-Real.arccos (ρ / 2)))) η ⊆ U →
      (1 + 2 * (KΓ : ℝ) * (J : ℝ)) * Real.sqrt
        (∫ s in Icc (0 : ℝ) 1, ‖deriv (fun s => f (circleMap (-1) ρ
          (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))) s‖ ^ 2) ≤ η →
      ∀ (T : F → F) (LT : ℝ≥0), Differentiable ℝ T →
      (∀ y, ‖fderiv ℝ T y‖ ≤ LT) → MapsTo T U (range Φ) →
      (∀ y ∈ range Φ, T y = y) →
      ∃ (ψbar : CircleDeg1Lift) (q : ℂ → F),
        Continuous ψbar ∧
        EqOn ψbar ψ (⋃ k : ℤ, Ioo (Real.arccos (ρ / 2) / Real.pi + k)
          (1 - Real.arccos (ρ / 2) / Real.pi + k))ᶜ ∧
        (∃ Cq : ℝ≥0, LipschitzWith Cq q) ∧
        MapsTo q (boundaryLens ρ) (range Φ) ∧
        EqOn q f (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ) ∧
        (∀ t : ℝ, attachBoundaryCap f q ρ (circleMap 0 1 (2 * Real.pi * t)) =
          Φ (γ ((ψbar t : ℝ) : loopCircle))) ∧
        (∫ z in boundaryLens ρ, e f z) ≤
          Λ * (2 * (144 * (16 * Real.pi + 1) * (18 * Real.pi ^ 2 + 1)) ^ 2 *
            (LT : ℝ) ^ 2 * ((Real.pi / 2) * (1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 +
              (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi))) *
            (∫ s in Icc (0 : ℝ) 1, ‖deriv (fun s => f (circleMap (-1) ρ
              (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))) s‖ ^ 2) +
            ((∫ z in closedBall (0 : ℂ) 1, e f z) -
              sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
                weaklyMonotoneDiskCompetitors g γ)) := by
  let A := pullbackMetricCoefficients g r
  let e : (ℂ → F) → ℂ → ℝ := fun f z =>
    (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
  have hAc : ContinuousOn A (range Φ) :=
    (contDiffOn_pullback_metric_coefficients g hN hr).continuousOn.mono hΦN
  obtain ⟨Λ, hΛ, hΛA, hΛbound⟩ :=
    exists_uniform_integral_plane_quadratic_bound_of_isCompact (isCompact_range hΦ) A hAc
  refine ⟨Λ, hΛ, hΛA, ?_⟩
  intro f Kf hf hfK ψ hψ htrace ρ hρ hρ1 hshort U η hηU hsmall T LT hT hLT hmap hfix
  let Γ : ℝ → F := fun t => Φ (γ (t : loopCircle))
  have hperiod : Function.Periodic Γ 1 := by
    intro t
    simp only [Γ, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hInv' : AntilipschitzWith J (hperiod.lift : loopCircle → F) := by
    intro x y
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    simpa only [Function.Periodic.lift_coe, Γ] using hInv (s : loopCircle) (t : loopCircle)
  have hΓK : range Γ ⊆ range Φ := by
    rintro _ ⟨t, rfl⟩
    exact mem_range_self (γ (t : loopCircle))
  obtain ⟨ψbar, h, q, hψbar, hsame, _, _, _, _, hqLip, hqK, hseam, hcapTrace, hqEnergy⟩ :=
    exists_boundary_cap_of_short_lift_increment Γ hΓ hperiod hInv' hΓK f hf hfK ψ hψ
      htrace hρ hρ1 hshort hηU hsmall T hT hLT hmap hfix
  obtain ⟨Cq, hCq⟩ := hqLip
  let σ := affineCircleMap ψ hψ ψ.map_add_one
  let τ := affineCircleMap ψbar hψbar ψbar.map_add_one
  have hσ : IsWeaklyMonotoneOnce σ :=
    ⟨ψ, hψ, fun _ => rfl, Or.inl ⟨ψ.monotone, ψ.map_add_one⟩⟩
  have hτ : IsWeaklyMonotoneOnce τ :=
    ⟨ψbar, hψbar, fun _ => rfl, Or.inl ⟨ψbar.monotone, ψbar.map_add_one⟩⟩
  have htraceσ (θ : loopCircle) : f (diskBoundary θ) = Φ (γ (σ θ)) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa only [σ, affineCircleMap_coe, diskBoundary_coe, circleMap_zero,
      Complex.ofReal_one, one_mul] using htrace t
  have htraceτ (θ : loopCircle) : attachBoundaryCap f q ρ (diskBoundary θ) = Φ (γ (τ θ)) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa only [τ, affineCircleMap_coe, diskBoundary_coe, circleMap_zero,
      Complex.ofReal_one, one_mul, Γ] using hcapTrace t
  have hcomparison := pullback_energy_boundaryLens_le_of_attachBoundaryCap
    g hΦ hN (hr.of_le (by simp)) hΦN hleft hσ hτ f q ρ hf.lipschitzOnWith hCq.lipschitzOnWith
      hfK hqK hseam htraceσ htraceτ
  have hLens : IsCompact (boundaryLens ρ) :=
    (isCompact_closedBall (-1 : ℂ) ρ).inter_right isClosed_closedBall
  have hmetric := (hΛbound q Cq hCq (boundaryLens ρ) hLens hqK).2.2
  have hqle := (le_abs_self _).trans (hmetric.trans
    (mul_le_mul_of_nonneg_left hqEnergy hΛ))
  refine ⟨ψbar, q, hψbar, hsame, ⟨Cq, hCq⟩, hqK, hseam, hcapTrace, ?_⟩
  dsimp only [A, e] at hcomparison hqle ⊢
  calc
    _ ≤ _ := hcomparison
    _ ≤ _ := by nlinarith only [hqle]

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_uniform_boundary_cap_energy_estimate
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y) :
    let A := pullbackMetricCoefficients g r
    let e : (ℂ → F) → ℂ → ℝ := fun f z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ (f : ℂ → F) (Kf : ℝ≥0), LipschitzWith Kf f →
      MapsTo f (closedBall (0 : ℂ) 1) (range Φ) →
      ∀ ψ : CircleDeg1Lift, Continuous ψ →
      (∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Φ (γ ((ψ t : ℝ) : loopCircle))) →
      ∀ a b B : ℝ, 0 < a → a < b → b < 1 →
      (∀ ρ ∈ Ioo a b, ψ (1 - Real.arccos (ρ / 2) / Real.pi) -
        ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3) →
      (∫ z in {z : ℂ | dist z (-1) ∈ Icc a b} ∩ closedBall (0 : ℂ) 1,
        ‖fderiv ℝ f z‖ ^ 2) ≤ B →
      B / Real.log (b / a) ≤ ε →
      (∫ z in boundaryLens a, e f z) ≤ C * B / Real.log (b / a) +
        ((∫ z in closedBall (0 : ℂ) 1, e f z) -
          sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
            weaklyMonotoneDiskCompetitors g γ)) := by
  let A := pullbackMetricCoefficients g r
  let e : (ℂ → F) → ℂ → ℝ := fun f z =>
    (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
  obtain ⟨Λ, hΛ, _, hcomp⟩ := exists_uniform_metric_boundary_cap_comparison
    g hΦ hN hr hΦN hleft γ hΓ hInv
  let D : ℝ := 1 + 2 * (KΓ : ℝ) * J
  have hD : 0 < D := by dsimp only [D]; positivity
  let ε := (η / D) ^ 2 / Real.pi
  have hε : 0 < ε := div_pos (sq_pos_of_pos (div_pos hη hD)) Real.pi_pos
  let Q : ℝ := 2 * (144 * (16 * Real.pi + 1) * (18 * Real.pi ^ 2 + 1)) ^ 2 *
    (LT : ℝ) ^ 2 * ((Real.pi / 2) * D ^ 2 +
      (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨ε, Λ * Q * Real.pi, hε, by positivity, ?_⟩
  intro f Kf hf hfK ψ hψ htrace a b B ha hab hb1 hshort henergy hsmall
  obtain ⟨ρ, hρ, hE⟩ := exists_radius_normalized_crosscut_energy_le hf ha hab
    (hb1.trans (by norm_num)) henergy
  let Ea := ∫ s in Icc (0 : ℝ) 1, ‖deriv (fun s => f (circleMap (-1) ρ
    (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))) s‖ ^ 2
  have hEa : Ea ≤ (η / D) ^ 2 := by
    calc
      Ea ≤ Real.pi * B / Real.log (b / a) := hE
      _ = Real.pi * (B / Real.log (b / a)) := by ring
      _ ≤ Real.pi * ε := mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le
      _ = (η / D) ^ 2 := by dsimp only [ε]; field_simp
  have hsmall' : D * Real.sqrt Ea ≤ η := by
    have hs := Real.sqrt_le_sqrt hEa
    rw [Real.sqrt_sq (div_nonneg hη.le hD.le)] at hs
    exact (mul_le_mul_of_nonneg_left hs hD.le).trans_eq (mul_div_cancel₀ η hD.ne')
  have hρ0 := ha.trans hρ.1
  have hρ1 := hρ.2.trans hb1
  have hpoint : f (circleMap (-1) ρ (-Real.arccos (ρ / 2))) ∈ range Φ :=
    hfK (Complex.circleMap_neg_one_mem_closedBall ρ hρ0.le (by linarith)
      ⟨le_rfl, neg_le_self (Real.arccos_nonneg _)⟩)
  obtain ⟨_, _, _, _, _, _, _, _, hlocal⟩ := hcomp f Kf hf hfK ψ hψ htrace ρ hρ0 hρ1
    (hshort ρ hρ) U η (hηU _ hpoint) hsmall' T LT hT hLT hmap hfix
  let σ := affineCircleMap ψ hψ ψ.map_add_one
  have hσ : IsWeaklyMonotoneOnce σ :=
    ⟨ψ, hψ, fun _ => rfl, Or.inl ⟨ψ.monotone, ψ.map_add_one⟩⟩
  have htraceσ (θ : loopCircle) : f (diskBoundary θ) = Φ (γ (σ θ)) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa only [σ, affineCircleMap_coe, diskBoundary_coe, circleMap_zero,
      Complex.ofReal_one, one_mul] using htrace t
  have hi := (integrable_pullback_energy_and_inf_le_of_lipschitzOn g hΦ hN
    (hr.of_le (by simp)) hΦN hleft hσ hf.lipschitzOnWith hfK htraceσ).1
  have hnonneg (z : ℂ) : 0 ≤ e f z := by
    dsimp only [e, A]
    simp only [pullbackMetricCoefficients_apply]
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hsub : boundaryLens a ⊆ boundaryLens ρ := by
    intro z hz
    exact ⟨(closedBall_subset_closedBall hρ.1.le) hz.1, hz.2⟩
  have hmono : (∫ z in boundaryLens a, e f z) ≤ ∫ z in boundaryLens ρ, e f z :=
    setIntegral_mono_set (hi.mono_set inter_subset_right)
      (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hsub)
  have hbnd := mul_le_mul_of_nonneg_left hE (mul_nonneg hΛ hQ)
  change (∫ z in boundaryLens ρ, e f z) ≤ Λ * Q * Ea + _ at hlocal
  change (∫ z in boundaryLens a, e f z) ≤ Λ * Q * Real.pi * B / Real.log (b / a) + _
  apply hmono.trans
  apply hlocal.trans
  have hmul : Λ * Q * Ea ≤ Λ * Q * Real.pi * B / Real.log (b / a) := by
    change Λ * Q * Ea ≤ Λ * Q * (Real.pi * B / Real.log (b / a)) at hbnd
    exact hbnd.trans_eq (by ring)
  exact add_le_add hmul le_rfl

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/BoundaryCap.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundaryEnergy.lean ======
section


noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

private theorem integral_annulus_closedDisk_eq_boundaryLens_sdiff (f : ℂ → ℝ) (a b : ℝ) :
    (∫ z in {z : ℂ | dist z (-1) ∈ Icc a b} ∩ closedBall (0 : ℂ) 1, f z) =
      ∫ z in boundaryLens b \ boundaryLens a, f z := by
  have hzero : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (-1 : ℂ) a := by
    rw [ae_iff]
    convert Measure.addHaar_sphere volume (-1 : ℂ) a using 1
    congr 1
    ext z
    simp only [mem_ofPred_eq, not_not]
  apply setIntegral_congr_set
  filter_upwards [hzero] with z hz
  have hne : dist z (-1) ≠ a := hz
  apply propext
  change ((a ≤ dist z (-1) ∧ dist z (-1) ≤ b) ∧ dist z 0 ≤ 1) ↔
    ((dist z (-1) ≤ b ∧ dist z 0 ≤ 1) ∧ ¬ (dist z (-1) ≤ a ∧ dist z 0 ≤ 1))
  constructor
  · rintro ⟨⟨ha, hb⟩, hD⟩
    refine ⟨⟨hb, hD⟩, ?_⟩
    intro h
    exact hne (le_antisymm h.1 ha)
  · rintro ⟨⟨hb, hD⟩, hn⟩
    exact ⟨⟨le_of_not_ge (fun h => hn ⟨h, hD⟩), hb⟩, hD⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_uniform_boundary_energy_contraction
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ C / (1 + C) < 1 ∧
      ∀ (u : C(closedDisk, M)) (K : ℝ≥0),
      (∀ x y, riemannianEDistOf g (u x) (u y) ≤ (K : ℝ≥0∞) * edist x y) →
      ∀ ψ : CircleDeg1Lift, Continuous ψ →
      (∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ ((ψ t : ℝ) : loopCircle)) →
      ∀ s : ℝ, 0 < s → s < 1 / 4 →
      (∀ ρ ∈ Ioo s (2 * s), ψ (1 - Real.arccos (ρ / 2) / Real.pi) -
        ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3) →
      (∫ z in boundaryLens (2 * s), diskMapEnergyDensity g (diskExtension u) z) ≤ ε₀ →
      (∫ z in boundaryLens s, diskMapEnergyDensity g (diskExtension u) z) ≤
        (C / (1 + C)) *
          (∫ z in boundaryLens (2 * s), diskMapEnergyDensity g (diskExtension u) z) +
          (riemannianDiskEnergy g u -
            sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
              weaklyMonotoneDiskCompetitors g γ)) / (1 + C) := by
  obtain ⟨ε, Ccap, hε, hCcap, hcap⟩ := exists_uniform_boundary_cap_energy_estimate
    g hΦ.continuous hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
  obtain ⟨CΦ, hCΦ, hEmbed⟩ :=
    exists_integral_norm_fderiv_comp_diskExtension_sq_le_pullback_on_subsets
      g hΦ hN (hr.of_le (by simp)) hΦN hleft
  let H : ℝ := 4 * (CΦ : ℝ) ^ 2
  have hH : 0 < H := by dsimp only [H]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε₀ := ε * Real.log 2 / H
  let C := Ccap * H / Real.log 2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hCcap hH.le) hlog.le
  have hden : 0 < 1 + C := by linarith
  refine ⟨ε₀, C, by exact div_pos (mul_pos hε hlog) hH, hC,
    (div_lt_one hden).mpr (by linarith), ?_⟩
  intro u K hu ψ hψ htrace s hs hsquarter hshort hsmall
  let f : ℂ → F := Φ ∘ diskExtension u
  let d : ℂ → ℝ := diskMapEnergyDensity g (diskExtension u)
  let A := pullbackMetricCoefficients g r
  let e : ℂ → ℝ := fun z =>
    (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
  let S : Set ℂ := {z : ℂ | dist z (-1) ∈ Icc s (2 * s)} ∩ closedBall (0 : ℂ) 1
  have hSD : S ⊆ closedBall (0 : ℂ) 1 := inter_subset_right
  have hScap : S ⊆ boundaryLens (2 * s) := fun z hz => ⟨hz.1.2, hz.2⟩
  have hsub : boundaryLens s ⊆ boundaryLens (2 * s) := by
    intro z hz
    exact ⟨(closedBall_subset_closedBall (by linarith : s ≤ 2 * s)) hz.1, hz.2⟩
  have hdi : IntegrableOn d (closedBall (0 : ℂ) 1) := integrable_diskMapEnergyDensity g hu
  have hd0 (z : ℂ) : 0 ≤ d z := by
    dsimp only [d, diskMapEnergyDensity]
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have heq (V : Set ℂ) (hV : V ⊆ closedBall (0 : ℂ) 1) :
      (∫ z in V, d z) = ∫ z in V, e z := (hEmbed u K hu).2 V hV |>.2.2.1
  have hAnn : (∫ z in S, d z) =
      (∫ z in boundaryLens (2 * s), d z) - ∫ z in boundaryLens s, d z := by
    rw [show S = {z : ℂ | dist z (-1) ∈ Icc s (2 * s)} ∩ closedBall (0 : ℂ) 1 from rfl,
      integral_annulus_closedDisk_eq_boundaryLens_sdiff]
    exact setIntegral_sdiff (isClosed_closedBall.inter isClosed_closedBall).measurableSet
      (hdi.mono_set inter_subset_right) hsub
  have hAnnle : (∫ z in S, d z) ≤ ∫ z in boundaryLens (2 * s), d z :=
    setIntegral_mono_set (hdi.mono_set inter_subset_right)
      (Filter.Eventually.of_forall hd0) (Filter.Eventually.of_forall hScap)
  let B := H * ∫ z in S, d z
  have hB : (∫ z in S, ‖fderiv ℝ f z‖ ^ 2) ≤ B := by
    have h := (hEmbed u K hu).2 S hSD |>.2.2.2
    change (∫ z in S, ‖fderiv ℝ f z‖ ^ 2) ≤ H * ∫ z in S, e z at h
    rw [← heq S hSD] at h
    exact h
  have hratio : (2 * s) / s = 2 := by field_simp [hs.ne']
  have hBsmall : B / Real.log ((2 * s) / s) ≤ ε := by
    rw [hratio]
    apply (div_le_iff₀ hlog).mpr
    have hA : (∫ z in S, d z) ≤ ε₀ := hAnnle.trans hsmall
    have hmul := mul_le_mul_of_nonneg_left hA hH.le
    have heps : H * ε₀ = ε * Real.log 2 := by dsimp only [ε₀]; field_simp
    exact hmul.trans_eq heps
  have hftrace (t : ℝ) : f (circleMap 0 1 (2 * Real.pi * t)) = Φ (γ ((ψ t : ℝ) : loopCircle)) := by
    have hc : circleMap 0 1 (2 * Real.pi * t) = (diskBoundary (t : loopCircle) : ℂ) := by
      simp only [diskBoundary_coe, circleMap_zero, Complex.ofReal_one, one_mul]
    change Φ (diskExtension u _) = _
    rw [hc, diskExtension_coe, htrace]
  have hestimate := hcap f (CΦ * K) (hEmbed u K hu).1
    (fun z _ => mem_range_self (diskExtension u z)) ψ hψ hftrace s (2 * s) B
    hs (by linarith) (by linarith) hshort hB hBsmall
  change (∫ z in boundaryLens s, e z) ≤ Ccap * B / Real.log ((2 * s) / s) +
    ((∫ z in closedBall (0 : ℂ) 1, e z) - _) at hestimate
  rw [← heq (boundaryLens s) inter_subset_right,
    ← heq (closedBall (0 : ℂ) 1) Subset.rfl, hratio] at hestimate
  have hcoef : Ccap * B / Real.log 2 = C * ∫ z in S, d z := by
    dsimp only [C, B]
    ring
  rw [hcoef, hAnn] at hestimate
  change (∫ z in boundaryLens s, d z) ≤
    (C / (1 + C)) * (∫ z in boundaryLens (2 * s), d z) +
      ((∫ z in closedBall (0 : ℂ) 1, d z) - _) / (1 + C)
  rw [div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ hden).mpr
  nlinarith only [hestimate]

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_uniform_boundaryLens_radius_of_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F} (hΦ : Continuous Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y)
    {B : ℝ} (hB : 0 ≤ B) {ε R₀ : ℝ} (hε : 0 < ε) (hR₀ : 0 < R₀) :
    let A := pullbackMetricCoefficients g r
    let e : (ℂ → F) → ℂ → ℝ := fun f z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
    ∃ a ∈ Ioo (0 : ℝ) (min R₀ 1),
      ∀ (f : ℂ → F) (Kf : ℝ≥0), LipschitzWith Kf f →
      MapsTo f (closedBall (0 : ℂ) 1) (range Φ) →
      ∀ ψ : CircleDeg1Lift, Continuous ψ →
      (∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Φ (γ ((ψ t : ℝ) : loopCircle))) →
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ψ (1 - Real.arccos (ρ / 2) / Real.pi) -
        ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3) →
      (∫ z in closedBall (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2) ≤ B →
      (∫ z in boundaryLens a, e f z) ≤ ε +
        ((∫ z in closedBall (0 : ℂ) 1, e f z) -
          sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
            weaklyMonotoneDiskCompetitors g γ)) := by
  obtain ⟨ε₀, C, hε₀, hC, hcap⟩ := exists_uniform_boundary_cap_energy_estimate
    g hΦ hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
  let κ : ℝ := min ε₀ (ε / (C + 1))
  have hκ : 0 < κ := lt_min hε₀ (by positivity)
  let b : ℝ := min R₀ 1 / 2
  have hb : 0 < b := half_pos (lt_min hR₀ zero_lt_one)
  have hb1 : b < 1 := by dsimp only [b]; linarith [min_le_right R₀ (1 : ℝ)]
  have hbR : b < min R₀ 1 := by dsimp only [b]; linarith [lt_min hR₀ zero_lt_one]
  let logBound : ℝ := B / κ + 1
  have hM : 0 < logBound := by dsimp only [logBound]; positivity
  let a : ℝ := b / Real.exp logBound
  have ha : 0 < a := div_pos hb (Real.exp_pos _)
  have hab : a < b := div_lt_self hb ((Real.one_lt_exp_iff).mpr hM)
  have hlog : Real.log (b / a) = logBound := by
    have heq : b / a = Real.exp logBound := by dsimp only [a]; field_simp
    rw [heq, Real.log_exp]
  have hratio : B / Real.log (b / a) < κ := by
    rw [hlog]
    apply (div_lt_iff₀ hM).mpr
    have heq : κ * logBound = B + κ := by dsimp only [logBound]; field_simp
    rw [heq]
    linarith
  have hratio0 : 0 ≤ B / Real.log (b / a) := by rw [hlog]; positivity
  have hsmall : B / Real.log (b / a) ≤ ε₀ := hratio.le.trans (min_le_left _ _)
  have hCratio : C * B / Real.log (b / a) < ε := by
    have h₁ : C * (B / Real.log (b / a)) ≤ (C + 1) * (B / Real.log (b / a)) :=
      mul_le_mul_of_nonneg_right (by linarith) hratio0
    have h₂ : (C + 1) * (B / Real.log (b / a)) < (C + 1) * κ :=
      mul_lt_mul_of_pos_left hratio (by positivity)
    have h₃ : (C + 1) * κ ≤ ε := by
      have h := mul_le_mul_of_nonneg_left (min_le_right ε₀ (ε / (C + 1)))
        (show 0 ≤ C + 1 by positivity)
      apply h.trans_eq
      field_simp
    simpa only [mul_div_assoc] using h₁.trans_lt (h₂.trans_le h₃)
  refine ⟨a, ⟨ha, hab.trans hbR⟩, ?_⟩
  intro f Kf hf hfK ψ hψ htrace hshort henergy
  have hlocal := hcap f Kf hf hfK ψ hψ htrace a b B ha hab hb1
    (fun ρ hρ => hshort ρ (ha.trans hρ.1) (hρ.2.trans hb1))
    (by
      have hi := hf.integrableOn_norm_fderiv_sq
        (μ := volume) (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
      exact (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall inter_subset_right)).trans henergy) hsmall
  exact hlocal.trans (add_le_add hCratio.le le_rfl)

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_uniform_boundary_energy_dyadic_decay
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) = γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3) :
    ∃ δ θ B : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ B ∧
      ∀ c ∈ sphere (0 : ℂ) 1, ∀ k : ℕ,
        limsup (fun n => ∫ z in closedBall c (δ / (2 : ℝ) ^ k) ∩ closedBall (0 : ℂ) 1,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ θ ^ k * B := by
  obtain ⟨ε₀, C, hε₀, hC, hθ1, hrec⟩ := exists_uniform_boundary_energy_contraction
    g hΦ hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
  obtain ⟨Kf, _, Bglobal, hBglobal, hf, hfK, _, _, _, hbound, _, htotal, _⟩ :=
    exists_embedded_minimizing_sequence_bounds g hΦ hN (hr.of_le (by simp)) hΦN hleft u hu hmin
  let f : ℕ → ℂ → F := fun n => Φ ∘ diskExtension (u n)
  let A := pullbackMetricCoefficients g r
  let q : (ℂ → F) → ℂ → ℝ := fun v z =>
    (A (v z) (fderiv ℝ v z 1) (fderiv ℝ v z 1) +
      A (v z) (fderiv ℝ v z Complex.I) (fderiv ℝ v z Complex.I)) / 2
  let infimum := sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
    weaklyMonotoneDiskCompetitors g γ)
  let defect : ℕ → ℝ := fun n => riemannianDiskEnergy g (u n) - infimum
  have hdefect : Tendsto defect atTop (𝓝 0) := by
    simpa only [defect, infimum, sub_self] using hmin.sub_const infimum
  have hftrace (n : ℕ) (t : ℝ) : f n (circleMap 0 1 (2 * Real.pi * t)) =
      Φ (γ ((ψ n t : ℝ) : loopCircle)) := by
    have hc : circleMap 0 1 (2 * Real.pi * t) = (diskBoundary (t : loopCircle) : ℂ) := by
      simp only [diskBoundary_coe, circleMap_zero, Complex.ofReal_one, one_mul]
    change Φ (diskExtension (u n) _) = _
    rw [hc, diskExtension_coe, htrace]
  let ζ : ℝ → Circle := fun d => Circle.exp (2 * Real.pi * d)
  let Ψ : ℕ → ℝ → CircleDeg1Lift := fun n d =>
    ψ n * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)
  have hΨcont (n : ℕ) (d : ℝ) : Continuous (Ψ n d) :=
    (ψ n).continuous_mul_translate (hψ n) d
  have hΨshort (n : ℕ) (d ρ : ℝ) (hρ : ρ < 1) :
      Ψ n d (1 - Real.arccos (ρ / 2) / Real.pi) -
        Ψ n d (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3 := by
    change ψ n (d + (1 - Real.arccos (ρ / 2) / Real.pi)) -
      ψ n (d + Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3
    exact (ψ n).sub_shifted_arccos_endpoints_le_two_thirds (hthird n) (htwothird n) d hρ
  obtain ⟨δ, hδ, hsmallcap⟩ := exists_uniform_boundaryLens_radius_of_energy_bound
    g hΦ.continuous hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
      hBglobal (half_pos hε₀) (by norm_num : (0 : ℝ) < 1 / 4)
  have hδ0 : 0 < δ := hδ.1
  have hδquarter : δ < 1 / 4 := hδ.2.trans_le (min_le_left _ _)
  have hsmallambient (n : ℕ) (d : ℝ) :
      (∫ z in boundaryLens δ, q (f n ∘ rotation (ζ d)) z) ≤ ε₀ / 2 + defect n := by
    have h := hsmallcap (f n ∘ rotation (ζ d)) (Kf n)
      (lipschitzWith_comp_rotation (hf n) (ζ d))
      (mapsTo_comp_rotation_closedDisk (hfK n) (ζ d))
      (Ψ n d) (hΨcont n d)
      (circle_lift_trace_comp_rotation (f n) (fun θ => Φ (γ θ)) (ψ n) (hftrace n) d)
      (fun ρ _ hρ1 => hΨshort n d ρ hρ1)
      (by rw [(rotation (ζ d)).integral_norm_fderiv_sq_comp_closedBall]; exact hbound n)
    change (∫ z in boundaryLens δ, q (f n ∘ rotation (ζ d)) z) ≤ ε₀ / 2 +
      ((∫ z in closedBall (0 : ℂ) 1, q (f n ∘ rotation (ζ d)) z) - infimum) at h
    have he : (∫ z in closedBall (0 : ℂ) 1, q (f n ∘ rotation (ζ d)) z) =
        riemannianDiskEnergy g (u n) := by
      rw [show (∫ z in closedBall (0 : ℂ) 1, q (f n ∘ rotation (ζ d)) z) =
        ∫ z in closedBall (0 : ℂ) 1, q (f n) z from
          integral_quadratic_fderiv_comp_rotation_closedBall A (f n) (ζ d) 1]
      exact htotal n
    rwa [he] at h
  have huLip (n : ℕ) : ∃ K : ℝ≥0, ∀ x y : closedDisk,
      riemannianEDistOf g (u n x) (u n y) ≤ (K : ℝ≥0∞) * edist x y := (hu n).2
  choose Ku hKu using huLip
  let v : ℕ → ℝ → C(closedDisk, M) := fun n d => rotatedDiskMap (u n) (ζ d)
  let en : ℕ → ℝ → ℂ → ℝ := fun n d => diskMapEnergyDensity g (diskExtension (v n d))
  have hvLip (n : ℕ) (d : ℝ) (x y : closedDisk) :
      riemannianEDistOf g (v n d x) (v n d y) ≤ (Ku n : ℝ≥0∞) * edist x y :=
    riemannian_lipschitz_rotatedDiskMap g (hKu n) (ζ d) x y
  have hvtrace (n : ℕ) (d t : ℝ) :
      v n d (diskBoundary (t : loopCircle)) = γ ((Ψ n d t : ℝ) : loopCircle) :=
    rotatedDiskMap_trace_lift (u n) γ (ψ n) (htrace n) d t
  have hvtotal (n : ℕ) (d : ℝ) : riemannianDiskEnergy g (v n d) =
      riemannianDiskEnergy g (u n) :=
    integral_diskMapEnergyDensity_rotatedDiskMap g (u n) (ζ d)
  have heqcap (n : ℕ) (d a : ℝ) :
      (∫ z in boundaryLens a, en n d z) =
        ∫ z in boundaryLens a, q (f n ∘ rotation (ζ d)) z := by
    rw [show (∫ z in boundaryLens a, en n d z) =
        ∫ z in closedBall (rotation (ζ d) (-1)) a ∩ closedBall (0 : ℂ) 1,
          diskMapEnergyDensity g (diskExtension (u n)) z from
      integral_diskMapEnergyDensity_rotatedDiskMap_boundaryLens g (u n) (ζ d) a]
    rw [show (∫ z in boundaryLens a, q (f n ∘ rotation (ζ d)) z) =
        ∫ z in closedBall (rotation (ζ d) (-1)) a ∩ closedBall (0 : ℂ) 1, q (f n) z from
      integral_quadratic_fderiv_comp_rotation_boundaryLens A (f n) (ζ d) a]
    exact integral_congr_ae (ae_restrict_of_ae
      (diskMapEnergyDensity_ae_eq_pullback_of_lipschitz g hΦ hN (hr.of_le (by simp)) hΦN hleft
        (diskExtension_riemannian_lipschitz g (hKu n))))
  have hsmall : ∀ᶠ n in atTop, ∀ d : ℝ, (∫ z in boundaryLens δ, en n d z) ≤ ε₀ := by
    filter_upwards [hdefect.eventually (gt_mem_nhds (half_pos hε₀))] with n hn
    intro d
    rw [heqcap]
    exact (hsmallambient n d).trans (by linarith)
  let θ := C / (1 + C)
  have hθ : 0 ≤ θ := div_nonneg hC (by linarith)
  let radius : ℕ → ℝ := fun k => δ / (2 : ℝ) ^ k
  have hradpos (k : ℕ) : 0 < radius k := div_pos hδ0 (by positivity)
  have hradle (k : ℕ) : radius k ≤ δ :=
    div_le_self hδ0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hradstep (k : ℕ) : 2 * radius (k + 1) = radius k := by
    dsimp only [radius]
    rw [pow_succ]
    field_simp
  have hdecay (d : ℝ) (k : ℕ) :
      limsup (fun n => ∫ z in boundaryLens (radius k), en n d z) atTop ≤ θ ^ k * ε₀ := by
    let a : ℕ → ℕ → ℝ := fun k n => ∫ z in boundaryLens (radius k), en n d z
    let err : ℕ → ℕ → ℝ := fun _ n => defect n / (1 + C)
    have herr (k : ℕ) : Tendsto (err k) atTop (𝓝 0) := by
      simpa only [err, zero_div] using hdefect.div_const (1 + C)
    have hdi (n : ℕ) : IntegrableOn (en n d) (closedBall (0 : ℂ) 1) :=
      integrable_diskMapEnergyDensity g (hvLip n d)
    have hd0 (n : ℕ) (z : ℂ) : 0 ≤ en n d z := by
      dsimp only [en, diskMapEnergyDensity]
      exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
        (metric_inner_self_nonneg g _ _)) (by norm_num)
    have ha0 (k : ℕ) : ∀ᶠ n in atTop, 0 ≤ a k n :=
      Eventually.of_forall fun n => integral_nonneg (hd0 n)
    have hB : ∀ᶠ n in atTop, a 0 n ≤ ε₀ := by
      filter_upwards [hsmall] with n hn
      simpa only [a, radius, pow_zero, div_one] using hn d
    have harec (k : ℕ) : ∀ᶠ n in atTop, a (k + 1) n ≤ θ * a k n + err k n := by
      filter_upwards [hsmall] with n hn
      have hsubset : boundaryLens (radius k) ⊆ boundaryLens δ := by
        intro z hz
        exact ⟨(closedBall_subset_closedBall (hradle k)) hz.1, hz.2⟩
      have hsmallk : (∫ z in boundaryLens (2 * radius (k + 1)), en n d z) ≤ ε₀ := by
        rw [hradstep]
        exact (setIntegral_mono_set ((hdi n).mono_set inter_subset_right)
          (Eventually.of_forall (hd0 n)) (Eventually.of_forall hsubset)).trans (hn d)
      have hi := hrec (v n d) (Ku n) (hvLip n d) (Ψ n d) (hΨcont n d) (hvtrace n d)
        (radius (k + 1)) (hradpos _) ((hradle _).trans_lt hδquarter)
        (fun ρ hρ => hΨshort n d ρ (by linarith [hρ.2, hradle (k + 1)])) hsmallk
      rw [hvtotal] at hi
      simpa only [a, θ, err, defect, infimum, hradstep] using hi
    have haBound : IsBoundedUnder (· ≤ ·) atTop (a 0) := isBoundedUnder_of_eventually_le hB
    have hlim0 : limsup (a 0) atTop ≤ ε₀ :=
      limsup_le_of_le (isBoundedUnder_of_eventually_ge (ha0 0)).isCoboundedUnder_le hB
    have hk := limsup_le_pow_mul_limsup_of_eventually_le_succ a err hθ ha0 haBound herr harec k
    exact hk.trans (mul_le_mul_of_nonneg_left hlim0 (pow_nonneg hθ k))
  refine ⟨δ, θ, ε₀, hδ0, by linarith, hθ, hθ1, hε₀.le, ?_⟩
  intro c hc k
  let ξ : Circle := ⟨-c, by
    apply mem_sphere_zero_iff_norm.mpr
    simpa only [mem_sphere, dist_zero_right, norm_neg] using hc⟩
  obtain ⟨α, hα⟩ := Circle.exp_surjective ξ
  let d := α / (2 * Real.pi)
  have hζ : ζ d = ξ := by
    change Circle.exp (2 * Real.pi * (α / (2 * Real.pi))) = ξ
    rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), hα]
  have hcenter : rotation (ζ d) (-1) = c := by
    rw [hζ, rotation_apply]
    change (-c) * (-1) = c
    ring
  have heq (n : ℕ) : (∫ z in boundaryLens (radius k), en n d z) =
      ∫ z in closedBall c (radius k) ∩ closedBall (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension (u n)) z := by
    have h := integral_diskMapEnergyDensity_rotatedDiskMap_boundaryLens g (u n) (ζ d) (radius k)
    simpa only [hcenter] using h
  have hd := hdecay d k
  simpa only [heq, radius] using hd

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundaryEnergy.lean ======
