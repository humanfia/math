-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/HarmonicMap/ChartCoercivity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/HarmonicReplacement.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/HarmonicComparison.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ChartEnergy.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/GradientHolder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Submission.DG.Geometry.Metric.Pullback.Chart
import Submission.DG.Geometry.Metric.CompactSourceEllipticity
import Submission.DG.Analysis.Elliptic.MetricExtension
import Submission.DG.Analysis.Convex.CoordinateBox
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Locality
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.WeakReplacement
import Submission.DG.Analysis.Elliptic.Euclidean.Harmonic.Comparison
import Submission.DG.Analysis.Calculus.SmoothExtension.Compact
import Submission.DG.Geometry.HarmonicMap.WeakCoordinates
import Submission.DG.Analysis.Asymptotics.GeometricDecay
import Submission.DG.Analysis.Asymptotics.PowerDecay
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.CampanatoGradient
import Submission.DG.Analysis.Integration.Integral.MeanSquareDeviation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/ChartCoercivity.lean ======
section


noncomputable section
open Set Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_pos_mul_norm_sq_le_inverse_chart_metric
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {y : H}
    (hy : y ∈ chartTargetEuclid (I := 𝓘(ℝ, E)) p) :
    let Ψ : H → M := fun z => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm z)
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : H, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Ψ y v v := by
  let Uc := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  have hUc : IsOpen Uc := chartTargetEuclid_isOpen (I := 𝓘(ℝ, E)) p
  let chart := extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  let Ψ : H → M := fun z => chart.symm ((toEuclidean (E := E)).symm z)
  have hΨ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ Uc :=
    chart.contMDiffOn_invFun.comp (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn
      (fun z hz => toEuclidean_symm_mem_target hz)
  have hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ y :=
    ((toEuclidean (E := E)).symm.toDiffeomorph.isLocalDiffeomorph y).comp 𝓘(ℝ, E) M
      (chart.symm.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (toEuclidean_symm_mem_target hy))
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ y) :=
    (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨lam, A, hlam, _, hbound⟩ := exists_compact_source_metric_ellipticity g hUc
    (hΨ.of_le (by simp)) (isCompact_singleton (x := y)) (singleton_subset_iff.mpr hy)
    (fun x hx => by have heq := mem_singleton_iff.mp hx; subst x; exact hinj)
  exact ⟨lam, hlam, fun v => (hbound y (mem_singleton y) v).1⟩

theorem exists_pos_mul_norm_sq_le_centered_inverse_chart_metric
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {y : H}
    (hy : y ∈ chartTargetEuclid (I := 𝓘(ℝ, E)) p) :
    let Ψ : H → M := fun z =>
      (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (z + y))
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : H, lam * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Ψ 0 v v := by
  let Ψ₀ : H → M := fun z => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm z)
  let Ψ : H → M := fun z => Ψ₀ (z + y)
  obtain ⟨lam, hlam, hbound⟩ := exists_pos_mul_norm_sq_le_inverse_chart_metric g p hy
  refine ⟨lam, hlam, fun v => ?_⟩
  let chart := extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  have hΨ₀ : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ₀ y :=
    ((chart.contMDiffOn_invFun.contMDiffAt
      (chart.open_target.mem_nhds (toEuclidean_symm_mem_target hy))).mdifferentiableAt
      (by simp)).comp y (toEuclidean (E := E)).symm.differentiableAt.mdifferentiableAt
  have heq := pullbackMetricCoefficients_fderiv_of_eventuallyEq
    (f := fun z : H => z + y) (ψ := Ψ₀) (r := Ψ) (x := 0) g
    (by fun_prop) (by simpa only [zero_add] using hΨ₀)
    (Filter.Eventually.of_forall fun z => rfl) v v
  simp only [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.id_apply, zero_add] at heq
  exact (hbound v).trans_eq heq

end DifferentialGeometry.Geometry

end

noncomputable section
open Set Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Topology Manifold ContDiff NNReal


namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_centered_chart_metric_bounds_on_coordinate_box
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) (z₀ : H) (τ : ℝ)
    (hbox : ∀ y : H, (∀ k, |y k| ≤ τ) →
      y + z₀ ∈ chartTargetEuclid (I := 𝓘(ℝ, E)) p) :
    let Ψ : H → M := fun z =>
      (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (z + z₀))
    let B := pullbackMetricCoefficients g Ψ
    ∃ lam : ℝ, ∃ L : ℝ≥0, 0 < lam ∧
      (∀ y : H, (∀ k, |y k| ≤ τ) → ∀ v : H, lam * ‖v‖ ^ 2 ≤ B y v v) ∧
      LipschitzOnWith L B {y : H | ∀ k, |y k| ≤ τ} := by
  let Uc := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  have hUc : IsOpen Uc := chartTargetEuclid_isOpen (I := 𝓘(ℝ, E)) p
  let chart := extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  let Ψ₀ : H → M := fun z => chart.symm ((toEuclidean (E := E)).symm z)
  let Ψ : H → M := fun z => Ψ₀ (z + z₀)
  let K := {y : H | ∀ k, |y k| ≤ τ}
  let U := (fun y : H => y + z₀) ⁻¹' Uc
  have hU : IsOpen U := hUc.preimage (continuous_id.add continuous_const)
  have hΨ₀ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ₀ Uc :=
    chart.contMDiffOn_invFun.comp (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn
      (fun z hz => toEuclidean_symm_mem_target hz)
  have hΨ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ U :=
    hΨ₀.comp ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) (fun _ hy => hy)
  have hinj (y : H) (hy : y ∈ K) : Function.Injective (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ y) := by
    have hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ₀ (y + z₀) :=
      ((toEuclidean (E := E)).symm.toDiffeomorph.isLocalDiffeomorph (y + z₀)).comp 𝓘(ℝ, E) M
        (chart.symm.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
          (toEuclidean_symm_mem_target (hbox y hy)))
    have hi := (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
    have hdiff : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ₀ (y + z₀) :=
      (hΨ₀.contMDiffAt (hUc.mem_nhds (hbox y hy))).mdifferentiableAt (by simp)
    have heq : (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ y : H →L[ℝ] E) =
        (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ₀ (y + z₀) : H →L[ℝ] E) := by
      have hadd : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, H) (fun z : H => z + z₀) y :=
        (show DifferentiableAt ℝ (fun z : H => z + z₀) y from by fun_prop).mdifferentiableAt
      have hm := mfderiv_comp y hdiff hadd
      change (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ y : H →L[ℝ] E) =
        (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E) Ψ₀ (y + z₀) : H →L[ℝ] E).comp
          (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun z : H => z + z₀) y) at hm
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id] at hm
      ext v
      exact congrArg (fun A : H →L[ℝ] E => A v) hm
    rwa [heq]
  have hK : IsCompact K := DifferentialGeometry.Analysis.isCompact_coordinate_box (fun _ => τ)
  obtain ⟨lam, _, hlam, _, hbound⟩ := exists_compact_source_metric_ellipticity g hU
    (hΨ.of_le (by simp)) hK (fun y hy => hbox y hy) hinj
  have hB : ContDiffOn ℝ ∞ (pullbackMetricCoefficients g Ψ) K :=
    (contDiffOn_pullback_metric_coefficients g hU hΨ).mono (fun y hy => hbox y hy)
  obtain ⟨L, hL⟩ := hB.exists_lipschitzOnWith (by simp)
    (DifferentialGeometry.Analysis.convex_coordinate_box (fun _ => τ)) hK
  exact ⟨lam, L, hlam, fun y hy v => (hbound y hy v).1, hL⟩

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/ChartCoercivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/HarmonicReplacement.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem weak_replacement_energy_le_of_memW01p_sub_of_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    {b : V} {a : ℝ} (ha : 0 < a) (hba : ‖b‖ + a < 1)
    (q : V → F) (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball b a))
    (hqK : ∀ᵐ x ∂volume.restrict (Metric.ball b a), q x ∈ range Φ)
    (hqw : ∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - w x i) (Metric.ball b a)) :
    (∑ j : Fin 2, ∫ x in Metric.ball b a,
      pullbackMetricCoefficients g r (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.ball b a,
        pullbackMetricCoefficients g r (q x) (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
  obtain ⟨v, ⟨hv⟩, hvq, hvw⟩ := exists_weak_extension_of_memW01p_sub
    Metric.isOpen_ball Metric.isOpen_ball hw hqw
  let c := (1 - ‖b‖ + a) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hbc : ‖b‖ + c < 1 := by dsimp only [c]; linarith
  have hball : Metric.closedBall b c ⊆ Metric.ball (0 : V) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x - b‖ ≤ c := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - b) b
    linarith
  let hvc (i : ι) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hball) (hv i)
  let K := range Φ
  let A := pullbackMetricCoefficients g r
  have hK : IsCompact K := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ K :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hvK : ∀ᵐ x ∂volume.restrict (Metric.ball b c), v x ∈ K := by
    have hqae := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hqK
    filter_upwards [ae_restrict_of_ae hqae,
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hball) hwK]
      with x hxq hxw
    by_cases hx : x ∈ Metric.ball b a
    · rw [hvq hx]
      exact hxq hx
    · rw [hvw hx]
      exact hxw
  have hvweq : v =ᵐ[volume.restrict (Metric.ball b c \ Metric.closedBall b a)] w := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff
      Metric.isClosed_closedBall.measurableSet)] with x hx
    exact hvw (fun h => hx.2 (Metric.ball_subset_closedBall h))
  have hcomp := weak_replacement_energy_le_on_interior_ball_of_disk_energy_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak ha hac hbc v hvc hvK hvweq
  have heqμ : volume.restrict (Metric.closedBall b a) = volume.restrict (Metric.ball b a) := by
    apply Measure.restrict_congr_set
    have hnull := measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume b a)
    filter_upwards [hnull] with x hx
    apply propext
    exact ⟨fun h => lt_of_le_of_ne h hx, fun h => Metric.ball_subset_closedBall h⟩
  rw [heqμ] at hcomp
  let hva (i : ι) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball
    (Metric.ball_subset_ball hac.le) (hvc i)
  have hveq : v =ᵐ[volume.restrict (Metric.ball b a)] q := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hvq hx
  have hgrad := quadratic_weakGrad_columns_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) Metric.isOpen_ball (Subset.rfl)
    hva hq hveq (fun _ y => A y)
  have hE : (∑ j : Fin 2, ∫ x in Metric.ball b a, A (v x)
      (WithLp.toLp 2 (fun i => (hvc i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hvc i).weakGrad x j))) =
      ∑ j : Fin 2, ∫ x in Metric.ball b a, A (q x)
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_congr_ae (hgrad.mono fun x hx => hx j)
  exact hcomp.trans_eq hE

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem exists_composed_harmonic_replacement_energy_comparison_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    {κ : Type*} [Fintype κ] {b : V} {a : ℝ} (ha : 0 < a) (hba : ‖b‖ + a < 1)
    (z : V → EuclideanSpace ℝ κ)
    (hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball b a))
    (C : κ → ℝ) (hzC : ∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |z x k| ≤ C k)
    (T : EuclideanSpace ℝ κ → F) (hT : ContDiff ℝ 1 T)
    {L : ℝ} (hL : ∀ y, ‖fderiv ℝ T y‖ ≤ L)
    (hTw : (fun x => T (z x)) =ᵐ[volume.restrict (Metric.ball b a)] w)
    (hTK : MapsTo T {y | ∀ k, |y k| ≤ C k} (range Φ)) :
    ∃ (h : V → EuclideanSpace ℝ κ)
      (hh : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => h x k) (Metric.ball b a)),
      (∀ k, DeGiorgi.MemW01p 2 (fun x => h x k - z x k) (Metric.ball b a)) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |h x k| ≤ C k) ∧
      (∀ k (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b a) φ →
        (∫ x in Metric.ball b a, inner ℝ ((hh k).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
      (∑ k, ∫ x in Metric.ball b a, ‖(hh k).weakGrad x‖ ^ 2) ≤
        (∑ k, ∫ x in Metric.ball b a, ‖(hz k).weakGrad x‖ ^ 2) ∧
      (∑ j : Fin 2, ∫ x in Metric.ball b a,
        pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
        ∑ j : Fin 2, ∫ x in Metric.ball b a,
          pullbackMetricCoefficients g r (T (h x))
            (fderiv ℝ T (h x) (WithLp.toLp 2 (fun k => (hh k).weakGrad x j)))
            (fderiv ℝ T (h x) (WithLp.toLp 2 (fun k => (hh k).weakGrad x j))) := by
  obtain ⟨h, hh, hq, htrace, hbox, htraceT, htarget, hgradient, hEuler, hminEuclid⟩ :=
    exists_harmonic_replacement_comp_of_coordinate_bounds hz C hzC T hT hL hTw hTK
  have henergy := hminEuclid z (fun k => by
    simpa only [sub_self] using DeGiorgi.smoothTest_memH01 Metric.isOpen_ball
      (DeGiorgi.IsSmoothTestOn.zero (Ω := Metric.ball b a))) hz
  refine ⟨h, hh, htrace, hbox, hEuler, henergy, ?_⟩
  have hminQ := weak_replacement_energy_le_of_memW01p_sub_of_disk_energy_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak ha hba
    (fun x => T (h x)) hq htarget htraceT
  have hcol (x : V) (j : Fin 2) :
      (WithLp.toLp 2 (fun i => (hq i).weakGrad x j) : F) =
        fderiv ℝ T (h x) (WithLp.toLp 2 (fun k => (hh k).weakGrad x j)) := by
    ext i
    exact hgradient i x j
  simpa only [hcol] using hminQ

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem exists_local_harmonic_replacement_metric_comparison_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    {κ : Type*} [Fintype κ] {b : V} {a : ℝ} (ha : 0 < a) (hba : ‖b‖ + a < 1)
    (z : V → EuclideanSpace ℝ κ)
    (hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball b a))
    (C : κ → ℝ) (hzC : ∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |z x k| ≤ C k)
    {Uc : Set (EuclideanSpace ℝ κ)} (hUc : IsOpen Uc)
    (hbox : {y : EuclideanSpace ℝ κ | ∀ k, |y k| ≤ C k} ⊆ Uc)
    (β : EuclideanSpace ℝ κ → F) (hβ : ContDiffOn ℝ ∞ β Uc)
    (hβw : (fun x => β (z x)) =ᵐ[volume.restrict (Metric.ball b a)] w)
    (hβK : MapsTo β Uc (range Φ))
    (B : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ →L[ℝ] ℝ)
    (hmetric : ∀ y ∈ Uc, ∀ v₁ v₂,
      pullbackMetricCoefficients g r (β y) (fderiv ℝ β y v₁) (fderiv ℝ β y v₂) = B y v₁ v₂) :
    ∃ (h : V → EuclideanSpace ℝ κ)
      (hh : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => h x k) (Metric.ball b a)),
      (∀ k, DeGiorgi.MemW01p 2 (fun x => h x k - z x k) (Metric.ball b a)) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |h x k| ≤ C k) ∧
      (∀ k (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b a) φ →
        (∫ x in Metric.ball b a, inner ℝ ((hh k).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0) ∧
      (∑ k, ∫ x in Metric.ball b a, ‖(hh k).weakGrad x‖ ^ 2) ≤
        (∑ k, ∫ x in Metric.ball b a, ‖(hz k).weakGrad x‖ ^ 2) ∧
      (∑ j : Fin 2, ∫ x in Metric.ball b a,
        pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
        ∑ j : Fin 2, ∫ x in Metric.ball b a, B (h x)
          (WithLp.toLp 2 (fun k => (hh k).weakGrad x j))
          (WithLp.toLp 2 (fun k => (hh k).weakGrad x j)) := by
  let K := {y : EuclideanSpace ℝ κ | ∀ k, |y k| ≤ C k}
  obtain ⟨T, hT, hTc, hTeq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact (isCompact_coordinate_box C) hUc hbox hβ
  obtain ⟨L, hL⟩ := (hT.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hTc.fderiv (𝕜 := ℝ))
  have hTeqAt (y : EuclideanSpace ℝ κ) (hy : y ∈ K) : T =ᶠ[𝓝 y] β :=
    hTeq.filter_mono (nhds_le_nhdsSet hy)
  have hTw : (fun x => T (z x)) =ᵐ[volume.restrict (Metric.ball b a)] w := by
    filter_upwards [hzC, hβw] with x hx hwx
    exact (hTeqAt (z x) hx).eq_of_nhds.trans hwx
  have hTK : MapsTo T K (range Φ) := by
    intro y hy
    rw [(hTeqAt y hy).eq_of_nhds]
    exact hβK (hbox hy)
  obtain ⟨h, hh, htrace, hbound, hEuler, henergy, hcomp⟩ :=
    exists_composed_harmonic_replacement_energy_comparison_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak ha hba
      z hz C hzC T (hT.of_le (by simp)) hL hTw hTK
  refine ⟨h, hh, htrace, hbound, hEuler, henergy, ?_⟩
  apply hcomp.trans_eq
  apply Finset.sum_congr rfl
  intro j hj
  apply integral_congr_ae
  filter_upwards [hbound] with x hx
  rw [(hTeqAt (h x) hx).eq_of_nhds, (hTeqAt (h x) hx).fderiv_eq]
  exact hmetric (h x) (hbox hx) _ _

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/HarmonicReplacement.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/HarmonicComparison.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_harmonic_replacement_comparison_with_coefficient_oscillation
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    {ε : ℝ} (hε : 0 < ε) :
    let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    let Ψ : H → M := fun y =>
      (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (y + z₀))
    let B := pullbackMetricCoefficients g Ψ
    ∃ ρ τ : ℝ, 0 < ρ ∧ 0 < τ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      (∀ y : H, (∀ k, |y k| ≤ τ) → y + z₀ ∈ chartTargetEuclid (I := 𝓘(ℝ, E)) p) ∧
      (∀ y : H, (∀ k, |y k| ≤ τ) → ‖B y - B 0‖ ≤ ε) ∧
      ContinuousOn z (Metric.closedBall x₀ ρ) ∧
      (∀ x ∈ Metric.closedBall x₀ ρ, ∀ k, |z x k| ≤ τ) ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball x₀ ρ), ∀ j : Fin 2,
          pullbackMetricCoefficients g r (w x)
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) =
          B (z x) (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))
            (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))) ∧
        ∀ (b : V) (a : ℝ), 0 < a → ‖b‖ + a < 1 → Metric.ball b a ⊆ Metric.ball x₀ ρ →
          ∃ (h : V → H) (hh : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => h x k) (Metric.ball b a)),
            (∀ k, DeGiorgi.MemW01p 2 (fun x => h x k - z x k) (Metric.ball b a)) ∧
            (∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |h x k| ≤ τ) ∧
            (∀ k (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b a) φ →
              (∫ x in Metric.ball b a, inner ℝ ((hh k).weakGrad x)
                (DeGiorgi.smoothGradField φ x)) = 0) ∧
            (∑ k, ∫ x in Metric.ball b a, ‖(hh k).weakGrad x‖ ^ 2) ≤
              (∑ k, ∫ x in Metric.ball b a, ‖(hz k).weakGrad x‖ ^ 2) ∧
            (∑ j : Fin 2, ∫ x in Metric.ball b a, pullbackMetricCoefficients g r (w x)
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
              ∑ j : Fin 2, ∫ x in Metric.ball b a, B (h x)
                (WithLp.toLp 2 (fun k => (hh k).weakGrad x j))
                (WithLp.toLp 2 (fun k => (hh k).weakGrad x j)) := by
  classical
  obtain ⟨r₀, hr₀, hball₀, hrmap, hzmap, hzc, hzback, hz₀, hzgrad⟩ :=
    exists_weak_chart_coordinates_of_continuousOn Metric.isOpen_ball hvc hv hU hr
      (fun x hx => hΦU (hvK hx)) hx₀
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let z₀ := χ (v x₀)
  let z : V → H := fun x => χ (v x) - z₀
  let Uc := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  have hUc : IsOpen Uc := chartTargetEuclid_isOpen (I := 𝓘(ℝ, E)) p
  have hz₀U : z₀ ∈ Uc := hzmap (Metric.mem_closedBall_self hr₀.le)
  let Ψ₀ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
  let Ψ : H → M := fun y => Ψ₀ (y + z₀)
  let β : H → F := Φ ∘ Ψ
  let Ushift := (fun y : H => y + z₀) ⁻¹' Uc
  have hUshift : IsOpen Ushift := hUc.preimage (continuous_id.add continuous_const)
  let chart := extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  have hΨ₀ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ₀ Uc :=
    chart.contMDiffOn_invFun.comp (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn
      (fun y hy => toEuclidean_symm_mem_target hy)
  have hBcont : ContinuousOn (pullbackMetricCoefficients g Ψ₀) Uc :=
    (contDiffOn_pullback_metric_coefficients g hUc hΨ₀).continuousOn
  have hBAt := hBcont.continuousAt (hUc.mem_nhds hz₀U)
  have hnear : Uc ∩ {y : H | ‖pullbackMetricCoefficients g Ψ₀ y -
      pullbackMetricCoefficients g Ψ₀ z₀‖ < ε} ∈ 𝓝 z₀ := by
    have hballCoeff : Metric.ball (pullbackMetricCoefficients g Ψ₀ z₀) ε ∈
        𝓝 (pullbackMetricCoefficients g Ψ₀ z₀) :=
      Metric.ball_mem_nhds (pullbackMetricCoefficients g Ψ₀ z₀) hε
    have hh := hBAt.preimage_mem_nhds hballCoeff
    apply inter_mem (hUc.mem_nhds hz₀U)
    have heq : (pullbackMetricCoefficients g Ψ₀) ⁻¹'
        Metric.ball (pullbackMetricCoefficients g Ψ₀ z₀) ε =
        {y | ‖pullbackMetricCoefficients g Ψ₀ y - pullbackMetricCoefficients g Ψ₀ z₀‖ < ε} := by
      ext y
      change dist (pullbackMetricCoefficients g Ψ₀ y) (pullbackMetricCoefficients g Ψ₀ z₀) < ε ↔ _
      rw [dist_eq_norm (pullbackMetricCoefficients g Ψ₀ y) (pullbackMetricCoefficients g Ψ₀ z₀)]
      rfl
    rwa [heq] at hh
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp hnear
  let n : ℝ := Module.finrank ℝ E
  let τ : ℝ := η / (n + 1)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hτ : 0 < τ := div_pos hη (by linarith)
  have hboxNear : ∀ y : H, (∀ k, |y k| ≤ τ) →
      y + z₀ ∈ Uc ∧ ‖pullbackMetricCoefficients g Ψ₀ (y + z₀) -
        pullbackMetricCoefficients g Ψ₀ z₀‖ < ε := by
    intro y hy
    apply hηsub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    have heq : (∑ k, EuclideanSpace.single k (y k)) = y := by ext; simp
    have hy' : ‖y‖ ≤ n * τ := by
      calc
        ‖y‖ = ‖∑ k, EuclideanSpace.single k (y k)‖ := by rw [heq]
        _ ≤ ∑ k, ‖EuclideanSpace.single k (y k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (Module.finrank ℝ E), τ := by
          apply Finset.sum_le_sum
          intro k hk
          simpa only [PiLp.norm_single, Real.norm_eq_abs] using hy k
        _ = n * τ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
    have hτeq : (n + 1) * τ = η := by dsimp only [τ]; field_simp
    linarith
  have hbox : ∀ y : H, (∀ k, |y k| ≤ τ) → y + z₀ ∈ Uc :=
    fun y hy => (hboxNear y hy).1
  have hshiftCoeff (y : H) (hy : y + z₀ ∈ Uc) :
      pullbackMetricCoefficients g Ψ y = pullbackMetricCoefficients g Ψ₀ (y + z₀) := by
    ext v₁ v₂
    have hh := pullbackMetricCoefficients_fderiv_of_eventuallyEq
      (f := fun z : H => z + z₀) (ψ := Ψ₀) (r := Ψ) (x := y) g
      (by fun_prop) ((hΨ₀.contMDiffAt (hUc.mem_nhds hy)).mdifferentiableAt (by simp))
      (Eventually.of_forall fun z => rfl) v₁ v₂
    simpa only [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.id_apply] using hh.symm
  have hBclose : ∀ y : H, (∀ k, |y k| ≤ τ) →
      ‖pullbackMetricCoefficients g Ψ y - pullbackMetricCoefficients g Ψ 0‖ ≤ ε := by
    intro y hy
    have hzero : (0 : H) + z₀ ∈ Uc := by simpa only [zero_add] using hz₀U
    rw [hshiftCoeff y (hbox y hy), hshiftCoeff 0 hzero, zero_add]
    exact (hboxNear y hy).2.le
  have hzcont : ContinuousOn z (Metric.closedBall x₀ r₀) := hzc.sub continuousOn_const
  have hzcenter : z x₀ = 0 := sub_self _
  have hopen : IsOpen (Metric.ball x₀ r₀ ∩ z ⁻¹' Metric.ball 0 τ) :=
    (hzcont.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball Metric.isOpen_ball
  have hxopen : x₀ ∈ Metric.ball x₀ r₀ ∩ z ⁻¹' Metric.ball 0 τ := by
    exact ⟨Metric.mem_ball_self hr₀, by rw [mem_preimage, hzcenter]; exact Metric.mem_ball_self hτ⟩
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hxopen)
  let ρ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hρsub : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ r₀ ∩ z ⁻¹' Metric.ball 0 τ :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀)).trans hρ₀sub
  have hρr : Metric.ball x₀ ρ ⊆ Metric.ball x₀ r₀ :=
    fun x hx => (hρsub (Metric.ball_subset_closedBall hx)).1
  have hρB : Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 :=
    fun x hx => hball₀ (Metric.ball_subset_closedBall (hρsub hx).1)
  have hzbound : ∀ x ∈ Metric.closedBall x₀ ρ, ∀ k, |z x k| ≤ τ := by
    intro x hx k
    have hh : ‖z x‖ < τ := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using (hρsub hx).2
    have hcol : |z x k| ≤ ‖z x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z x) k
    exact hcol.trans hh.le
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball x₀ ρ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let hz (k : Fin (Module.finrank ℝ E)) :=
    (DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hρr (hz₀ k)).subConst
      Metric.isOpen_ball (z₀ k)
  have hΨ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ Ushift :=
    hΨ₀.comp ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) (fun _ hy => hy)
  have hβ : ContDiffOn ℝ ∞ β Ushift := (hΦ.comp_contMDiffOn hΨ).contDiffOn
  refine ⟨ρ, τ, hρ, hτ, hρB, hbox, hBclose, hzcont.mono ?_, hzbound, hz, ?_, ?_, ?_⟩
  · exact fun x hx => Metric.ball_subset_closedBall (hρsub hx).1
  · intro x hx j
    exact hzgrad x (hρr hx) j
  · have hvwa : v =ᵐ[volume.restrict (Metric.ball x₀ ρ)] w :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hρB) hvw
    have hGvw := weakGrad_columns_ae_eq_of_ae_eq (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hρB) hv hw hvwa
    filter_upwards [hvwa, hGvw, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hGx hxρ
    intro j
    have hxB := hρB (Metric.ball_subset_closedBall hxρ)
    have hxR := Metric.ball_subset_closedBall (hρr hxρ)
    have hchart := pullbackMetricCoefficients_chart_fderiv g p hU hr
      ⟨hΦU (hvK hxB), hrmap hxR⟩
      (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
    have hzU : z x + z₀ ∈ Uc := by
      simpa only [z, sub_add_cancel, χ, p, Function.comp_def, Uc] using hzmap hxR
    have hshift := pullbackMetricCoefficients_fderiv_of_eventuallyEq
      (f := fun y : H => y + z₀) (ψ := Ψ₀) (r := Ψ) (x := z x) g
      (by fun_prop) ((hΨ₀.contMDiffAt (hUc.mem_nhds hzU)).mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => rfl)
      (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))
      (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))
    simp only [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.id_apply] at hshift
    rw [← hshift]
    have hχG : (WithLp.toLp 2 (fun k => (hz k).weakGrad x j) : H) =
        fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j)) :=
      hzgrad x (hρr hxρ) j
    rw [hχG]
    change _ = pullbackMetricCoefficients g Ψ₀ (χ (v x) - z₀ + z₀) _ _
    rw [sub_add_cancel]
    rw [← hx, ← hGx j]
    exact hchart.symm
  · intro b a ha hba hbaρ
    let hza (k : Fin (Module.finrank ℝ E)) :=
      DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hbaρ (hz k)
    have hbound : ∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |z x k| ≤ τ := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hzbound x (Metric.ball_subset_closedBall (hbaρ hx))
    have hβw : (fun x => β (z x)) =ᵐ[volume.restrict (Metric.ball b a)] w := by
      have hvwa := ae_restrict_of_ae_restrict_of_subset
        (hbaρ.trans (Metric.ball_subset_closedBall.trans hρB)) hvw
      filter_upwards [hvwa, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
      have hxρ := Metric.ball_subset_closedBall (hbaρ hxB)
      have hxR := Metric.ball_subset_closedBall (hρsub hxρ).1
      change Φ (Ψ₀ ((χ (v x) - z₀) + z₀)) = w x
      rw [sub_add_cancel]
      have hback : Ψ₀ (χ (v x)) = r (v x) := hzback x hxR
      rw [hback]
      obtain ⟨m, hm⟩ := hvK (hρB hxρ)
      rw [← hm, hleft, hm, hx]
    have hmetric (y : H) (hy : y ∈ Ushift) (v₁ v₂ : H) :
        pullbackMetricCoefficients g r (β y) (fderiv ℝ β y v₁) (fderiv ℝ β y v₂) =
          pullbackMetricCoefficients g Ψ y v₁ v₂ :=
      pullbackMetricCoefficients_comp_fderiv_of_leftInverse g
        (hΦ.mdifferentiableAt (by simp))
        ((hr.contMDiffAt (hU.mem_nhds (hΦU (mem_range_self (Ψ y))))).mdifferentiableAt (by simp))
        hleft ((hΨ.contMDiffAt (hUshift.mem_nhds hy)).mdifferentiableAt (by simp)) v₁ v₂
    exact exists_local_harmonic_replacement_metric_comparison_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak ha hba
      z hza (fun _ => τ) hbound hUshift (fun y hy => hbox y hy) β hβ hβw
      (fun y _ => mem_range_self (Ψ y)) (pullbackMetricCoefficients g Ψ) hmetric

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_harmonic_replacement_small_gradient_error_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ContinuousOn z (Metric.closedBall x₀ ρ) ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        ∀ (b : V) (a : ℝ), 0 < a → ‖b‖ + a < 1 → Metric.ball b a ⊆ Metric.ball x₀ ρ →
          ∃ (h : V → H) (hh : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => h x k) (Metric.ball b a)),
            (∀ k, DeGiorgi.MemW01p 2 (fun x => h x k - z x k) (Metric.ball b a)) ∧
            (∀ k (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b a) φ →
              (∫ x in Metric.ball b a, inner ℝ ((hh k).weakGrad x)
                (DeGiorgi.smoothGradField φ x)) = 0) ∧
            (∑ k, ∫ x in Metric.ball b a, ‖(hz k).weakGrad x - (hh k).weakGrad x‖ ^ 2) ≤
              δ * ∑ k, ∫ x in Metric.ball b a, ‖(hz k).weakGrad x‖ ^ 2 := by
  classical
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let z₀ := χ (v x₀)
  let z : V → H := fun x => χ (v x) - z₀
  let Uc := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  have hUc : IsOpen Uc := chartTargetEuclid_isOpen (I := 𝓘(ℝ, E)) p
  have hz₀U : z₀ ∈ Uc := by
    exact ⟨extChartAt 𝓘(ℝ, E) p p,
      (extChartAt 𝓘(ℝ, E) p).map_source (mem_extChartAt_source p), rfl⟩
  let Ψ₀ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
  let Ψ : H → M := fun y => Ψ₀ (y + z₀)
  let B := pullbackMetricCoefficients g Ψ
  obtain ⟨lam, hlam, hcoerce⟩ := exists_pos_mul_norm_sq_le_centered_inverse_chart_metric g p hz₀U
  let ε := δ * lam / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨ρ, τ, hρ, hτ, hρB, hbox, hclose, hzc, hzbox, hz, hzgrad, hbase, hcomp⟩ :=
    exists_chart_harmonic_replacement_comparison_with_coefficient_oscillation
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀ hε
  let Ushift := (fun y : H => y + z₀) ⁻¹' Uc
  have hUshift : IsOpen Ushift := hUc.preimage (continuous_id.add continuous_const)
  let chart := extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  have hΨ₀ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ₀ Uc :=
    chart.contMDiffOn_invFun.comp (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn
      (fun y hy => toEuclidean_symm_mem_target hy)
  have hΨ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ Ushift :=
    hΨ₀.comp ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) (fun _ hy => hy)
  let K := {y : H | ∀ k, |y k| ≤ τ}
  have hK : IsCompact K := isCompact_coordinate_box (fun _ => τ)
  have hB : ContinuousOn B K :=
    (contDiffOn_pullback_metric_coefficients g hUshift hΨ).continuousOn.mono hbox
  have hBMeas : Measurable (K.piecewise B 0) :=
    hB.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hsym : ∀ v₁ v₂ : H, B 0 v₁ v₂ = B 0 v₂ v₁ := fun _ _ => g.symm _ _ _
  refine ⟨ρ, hρ, hρB, hzc, hz, hzgrad, ?_⟩
  intro b a ha hba hsub
  obtain ⟨h, hh, htrace, hbound, hEuler, _, hmetric⟩ := hcomp b a ha hba hsub
  let hza (k : Fin (Module.finrank ℝ E)) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hsub (hz k)
  have hzK : ∀ᵐ x ∂volume.restrict (Metric.ball b a), z x ∈ K := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hzbox x (Metric.ball_subset_closedBall (hsub hx))
  have hhm : MemLp h 2 (volume.restrict (Metric.ball b a)) :=
    MemLp.of_eval_piLp fun k => (hh k).memLp
  have hzm : MemLp z 2 (volume.restrict (Metric.ball b a)) :=
    MemLp.of_eval_piLp fun k => (hza k).memLp
  have hCompMeas (f : V → H) (hfm : MemLp f 2 (volume.restrict (Metric.ball b a)))
      (hfK : ∀ᵐ x ∂volume.restrict (Metric.ball b a), f x ∈ K) :
      AEStronglyMeasurable (fun x => B (f x)) (volume.restrict (Metric.ball b a)) :=
    (hBMeas.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable.congr
      (hfK.mono fun x hx => Set.piecewise_eq_of_mem K B 0 hx)
  have hBz := hCompMeas z hzm hzK
  have hBh := hCompMeas h hhm hbound
  have hminz : (∑ j : Fin 2, ∫ x in Metric.ball b a, B (z x)
      (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))
      (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.ball b a, B (h x)
        (WithLp.toLp 2 (fun k => (hh k).weakGrad x j))
        (WithLp.toLp 2 (fun k => (hh k).weakGrad x j)) := by
    have heq : (∑ j : Fin 2, ∫ x in Metric.ball b a, B (z x)
        (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))
        (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))) =
        ∑ j : Fin 2, ∫ x in Metric.ball b a, pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hbase).mono
        fun x hx => (hx j).symm)
    exact heq.trans_le hmetric
  have herr := integral_weakGrad_difference_sq_le_of_harmonic_comparison
    Metric.isOpen_ball hza hh htrace hEuler (B 0) hsym hlam hε.le hcoerce B
    (fun v₁ v₂ => (hBz.apply_continuousLinearMap v₁).apply_continuousLinearMap v₂)
    (fun v₁ v₂ => (hBh.apply_continuousLinearMap v₁).apply_continuousLinearMap v₂)
    (hzK.mono fun x hx => hclose (z x) hx) (hbound.mono fun x hx => hclose (h x) hx) hminz
  have hfactor : 2 * ε / lam = δ := by dsimp only [ε]; field_simp
  rw [hfactor] at herr
  exact ⟨h, hh, htrace, hEuler, herr⟩

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_harmonic_replacement_comparison_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1) :
    let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    let Ψ : H → M := fun y =>
      (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (y + z₀))
    let B := pullbackMetricCoefficients g Ψ
    ∃ ρ τ : ℝ, 0 < ρ ∧ 0 < τ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      (∀ y : H, (∀ k, |y k| ≤ τ) → y + z₀ ∈ chartTargetEuclid (I := 𝓘(ℝ, E)) p) ∧
      ContinuousOn z (Metric.closedBall x₀ ρ) ∧
      (∀ x ∈ Metric.closedBall x₀ ρ, ∀ k, |z x k| ≤ τ) ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball x₀ ρ), ∀ j : Fin 2,
          pullbackMetricCoefficients g r (w x)
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) =
          B (z x) (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))
            (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))) ∧
        ∀ (b : V) (a : ℝ), 0 < a → ‖b‖ + a < 1 → Metric.ball b a ⊆ Metric.ball x₀ ρ →
          ∃ (h : V → H) (hh : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => h x k) (Metric.ball b a)),
            (∀ k, DeGiorgi.MemW01p 2 (fun x => h x k - z x k) (Metric.ball b a)) ∧
            (∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |h x k| ≤ τ) ∧
            (∀ k (φ : V → ℝ), DeGiorgi.IsSmoothTestOn (Metric.ball b a) φ →
              (∫ x in Metric.ball b a, inner ℝ ((hh k).weakGrad x)
                (DeGiorgi.smoothGradField φ x)) = 0) ∧
            (∑ k, ∫ x in Metric.ball b a, ‖(hh k).weakGrad x‖ ^ 2) ≤
              (∑ k, ∫ x in Metric.ball b a, ‖(hz k).weakGrad x‖ ^ 2) ∧
            (∑ j : Fin 2, ∫ x in Metric.ball b a, pullbackMetricCoefficients g r (w x)
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
              ∑ j : Fin 2, ∫ x in Metric.ball b a, B (h x)
                (WithLp.toLp 2 (fun k => (hh k).weakGrad x j))
                (WithLp.toLp 2 (fun k => (hh k).weakGrad x j)) := by
  classical
  obtain ⟨r₀, hr₀, hball₀, hrmap, hzmap, hzc, hzback, hz₀, hzgrad⟩ :=
    exists_weak_chart_coordinates_of_continuousOn Metric.isOpen_ball hvc hv hU hr
      (fun x hx => hΦU (hvK hx)) hx₀
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let z₀ := χ (v x₀)
  let z : V → H := fun x => χ (v x) - z₀
  let Uc := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  have hUc : IsOpen Uc := chartTargetEuclid_isOpen (I := 𝓘(ℝ, E)) p
  have hz₀U : z₀ ∈ Uc := hzmap (Metric.mem_closedBall_self hr₀.le)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp (hUc.mem_nhds hz₀U)
  let n : ℝ := Module.finrank ℝ E
  let τ : ℝ := η / (n + 1)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hτ : 0 < τ := div_pos hη (by linarith)
  have hbox : ∀ y : H, (∀ k, |y k| ≤ τ) → y + z₀ ∈ Uc := by
    intro y hy
    apply hηsub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    have heq : (∑ k, EuclideanSpace.single k (y k)) = y := by ext; simp
    have hy' : ‖y‖ ≤ n * τ := by
      calc
        ‖y‖ = ‖∑ k, EuclideanSpace.single k (y k)‖ := by rw [heq]
        _ ≤ ∑ k, ‖EuclideanSpace.single k (y k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (Module.finrank ℝ E), τ := by
          apply Finset.sum_le_sum
          intro k hk
          simpa only [PiLp.norm_single, Real.norm_eq_abs] using hy k
        _ = n * τ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
    have hτeq : (n + 1) * τ = η := by dsimp only [τ]; field_simp
    linarith
  have hzcont : ContinuousOn z (Metric.closedBall x₀ r₀) := hzc.sub continuousOn_const
  have hzcenter : z x₀ = 0 := sub_self _
  have hopen : IsOpen (Metric.ball x₀ r₀ ∩ z ⁻¹' Metric.ball 0 τ) :=
    (hzcont.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball Metric.isOpen_ball
  have hxopen : x₀ ∈ Metric.ball x₀ r₀ ∩ z ⁻¹' Metric.ball 0 τ := by
    exact ⟨Metric.mem_ball_self hr₀, by rw [mem_preimage, hzcenter]; exact Metric.mem_ball_self hτ⟩
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hxopen)
  let ρ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hρsub : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ r₀ ∩ z ⁻¹' Metric.ball 0 τ :=
    (Metric.closedBall_subset_ball (half_lt_self hρ₀)).trans hρ₀sub
  have hρr : Metric.ball x₀ ρ ⊆ Metric.ball x₀ r₀ :=
    fun x hx => (hρsub (Metric.ball_subset_closedBall hx)).1
  have hρB : Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 :=
    fun x hx => hball₀ (Metric.ball_subset_closedBall (hρsub hx).1)
  have hzbound : ∀ x ∈ Metric.closedBall x₀ ρ, ∀ k, |z x k| ≤ τ := by
    intro x hx k
    have hh : ‖z x‖ < τ := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using (hρsub hx).2
    have hcol : |z x k| ≤ ‖z x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z x) k
    exact hcol.trans hh.le
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball x₀ ρ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let hz (k : Fin (Module.finrank ℝ E)) :=
    (DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hρr (hz₀ k)).subConst
      Metric.isOpen_ball (z₀ k)
  let Ψ₀ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
  let Ψ : H → M := fun y => Ψ₀ (y + z₀)
  let β : H → F := Φ ∘ Ψ
  let Ushift := (fun y : H => y + z₀) ⁻¹' Uc
  have hUshift : IsOpen Ushift := hUc.preimage (continuous_id.add continuous_const)
  let chart := extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  have hΨ₀ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ₀ Uc :=
    chart.contMDiffOn_invFun.comp (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn
      (fun y hy => toEuclidean_symm_mem_target hy)
  have hΨ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ Ushift :=
    hΨ₀.comp ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) (fun _ hy => hy)
  have hβ : ContDiffOn ℝ ∞ β Ushift := (hΦ.comp_contMDiffOn hΨ).contDiffOn
  refine ⟨ρ, τ, hρ, hτ, hρB, hbox, hzcont.mono ?_, hzbound, hz, ?_, ?_, ?_⟩
  · exact fun x hx => Metric.ball_subset_closedBall (hρsub hx).1
  · intro x hx j
    exact hzgrad x (hρr hx) j
  · have hvwa : v =ᵐ[volume.restrict (Metric.ball x₀ ρ)] w :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hρB) hvw
    have hGvw := weakGrad_columns_ae_eq_of_ae_eq (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hρB) hv hw hvwa
    filter_upwards [hvwa, hGvw, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hGx hxρ
    intro j
    have hxB := hρB (Metric.ball_subset_closedBall hxρ)
    have hxR := Metric.ball_subset_closedBall (hρr hxρ)
    have hchart := pullbackMetricCoefficients_chart_fderiv g p hU hr
      ⟨hΦU (hvK hxB), hrmap hxR⟩
      (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
    have hzU : z x + z₀ ∈ Uc := by
      simpa only [z, sub_add_cancel, χ, p, Function.comp_def, Uc] using hzmap hxR
    have hshift := pullbackMetricCoefficients_fderiv_of_eventuallyEq
      (f := fun y : H => y + z₀) (ψ := Ψ₀) (r := Ψ) (x := z x) g
      (by fun_prop) ((hΨ₀.contMDiffAt (hUc.mem_nhds hzU)).mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => rfl)
      (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))
      (WithLp.toLp 2 (fun k => (hz k).weakGrad x j))
    simp only [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.id_apply] at hshift
    rw [← hshift]
    have hχG : (WithLp.toLp 2 (fun k => (hz k).weakGrad x j) : H) =
        fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j)) :=
      hzgrad x (hρr hxρ) j
    rw [hχG]
    change _ = pullbackMetricCoefficients g Ψ₀ (χ (v x) - z₀ + z₀) _ _
    rw [sub_add_cancel]
    rw [← hx, ← hGx j]
    exact hchart.symm
  · intro b a ha hba hbaρ
    let hza (k : Fin (Module.finrank ℝ E)) :=
      DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hbaρ (hz k)
    have hbound : ∀ᵐ x ∂volume.restrict (Metric.ball b a), ∀ k, |z x k| ≤ τ := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hzbound x (Metric.ball_subset_closedBall (hbaρ hx))
    have hβw : (fun x => β (z x)) =ᵐ[volume.restrict (Metric.ball b a)] w := by
      have hvwa := ae_restrict_of_ae_restrict_of_subset
        (hbaρ.trans (Metric.ball_subset_closedBall.trans hρB)) hvw
      filter_upwards [hvwa, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
      have hxρ := Metric.ball_subset_closedBall (hbaρ hxB)
      have hxR := Metric.ball_subset_closedBall (hρsub hxρ).1
      change Φ (Ψ₀ ((χ (v x) - z₀) + z₀)) = w x
      rw [sub_add_cancel]
      have hback : Ψ₀ (χ (v x)) = r (v x) := hzback x hxR
      rw [hback]
      obtain ⟨m, hm⟩ := hvK (hρB hxρ)
      rw [← hm, hleft, hm, hx]
    have hmetric (y : H) (hy : y ∈ Ushift) (v₁ v₂ : H) :
        pullbackMetricCoefficients g r (β y) (fderiv ℝ β y v₁) (fderiv ℝ β y v₂) =
          pullbackMetricCoefficients g Ψ y v₁ v₂ :=
      pullbackMetricCoefficients_comp_fderiv_of_leftInverse g
        (hΦ.mdifferentiableAt (by simp))
        ((hr.contMDiffAt (hU.mem_nhds (hΦU (mem_range_self (Ψ y))))).mdifferentiableAt (by simp))
        hleft ((hΨ.contMDiffAt (hUshift.mem_nhds hy)).mdifferentiableAt (by simp)) v₁ v₂
    exact exists_local_harmonic_replacement_metric_comparison_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak ha hba
      z hza (fun _ => τ) hbound hUshift (fun y hy => hbox y hy) β hβ hβw
      (fun y _ => mem_range_self (Ψ y)) (pullbackMetricCoefficients g Ψ) hmetric

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/HarmonicComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ChartEnergy.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_weak_energy_decay_of_exponent_lt_two
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    {q : ℝ} (hq2 : q < 2) :
    let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    ∃ ρ θ : ℝ, 0 < ρ ∧ 0 < θ ∧ θ < 1 / 4 ∧
      Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ContinuousOn z (Metric.closedBall x₀ ρ) ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        ∀ (b : V) (R : ℝ), 0 < R → ‖b‖ + R < 1 → Metric.ball b R ⊆ Metric.ball x₀ ρ →
          ∀ n : ℕ,
            (∑ k, ∫ x in Metric.ball b (θ ^ n * R), ‖(hz k).weakGrad x‖ ^ 2) ≤
              (θ ^ q) ^ n * ∑ k, ∫ x in Metric.ball b R, ‖(hz k).weakGrad x‖ ^ 2 := by
  obtain ⟨θ, hθ, hθ4, hθsmall⟩ := Real.exists_pos_lt_mul_rpow_lt_mul_rpow
    (A := (512 : ℝ)) (p := (2 : ℝ)) (q := q) hq2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
  have hθ1 : θ < 1 := by linarith
  have hθq : 0 < θ ^ q := Real.rpow_pos_of_pos hθ q
  let δ := min 1 (θ ^ q / 4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδq : 2 * δ ≤ θ ^ q / 2 := by
    have hh := min_le_right (1 : ℝ) (θ ^ q / 4)
    dsimp only [δ]
    linarith
  have hcontract : 256 * (1 + δ) * θ ^ 2 + 2 * δ ≤ θ ^ q := by
    rw [Real.rpow_two] at hθsmall
    have hh := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg θ)
    nlinarith
  obtain ⟨ρ, hρ, hρB, hzc, hz, hzgrad, happ⟩ :=
    exists_chart_harmonic_replacement_small_gradient_error_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀ hδ
  refine ⟨ρ, θ, hρ, hθ, hθ4, hρB, hzc, hz, hzgrad, ?_⟩
  intro b R hR hbR hball n
  let En := fun s => ∑ k, ∫ x in Metric.ball b s, ‖(hz k).weakGrad x‖ ^ 2
  have hstep (s : ℝ) (hs : 0 < s) (hsR : s ≤ R) : En (θ * s) ≤ θ ^ q * En s := by
    have hsB : Metric.ball b s ⊆ Metric.ball x₀ ρ :=
      (Metric.ball_subset_ball hsR).trans hball
    obtain ⟨h, hh, _, hEuler, herr⟩ := happ b s hs (by linarith) hsB
    let hzs (k : Fin (Module.finrank ℝ E)) :=
      DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hsB (hz k)
    have hsmall : θ * s ≤ s / 4 := by nlinarith
    have hdec := integral_weakGrad_sq_le_of_harmonic_comparison_error hs (mul_nonneg hθ.le hs.le)
      hsmall hzs hh hEuler herr
    have hrati : θ * s / s = θ := by field_simp
    rw [hrati] at hdec
    have hE : 0 ≤ En s := Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
    exact hdec.trans (mul_le_mul_of_nonneg_right hcontract hE)
  have hnpos (k : ℕ) : 0 < θ ^ k * R := mul_pos (pow_pos hθ k) hR
  have hnle (k : ℕ) : θ ^ k * R ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1.le)
  have hh := le_geom (u := fun k => En (θ ^ k * R)) hθq.le n (fun k _ => by
    have ht := hstep (θ ^ k * R) (hnpos k) (hnle k)
    have heq : θ ^ (k + 1) * R = θ * (θ ^ k * R) := by rw [pow_succ]; ring
    rwa [heq])
  simpa only [pow_zero, one_mul] using hh

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_weak_gradient_power_bound_of_exponent_lt_two
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    {q : ℝ} (hq : 0 < q) (hq2 : q < 2) :
    let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    ∃ ρ η K : ℝ, 0 < ρ ∧ 0 < η ∧ η ≤ ρ / 4 ∧ 0 ≤ K ∧
      Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ContinuousOn z (Metric.closedBall x₀ ρ) ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        ∀ b ∈ Metric.ball x₀ η, ∀ a : ℝ, 0 < a → a ≤ η →
          (∑ k, ∫ x in Metric.ball b a, ‖(hz k).weakGrad x‖ ^ 2) ≤ K * a ^ q := by
  obtain ⟨ρ, θ, hρ, hθ, hθ4, hρB, hzc, hz, hzgrad, hdec⟩ :=
    exists_chart_weak_energy_decay_of_exponent_lt_two
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀ hq2
  have hxnorm : ‖x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx₀
  let η := min (ρ / 4) ((1 - ‖x₀‖) / 4)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hηρ : η ≤ ρ / 4 := min_le_left _ _
  have hηx : ‖x₀‖ + 2 * η < 1 := by
    have hh := min_le_right (ρ / 4) ((1 - ‖x₀‖) / 4)
    dsimp only [η]
    linarith
  let M := ∑ k, ∫ x in Metric.ball x₀ ρ, ‖(hz k).weakGrad x‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
  let K := M / (θ * η) ^ q
  have hK : 0 ≤ K := div_nonneg hM (Real.rpow_nonneg (mul_nonneg hθ.le hη.le) q)
  refine ⟨ρ, η, K, hρ, hη, hηρ, hK, hρB, hzc, hz, hzgrad, ?_⟩
  intro b hb a ha haη
  have hbd : dist b x₀ < η := Metric.mem_ball.mp hb
  have hbn : ‖b‖ + η < 1 := by
    have hn : ‖b‖ ≤ dist b x₀ + ‖x₀‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (b - x₀) x₀
    linarith
  have hball : Metric.ball b η ⊆ Metric.ball x₀ ρ := by
    intro x hx
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hx, dist_triangle x b x₀])
  let En := fun s => ∑ k, ∫ x in Metric.ball b s, ‖(hz k).weakGrad x‖ ^ 2
  have hI (k : Fin (Module.finrank ℝ E)) :
      IntegrableOn (fun x => ‖(hz k).weakGrad x‖ ^ 2) (Metric.ball x₀ ρ) :=
    (hz k).weakGrad_memLp.norm.integrable_sq
  have hmono : MonotoneOn En (Ioc (0 : ℝ) η) := by
    intro s hs t ht hst
    apply Finset.sum_le_sum
    intro k hk
    exact setIntegral_mono_set ((hI k).mono_set ((Metric.ball_subset_ball ht.2).trans hball))
      (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall (Metric.ball_subset_ball hst))
  have hEM : En η ≤ M := Finset.sum_le_sum fun k _ =>
    setIntegral_mono_set (hI k) (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall hball)
  have hd (n : ℕ) : En (θ ^ n * η) ≤ (θ ^ q) ^ n * M :=
    (hdec b η hη hbn hball n).trans
      (mul_le_mul_of_nonneg_left hEM (pow_nonneg (Real.rpow_nonneg hθ.le q) n))
  exact radius_power_bound_of_geometric_decay hθ (by linarith) hη hq.le hM hmono hd a ⟨ha, haη⟩

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ChartEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/GradientHolder.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_gradient_excess_comparison_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    : let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    ∃ ρ σ A : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 ≤ A ∧
      Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        (Metric.ball x₀ (2 * σ) ⊆ Metric.ball x₀ ρ) ∧
        ∀ b ∈ Metric.ball x₀ σ, ∀ R : ℝ, 0 < R → R ≤ σ → ∀ s : ℝ, 0 ≤ s → s ≤ R / 8 →
          (∑ k, ∫ x in Metric.ball b s,
            ‖(hz k).weakGrad x - ⨍ y in Metric.ball b s, (hz k).weakGrad y‖ ^ 2) ≤
            16384 * (s / R) ^ 4 *
              (∑ k, ∫ x in Metric.ball b R,
                ‖(hz k).weakGrad x - ⨍ y in Metric.ball b R, (hz k).weakGrad y‖ ^ 2) +
            A * R ^ ((9 : ℝ) / 4) := by
  classical
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let z₀ := χ (v x₀)
  let z : V → H := fun x => χ (v x) - z₀
  let Ψ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (y + z₀))
  let B := pullbackMetricCoefficients g Ψ
  obtain ⟨ρ, τ, hρ, hτ, hρB, hbox, hzc, hzbox, hz, hzgrad, hbase, hcomp⟩ :=
    exists_chart_harmonic_replacement_comparison_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
  obtain ⟨lam, L, hlam, hcoerce, hBLip⟩ :=
    exists_centered_chart_metric_bounds_on_coordinate_box g p z₀ τ hbox
  obtain ⟨ρq, ηq, Kq, hρq, hηq, hηqρ, hKq, hρqB, hzqc, hzq, hzqgrad, hpower⟩ :=
    exists_chart_weak_gradient_power_bound_of_exponent_lt_two
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  have hηρq : Metric.ball x₀ ηq ⊆ Metric.ball x₀ ρq := Metric.ball_subset_ball (by linarith)
  let hzη (k : Fin (Module.finrank ℝ E)) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hηρq (hzq k)
  have hpCamp (b : DeGiorgi.CampanatoBall x₀ ηq) :
      (∑ k, ∫ x in Metric.ball b.center b.radius, ‖(hzη k).weakGrad x‖ ^ 2) ≤
        Kq * b.radius ^ (2 * ((3 : ℝ) / 4)) := by
    have hh := hpower b.center (b.subset_ball (Metric.mem_ball_self b.radius_pos))
      b.radius b.radius_pos b.radius_le
    norm_num at hh ⊢
    exact hh
  obtain ⟨Lz, hLz, hHolder⟩ := exists_holder_bound_of_continuous_weak_gradient_power_bound
    hηq (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1) hzη
    (hzqc.mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)))) hKq hpCamp
  have hxnorm : ‖x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx₀
  let σ := min (min (ρ / 4) (ηq / 4)) ((1 - ‖x₀‖) / 4)
  have hσ : 0 < σ := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hσρ : σ ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hση : σ ≤ ηq / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hσx : ‖x₀‖ + 2 * σ < 1 := by
    have hh := min_le_right (min (ρ / 4) (ηq / 4)) ((1 - ‖x₀‖) / 4)
    dsimp only [σ]
    linarith
  let Cerr := 2 * (L : ℝ) * (Module.finrank ℝ E + 1) * Lz / lam
  have hCerr : 0 ≤ Cerr := by dsimp only [Cerr]; positivity
  let A := 16386 * Cerr * Kq
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let K := {y : H | ∀ k, |y k| ≤ τ}
  have hK : IsCompact K := isCompact_coordinate_box (fun _ => τ)
  refine ⟨ρ, σ, A, hρ, hσ, hA, hρB, hz, hzgrad,
    Metric.ball_subset_ball (by linarith), ?_⟩
  intro b hb R hR hRσ s hs hsR
  have hbDist : dist b x₀ < σ := Metric.mem_ball.mp hb
  have hbNorm : ‖b‖ + R < 1 := by
    have hn : ‖b‖ ≤ dist b x₀ + ‖x₀‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (b - x₀) x₀
    linarith
  have hballρ : Metric.ball b R ⊆ Metric.ball x₀ ρ := by
    intro x hx
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hx, dist_triangle x b x₀])
  have hballη : Metric.ball b R ⊆ Metric.ball x₀ (ηq / 2) := by
    intro x hx
    exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hx, dist_triangle x b x₀])
  have hbη : b ∈ Metric.ball x₀ (ηq / 2) := Metric.mem_ball.mpr (by linarith)
  have hballq : Metric.ball b R ⊆ Metric.ball x₀ ρq := hballη.trans
    ((Metric.ball_subset_ball (by linarith)).trans hηρq)
  let hza (k : Fin (Module.finrank ℝ E)) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hballρ (hz k)
  let hzqa (k : Fin (Module.finrank ℝ E)) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hballq (hzq k)
  have hGq (k : Fin (Module.finrank ℝ E)) : (hza k).weakGrad =ᵐ[volume.restrict (Metric.ball b R)]
      (hzqa k).weakGrad := DeGiorgi.MemW1pWitness.ae_eq Metric.isOpen_ball (hza k) (hzqa k)
  have hEz : (∑ k, ∫ x in Metric.ball b R, ‖(hza k).weakGrad x‖ ^ 2) ≤ Kq * R ^ ((3 : ℝ) / 2) := by
    have heq : (∑ k, ∫ x in Metric.ball b R, ‖(hza k).weakGrad x‖ ^ 2) =
        ∑ k, ∫ x in Metric.ball b R, ‖(hzq k).weakGrad x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact integral_congr_ae ((hGq k).mono fun x hx => congrArg (fun a : V => ‖a‖ ^ 2) hx)
    rw [heq]
    exact hpower b (Metric.ball_subset_ball (by linarith) hbη) R hR (hRσ.trans (by linarith))
  obtain ⟨h, hh, htrace, hhK, hEuler, _, hmetric⟩ := hcomp b R hR hbNorm hballρ
  have hzK : ∀ᵐ x ∂volume.restrict (Metric.ball b R), z x ∈ K := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hzbox x (Metric.ball_subset_closedBall (hballρ hx))
  have hzb : z b ∈ K := hzbox b (Metric.ball_subset_closedBall (hballρ (Metric.mem_ball_self hR)))
  have hminz : (∑ j : Fin 2, ∫ x in Metric.ball b R, B (z x)
      (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))
      (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.ball b R, B (h x)
        (WithLp.toLp 2 (fun k => (hh k).weakGrad x j))
        (WithLp.toLp 2 (fun k => (hh k).weakGrad x j)) := by
    have heq : (∑ j : Fin 2, ∫ x in Metric.ball b R, B (z x)
        (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))
        (WithLp.toLp 2 (fun k => (hza k).weakGrad x j))) =
        ∑ j : Fin 2, ∫ x in Metric.ball b R, pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hballρ hbase).mono
        fun x hx => (hx j).symm)
    exact heq.trans_le hmetric
  have herr := integral_weakGrad_difference_sq_le_of_holder_harmonic_comparison hR
    (by norm_num : (0 : ℝ) ≤ 3 / 4) hLz hza hh htrace hEuler B hK hzK hhK hzb hBLip
    (fun v₁ v₂ => g.symm _ _ _) hlam (hcoerce (z b) hzb)
    (fun x hx => hHolder x (hballη hx) b hbη) hminz
  have hD : (∑ k, ∫ x in Metric.ball b R, ‖(hza k).weakGrad x - (hh k).weakGrad x‖ ^ 2) ≤
      Cerr * Kq * R ^ ((9 : ℝ) / 4) := by
    have hc : (2 * (L : ℝ) * (Fintype.card (Fin (Module.finrank ℝ E)) + 1) * Lz / lam) = Cerr := by
      simp only [Fintype.card_fin, Cerr]
    rw [hc] at herr
    apply herr.trans
    have hp := mul_le_mul_of_nonneg_left hEz
      (mul_nonneg hCerr (Real.rpow_nonneg hR.le ((3 : ℝ) / 4)))
    have hid : Cerr * R ^ ((3 : ℝ) / 4) * (Kq * R ^ ((3 : ℝ) / 2)) =
        Cerr * Kq * R ^ ((9 : ℝ) / 4) := by
      rw [show (9 : ℝ) / 4 = 3 / 4 + 3 / 2 by norm_num, Real.rpow_add hR]
      ring
    exact hp.trans_eq hid
  have hexcess := integral_weakGrad_sub_average_sq_le_of_harmonic_comparison hR hs hsR hza hh hEuler
  have hratio : 0 ≤ s / R ∧ s / R ≤ 1 := ⟨div_nonneg hs hR.le, (div_le_one hR).mpr (by linarith)⟩
  have hpow : (s / R) ^ 4 ≤ 1 := pow_le_one₀ hratio.1 hratio.2
  have hcoef : 2 + 16384 * (s / R) ^ 4 ≤ 16386 := by linarith
  have hstep := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2 + 16384 * (s / R) ^ 4)
  have hstep' := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg (mul_nonneg hCerr hKq) (Real.rpow_nonneg hR.le ((9 : ℝ) / 4)))
  have hsum := add_le_add_right (hstep.trans hstep')
    (16384 * (s / R) ^ 4 * ∑ k, ∫ x in Metric.ball b R,
      ‖(hza k).weakGrad x - ⨍ y in Metric.ball b R, (hza k).weakGrad y‖ ^ 2)
  have ht := hexcess.trans hsum
  simpa only [A, hza, DeGiorgi.MemW1pWitness.restrict, mul_assoc] using ht

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_gradient_excess_power_bound_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    : let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    ∃ ρ σ K : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 ≤ K ∧
      Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        (Metric.ball x₀ (2 * σ) ⊆ Metric.ball x₀ ρ) ∧
        ∀ b ∈ Metric.ball x₀ σ, ∀ s : ℝ, 0 < s → s ≤ σ →
          (∑ k, ∫ x in Metric.ball b s,
            ‖(hz k).weakGrad x - ⨍ y in Metric.ball b s, (hz k).weakGrad y‖ ^ 2) ≤
            K * s ^ ((9 : ℝ) / 4) := by
  obtain ⟨ρ, σ, A, hρ, hσ, hA, hρB, hz, hzgrad, hσρ, hexcess⟩ :=
    exists_chart_gradient_excess_comparison_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
  let M := ∑ k, ∫ x in Metric.ball x₀ ρ, ‖(hz k).weakGrad x‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
  obtain ⟨K, hK, hpower⟩ := exists_uniform_radius_power_bound_of_decay
    (M := M) (p := 4) (q := (9 : ℝ) / 4) hσ (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) ≤ 16384) hA hM (by norm_num) (by norm_num)
  refine ⟨ρ, σ, K, hρ, hσ, hK, hρB, hz, hzgrad, hσρ, ?_⟩
  intro b hb s hs hsσ
  have hball : Metric.ball b σ ⊆ Metric.ball x₀ ρ := by
    apply Set.Subset.trans _ hσρ
    intro x hx
    exact Metric.mem_ball.mpr (by
      linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hb, dist_triangle x b x₀])
  let : IsFiniteMeasure (volume.restrict (Metric.ball b σ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let Ex := fun a => ∑ k, ∫ x in Metric.ball b a,
    ‖(hz k).weakGrad x - ⨍ y in Metric.ball b a, (hz k).weakGrad y‖ ^ 2
  have hLp (k : Fin (Module.finrank ℝ E)) :
      MemLp (hz k).weakGrad 2 (volume.restrict (Metric.ball b σ)) :=
    (hz k).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hball)
  have hmono : MonotoneOn Ex (Ioc (0 : ℝ) σ) := by
    intro a ha d hd had
    exact Finset.sum_le_sum fun k _ =>
      monotoneOn_integral_norm_sub_average_sq_ball (hLp k) ha hd had
  have hEx : 0 ≤ Ex σ := Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _
  have hExM : Ex σ ≤ M := by
    apply Finset.sum_le_sum
    intro k hk
    have hh := integral_norm_sub_average_sq_le_integral_norm_sub_sq (hLp k) (0 : V)
    simp only [sub_zero] at hh
    exact hh.trans (setIntegral_mono_set (hz k).weakGrad_memLp.norm.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hball))
  apply hpower Ex hmono hEx hExM _ s ⟨hs, hsσ⟩
  intro a ha d hd hda
  have hh := hexcess b hb a ha.1 ha.2 d hd.le (by linarith)
  simpa only [Ex, Real.rpow_ofNat] using hh

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_chart_holder_weak_gradient_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1))
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1)
    : let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let z₀ := χ (v x₀)
    let z : V → H := fun x => χ (v x) - z₀
    ∃ ρ σ : ℝ, 0 < ρ ∧ 0 < σ ∧
      Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
            fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) ∧
        (Metric.ball x₀ (2 * σ) ⊆ Metric.ball x₀ ρ) ∧
        ∃ (G : Fin (Module.finrank ℝ E) → V → V) (C : Fin (Module.finrank ℝ E) → ℝ),
          (∀ k, 0 ≤ C k) ∧
          (∀ k, G k =ᵐ[volume.restrict (Metric.ball x₀ σ)] (hz k).weakGrad) ∧
          (∀ k, ContinuousOn (G k) (Metric.ball x₀ (σ / 2))) ∧
          ∀ k, ∀ x ∈ Metric.ball x₀ (σ / 2), ∀ y ∈ Metric.ball x₀ (σ / 2),
            ‖G k x - G k y‖ ≤ C k * ‖x - y‖ ^ ((1 : ℝ) / 8) := by
  obtain ⟨ρ, σ, K, hρ, hσ, hK, hρB, hz, hzgrad, hσρ, hpower⟩ :=
    exists_chart_gradient_excess_power_bound_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hx₀
  have hball : Metric.ball x₀ σ ⊆ Metric.ball x₀ ρ :=
    (Metric.ball_subset_ball (by linarith : σ ≤ 2 * σ)).trans hσρ
  refine ⟨ρ, σ, hρ, hσ, hρB, hz, hzgrad, hσρ, ?_⟩
  apply exists_holder_representative_of_gradient_excess_bound hσ
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1) hK
    (fun k => (hz k).weakGrad_memLp.mono_measure (Measure.restrict_mono_set volume hball))
  intro b
  have hh := hpower b.center (b.subset_ball (Metric.mem_ball_self b.radius_pos))
    b.radius b.radius_pos b.radius_le
  norm_num at hh ⊢
  exact hh

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/GradientHolder.lean ======
