-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/CoordinateVariation.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ContinuousRepresentative.lean, DifferentialGeometry/Geometry/HarmonicMap/Variation.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/FirstVariation.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/WeakHarmonicMap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Submission.DG.Analysis.Sobolev.Euclidean.MetricEnergy.FirstVariation
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.InteriorEnergy
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Campanato
import Submission.DG.Analysis.Integration.Measure.ContinuousRepresentative
import Submission.DG.Topology.MetricSpace.HolderContinuity
import Submission.DG.Analysis.Sobolev.Euclidean.WitnessCongruence
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Submission.DG.Analysis.Sobolev.Euclidean.Composition
import Submission.DG.Geometry.Metric.Pullback.Retraction
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.WeakReplacement
import Submission.DG.Geometry.HarmonicMap.WeakCoordinates
import Submission.DG.Geometry.Metric.Pullback.Chart
import Submission.DG.Geometry.HarmonicMap.WeakEquation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/CoordinateVariation.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d m n : ℕ} [NeZero d]
local notation "P" => EuclideanSpace ℝ (Fin d)
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "F" => EuclideanSpace ℝ (Fin n)

private theorem restrict_ball_eq_restrict_closedBall (x₀ : P) (a : ℝ) :
    volume.restrict (Metric.ball x₀ a) = volume.restrict (Metric.closedBall x₀ a) := by
  apply Measure.restrict_congr_set
  have hz : ∀ᵐ x : P ∂volume, x ∉ Metric.sphere x₀ a :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume x₀ a)
  filter_upwards [hz] with x hx
  apply propext
  change dist x x₀ < a ↔ dist x x₀ ≤ a
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩

theorem integral_metric_energy_variation_eq_zero_of_coordinate_replacement
    {Ω : Set P} (hΩ : IsOpen Ω) {x₀ : P} {a c : ℝ}
    (hac : a < c) (hball : Metric.closedBall x₀ c ⊆ Ω)
    {z : P → E} (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) Ω)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hzK : ∀ᵐ x ∂volume.restrict Ω, z x ∈ K)
    (β : E → F) (hβ : ContDiffOn ℝ ∞ β U)
    {f : P → F}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (hβz : (fun x => β (z x)) =ᵐ[volume.restrict Ω] f)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ 1 B U) (hsym : ∀ y ∈ K, ∀ v w, B y v w = B y w v)
    {T : Set F} (hβT : MapsTo β U T)
    (hmetric : ∀ y ∈ U, ∀ v w, A (β y) (fderiv ℝ β y v) (fderiv ℝ β y w) = B y v w)
    (hbase : ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin d,
      A (f x) (DeGiorgi.weakGradientColumn hf x j) (DeGiorgi.weakGradientColumn hf x j) =
        B (z x) (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j))
    (hmin : ∀ (q : P → F)
      (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball x₀ c)),
      (∀ᵐ x ∂volume.restrict (Metric.ball x₀ c), q x ∈ T) →
      q =ᵐ[volume.restrict (Metric.ball x₀ c \ Metric.closedBall x₀ a)] f →
      (∑ j : Fin d, ∫ x in Metric.closedBall x₀ a,
        A (f x) (DeGiorgi.weakGradientColumn hf x j) (DeGiorgi.weakGradientColumn hf x j)) ≤
      ∑ j : Fin d, ∫ x in Metric.closedBall x₀ a,
        A (q x) (DeGiorgi.weakGradientColumn hq x j) (DeGiorgi.weakGradientColumn hq x j))
    {φ : P → E} (hφ : ContDiff ℝ ∞ φ) (hφa : tsupport φ ⊆ Metric.ball x₀ a) :
    (∫ x in Metric.ball x₀ a, ∑ j : Fin d,
      ((fderiv ℝ B (z x) (φ x)) (DeGiorgi.weakGradientColumn hz x j)
          (DeGiorgi.weakGradientColumn hz x j) +
        2 * B (z x) (DeGiorgi.weakGradientColumn hz x j)
          (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 := by
  classical
  have haΩ : Metric.ball x₀ a ⊆ Ω :=
    (Metric.ball_subset_ball hac.le).trans (Metric.ball_subset_closedBall.trans hball)
  let hza (i : Fin m) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball haΩ (hz i)
  have hzKa : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ a), z x ∈ K :=
    ae_mono (Measure.restrict_mono_set volume haΩ) hzK
  have hφs : HasCompactSupport φ :=
    (isCompact_closedBall x₀ a).of_isClosed_subset (isClosed_tsupport φ)
      (hφa.trans Metric.ball_subset_closedBall)
  obtain ⟨δ₁, hδ₁, hq⟩ := Euclidean.exists_coordinate_affine_variation_memW1p
    hΩ hz hK hU hKU hzK β hβ hball hφ hφs
  obtain ⟨P₀, hP₀⟩ := hφ.continuous.bounded_above_of_compact_support hφs
  let Cφ := max P₀ 0
  have hCφ : 0 ≤ Cφ := le_max_right _ _
  have hφbound (x : P) : ‖φ x‖ ≤ Cφ := (hP₀ x).trans (le_max_left _ _)
  obtain ⟨δ₂, hδ₂, C, _, hbound⟩ := exists_compact_metric_range_bounds hU hB hK hKU Cφ hCφ
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have haffmin : ∀ᶠ t in 𝓝 (0 : ℝ), metricDirichletEnergy B hza ≤
      metricDirichletEnergy B
        (DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hza hφ hφs t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < min δ₁ δ₂ := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    obtain ⟨hqt, hqU, hqgrad, hqoff⟩ := hq t (ht'.trans_le (min_le_left _ _))
    let qt : P → F := fun x => β (z x + t • φ x)
    have hqT : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ c), qt x ∈ T :=
      hqU.mono fun x hx => hβT hx
    have hsub : Metric.ball x₀ c \ Metric.closedBall x₀ a ⊆ Ω :=
      sdiff_subset.trans (Metric.ball_subset_closedBall.trans hball)
    have hqf : qt =ᵐ[volume.restrict (Metric.ball x₀ c \ Metric.closedBall x₀ a)] f := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub) hβz,
        ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff measurableSet_closedBall)]
        with x hx hxS
      exact (hqoff x (fun hxφ => hxS.2
        (Metric.ball_subset_closedBall (hφa hxφ)))).trans hx
    have hcomparison := hmin qt hqt hqT hqf
    let haff := DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hza hφ hφs t
    have hbaseEq (j : Fin d) : (∫ x in Metric.closedBall x₀ a,
        A (f x) (DeGiorgi.weakGradientColumn hf x j) (DeGiorgi.weakGradientColumn hf x j)) =
        ∫ x in Metric.ball x₀ a,
          B (z x) (DeGiorgi.weakGradientColumn hza x j) (DeGiorgi.weakGradientColumn hza x j) := by
      rw [← restrict_ball_eq_restrict_closedBall]
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono_set volume haΩ) hbase] with x hx
      exact hx j
    have hvarEq (j : Fin d) : (∫ x in Metric.closedBall x₀ a,
        A (qt x) (DeGiorgi.weakGradientColumn hqt x j) (DeGiorgi.weakGradientColumn hqt x j)) =
        ∫ x in Metric.ball x₀ a, B (z x + t • φ x)
          (DeGiorgi.weakGradientColumn haff x j) (DeGiorgi.weakGradientColumn haff x j) := by
      rw [← restrict_ball_eq_restrict_closedBall]
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono_set volume
        (Metric.ball_subset_ball hac.le)) hqgrad,
        ae_mono (Measure.restrict_mono_set volume (Metric.ball_subset_ball hac.le)) hqU]
        with x hx hxU
      rw [hx j]
      change A (β (z x + t • φ x))
        (fderiv ℝ β (z x + t • φ x) _) (fderiv ℝ β (z x + t • φ x) _) = _
      rw [hmetric _ hxU]
      change B (z x + t • φ x) _ _ = B (z x + t • φ x)
        (DeGiorgi.weakGradientColumn
          (DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hza hφ hφs t) x j)
        (DeGiorgi.weakGradientColumn
          (DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hza hφ hφs t) x j)
      rw [DeGiorgi.weakGradientColumn_componentAffineVariationWitness]
      rfl
    have hbaseInt (j : Fin d) := integrable_metric_weakGradientColumn_of_compact_range
      hza hK hzKa B (hB.continuousOn.mono hKU) j
    have hBm : Measurable (U.piecewise B 0) :=
      hB.continuousOn.measurable_piecewise continuous_zero.continuousOn hU.measurableSet
    have haffM : MemLp (fun x => z x + t • φ x) 2 (volume.restrict (Metric.ball x₀ a)) :=
      MemLp.of_eval_piLp fun i => (haff i).memLp
    have hBaff : AEStronglyMeasurable (fun x => B (z x + t • φ x))
        (volume.restrict (Metric.ball x₀ a)) := by
      apply (hBm.comp_aemeasurable haffM.aemeasurable).aestronglyMeasurable.congr
      filter_upwards [hzKa] with x hx
      exact Set.piecewise_eq_of_mem U B 0
        (hbound (z x) hx (φ x) (hφbound x) t (ht'.trans_le (min_le_right _ _))).1
    have hBbound : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ a), ‖B (z x + t • φ x)‖ ≤ C :=
      hzKa.mono fun x hx =>
        (hbound (z x) hx (φ x) (hφbound x) t (ht'.trans_le (min_le_right _ _))).2.1
    have hvarInt (j : Fin d) := integrable_quadratic_weakGradientColumn haff
      (fun x => B (z x + t • φ x)) hBaff hBbound j
    simp_rw [hbaseEq, hvarEq] at hcomparison
    unfold metricDirichletEnergy
    rw [integral_finsetSum _ (fun j _ => hbaseInt j), integral_finsetSum _ (fun j _ => hvarInt j)]
    exact hcomparison
  exact integral_metric_energy_variation_eq_zero_of_eventually_energy_le
    Metric.isOpen_ball hza hU hB hK hKU hzKa hsym hφ hφs haffmin

end DifferentialGeometry.Analysis.Sobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/CoordinateVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ContinuousRepresentative.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_local_holder_representative_of_disk_energy_minimizing_sequence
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
    : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ x₀ : V, ‖x₀‖ < 1 →
      ∃ (a C : ℝ) (v : V → F), 0 < a ∧ 0 ≤ C ∧
        Metric.ball x₀ a ⊆ Metric.ball (0 : V) 1 ∧
        (v =ᵐ[volume.restrict (Metric.ball x₀ a)] w) ∧
        ∀ x ∈ Metric.ball x₀ (a / 2), ∀ y ∈ Metric.ball x₀ (a / 2),
          ‖v x - v y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨α, hα, hα1, hpower⟩ :=
    exists_weak_gradient_power_bound_on_interior_balls_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  refine ⟨α, hα, hα1, ?_⟩
  intro x₀ hx₀
  let t := (‖x₀‖ + 1) / 2
  have ht : 0 < t := by dsimp only [t]; linarith [norm_nonneg x₀]
  have ht1 : t < 1 := by dsimp only [t]; linarith
  have hx₀t : ‖x₀‖ < t := by dsimp only [t]; linarith
  obtain ⟨δ, K, hδ, _, hK, hgrad⟩ := hpower t ht ht1
  let a := min δ ((t - ‖x₀‖) / 2)
  have ha : 0 < a := lt_min hδ (by linarith)
  have haδ : a ≤ δ := min_le_left _ _
  have hxa : ‖x₀‖ + a < t := by
    have hm := min_le_right δ ((t - ‖x₀‖) / 2)
    dsimp only [a]
    linarith
  have hball : Metric.ball x₀ a ⊆ Metric.ball (0 : V) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x - x₀‖ < a := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
    linarith
  have hcamp (i : ι) : ∃ C : ℝ, DeGiorgi.HasCampanatoBound (fun x => w x i) x₀ a α C := by
    have henergy (b : DeGiorgi.CampanatoBall x₀ a) :
        (∫ x in Metric.ball b.center b.radius, ‖(hw i).weakGrad x‖ ^ 2) ≤
          K * b.radius ^ (2 * α) := by
      have hb : b.center ∈ Metric.ball x₀ a :=
        b.subset_ball (Metric.mem_ball_self b.radius_pos)
      have hb' : ‖b.center - x₀‖ < a := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hb
      have hn : ‖b.center‖ ≤ ‖b.center - x₀‖ + ‖x₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (b.center - x₀) x₀
      exact hgrad b.center (by linarith) b.radius b.radius_pos (b.radius_le.trans haδ) i
    obtain ⟨C, _, hC⟩ :=
      exists_campanato_bound_of_weak_gradient_energy
        (hw i) hball hK henergy
    exact ⟨C, hC⟩
  obtain ⟨v, C, hC, hv, hholder⟩ :=
    exists_holder_representative_of_component_campanato_bounds
      ha hα hα1 hcamp
  exact ⟨a, C, v, ha, hC, hball, hv, hholder⟩

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_continuous_weak_representative_of_disk_energy_minimizing_sequence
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
    : ∃ (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1)),
      ContinuousOn v (Metric.ball (0 : V) 1) ∧
      (v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w) ∧
      MapsTo v (Metric.ball (0 : V) 1) (range Φ) ∧
      (∀ i, (hv i).weakGrad = (hw i).weakGrad) ∧
      ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ x₀ : V, ‖x₀‖ < 1 →
        ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ Metric.ball x₀ a ⊆ Metric.ball (0 : V) 1 ∧
          ∀ x ∈ Metric.ball x₀ a, ∀ y ∈ Metric.ball x₀ a,
            ‖v x - v y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨α, hα, hα1, hlocal⟩ :=
    exists_local_holder_representative_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  have hloc : ∀ x ∈ Metric.ball (0 : V) 1, ∃ (U : Set V) (f : V → F),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Metric.ball (0 : V) 1 ∧ ContinuousOn f U ∧
        f =ᵐ[volume.restrict U] w := by
    intro x hx
    have hx' : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨a, C, f, ha, hC, hball, hfw, hholder⟩ := hlocal x hx'
    have hhalf : Metric.ball x (a / 2) ⊆ Metric.ball x a :=
      Metric.ball_subset_ball (by linarith)
    exact ⟨Metric.ball x (a / 2), f, Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
      hhalf.trans hball, continuousOn_of_norm_sub_le_rpow hC hα hholder,
      ae_restrict_of_ae_restrict_of_subset hhalf hfw⟩
  obtain ⟨v, hvc, hvw⟩ := exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq volume hloc
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ range Φ :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ) := by
    apply MeasureTheory.ContinuousOn.mapsTo_of_ae_mem_closed volume Metric.isOpen_ball
      hK.isClosed hvc
    filter_upwards [hvw, hwK] with x hx hKx
    rwa [hx]
  let hv (i : ι) := (hw i).congr
    (hvw.symm.mono fun x hx => congrArg (fun z : F => z i) hx)
  refine ⟨v, hv, hvc, hvw, hvK, fun i => rfl, α, hα, hα1, ?_⟩
  intro x₀ hx₀
  obtain ⟨a, C, f, ha, hC, hball, hfw, hholder⟩ := hlocal x₀ hx₀
  have hhalf : Metric.ball x₀ (a / 2) ⊆ Metric.ball x₀ a :=
    Metric.ball_subset_ball (by linarith)
  have hsub : Metric.ball x₀ (a / 2) ⊆ Metric.ball (0 : V) 1 := hhalf.trans hball
  have hvc' : ContinuousOn v (Metric.ball x₀ (a / 2)) := hvc.mono hsub
  have hfc : ContinuousOn f (Metric.ball x₀ (a / 2)) :=
    continuousOn_of_norm_sub_le_rpow hC hα hholder
  have hvwa : v =ᵐ[volume.restrict (Metric.ball x₀ (a / 2))] w :=
    ae_restrict_of_ae_restrict_of_subset hsub hvw
  have hfwa : f =ᵐ[volume.restrict (Metric.ball x₀ (a / 2))] w :=
    ae_restrict_of_ae_restrict_of_subset hhalf hfw
  have hvf : EqOn v f (Metric.ball x₀ (a / 2)) :=
    volume.eqOn_open_of_ae_eq (hvwa.trans hfwa.symm) Metric.isOpen_ball hvc' hfc
  refine ⟨a / 2, C, by positivity, hC, hsub, ?_⟩
  intro x hx y hy
  rw [hvf hx, hvf hy]
  exact hholder x hx y hy

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ContinuousRepresentative.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/Variation.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {d n : ℕ}

local notation "P" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

theorem exists_retracted_affine_variation_memW1p_energy_eq
    (g : SmoothRiemannianMetric I M) {Φ : M → F} {r : F → M} {U V : Set F}
    (hΦ : ContMDiff I 𝓘(ℝ, F) 1 Φ) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 1 r U) (hleft : Function.LeftInverse r Φ)
    (hV : IsOpen V) (hΦV : range Φ ⊆ V) (hVU : V ⊆ U)
    (T : F → F) (hT : ContDiff ℝ 1 T) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ T y‖ ≤ C) (hTV : EqOn T (Φ ∘ r) V)
    {Ω : Set P} (hΩ : IsOpen Ω) {f : P → F}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ range Φ)
    {c : P} {a : ℝ} (hball : Metric.closedBall c a ⊆ Ω)
    {φ : P → F} (hφ : ContDiff ℝ ∞ φ)
    (hφB : tsupport φ ⊆ Metric.ball c a) (t : ℝ)
    (htV : ∀ᵐ x ∂volume.restrict (Metric.ball c a), f x + t • φ x ∈ V) :
    ∃ hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => T (f x + t • φ x) i)
        (Metric.ball c a),
      (∀ x j, DeGiorgi.weakGradientColumn hw x j =
        fderiv ℝ T (f x + t • φ x)
          (DeGiorgi.weakGradientColumn hf x j +
            t • fderiv ℝ φ x (EuclideanSpace.single j 1))) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball c a), T (f x + t • φ x) ∈ range Φ) ∧
      (∀ᵐ x ∂volume.restrict Ω, x ∉ tsupport φ → T (f x + t • φ x) = f x) ∧
      (∃ b : ℝ, b < a ∧ tsupport φ ⊆ Metric.ball c b ∧
        ∀ᵐ x ∂volume.restrict Ω, x ∉ Metric.ball c b → T (f x + t • φ x) = f x) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball c a), ∀ j : Fin d,
        pullbackMetricCoefficients g r (T (f x + t • φ x))
          (DeGiorgi.weakGradientColumn hw x j) (DeGiorgi.weakGradientColumn hw x j) =
        pullbackMetricCoefficients g r (f x + t • φ x)
          (DeGiorgi.weakGradientColumn hf x j +
            t • fderiv ℝ φ x (EuclideanSpace.single j 1))
          (DeGiorgi.weakGradientColumn hf x j +
            t • fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
  have hφs : HasCompactSupport φ :=
    (isCompact_closedBall c a).of_isClosed_subset (isClosed_tsupport φ)
      (hφB.trans Metric.ball_subset_closedBall)
  let haff := DeGiorgi.componentAffineVariationWitness hΩ hf hφ hφs t
  obtain ⟨hw, hgrad⟩ := Analysis.Sobolev.Euclidean.exists_memW1pWitnesses_comp_contDiff_on_ball
    hΩ haff T hT hC hball
  have hcolumn (x : P) (j : Fin d) : DeGiorgi.weakGradientColumn hw x j =
      fderiv ℝ T (f x + t • φ x)
        (DeGiorgi.weakGradientColumn hf x j +
          t • fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
    rw [← DeGiorgi.weakGradientColumn_componentAffineVariationWitness hΩ hf hφ hφs t x j]
    ext i
    exact hgrad i x j
  have hmetric {y : F} (hy : y ∈ V) (v w : F) :
      pullbackMetricCoefficients g r (T y)
        (fderiv ℝ T y v) (fderiv ℝ T y w) = pullbackMetricCoefficients g r y v w := by
    have heq : T =ᶠ[𝓝 y] Φ ∘ r := hTV.eventuallyEq_of_mem (hV.mem_nhds hy)
    rw [heq.eq_of_nhds, heq.fderiv_eq]
    exact pullbackMetricCoefficients_fderiv_retraction_of_contMDiffOn g
      hΦ hU hr (hΦV.trans hVU) hleft (hVU hy) v w
  have houtside : ∀ᵐ x ∂volume.restrict Ω,
      x ∉ tsupport φ → T (f x + t • φ x) = f x := by
    filter_upwards [hfK] with x hx
    intro hxφ
    rw [DeGiorgi.affineVariation_eq_of_notMem_tsupport t hxφ, hTV (hΦV hx)]
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    exact congrArg Φ (hleft p)
  refine ⟨hw, hcolumn, ?_, houtside, ?_, ?_⟩
  · filter_upwards [htV] with x hx
    rw [hTV hx]
    exact mem_range_self (r (f x + t • φ x))
  · obtain ⟨b, hba, hφb⟩ := exists_lt_subset_ball (isClosed_tsupport φ) hφB
    refine ⟨b, hba, hφb, ?_⟩
    filter_upwards [houtside] with x hx
    intro hxb
    exact hx (fun hx' => hxb (hφb hx'))
  · filter_upwards [htV] with x hx
    intro j
    rw [hcolumn x j]
    exact hmetric hx _ _

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/Variation.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/FirstVariation.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

private theorem restrict_ball_eq_restrict_closedBall_plane (a : ℝ) :
    volume.restrict (Metric.ball (0 : V) a) =
      volume.restrict (Metric.closedBall (0 : V) a) := by
  rw [← (measurePreserving_complex_plane_repr_ball a).map_eq,
    ← (measurePreserving_complex_plane_repr_closedBall a).map_eq,
    restrict_ball_eq_restrict_closedBall_complex]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ (Fin n)

theorem integral_pullback_metric_energy_variation_eq_zero_of_disk_energy_minimizing_sequence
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
    {φ : V → F} (hφ : ContDiff ℝ ∞ φ) (hφB : tsupport φ ⊆ Metric.ball (0 : V) 1) :
    (∫ x in Metric.ball (0 : V) 1, ∑ j : Fin 2,
      ((fderiv ℝ (pullbackMetricCoefficients g r) (w x) (φ x))
        (DeGiorgi.weakGradientColumn hw x j) (DeGiorgi.weakGradientColumn hw x j) +
      2 * pullbackMetricCoefficients g r (w x) (DeGiorgi.weakGradientColumn hw x j)
        (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 := by
  classical
  let A := pullbackMetricCoefficients g r
  let K := range Φ
  have hK : IsCompact K := isCompact_range hΦ.continuous
  have hA : ContDiffOn ℝ 1 A U :=
    (contDiffOn_pullback_metric_coefficients g hU hr).of_le (by simp)
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ K :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun _ => mem_range_self _)
  have hφs : HasCompactSupport φ :=
    (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport φ)
      (hφB.trans Metric.ball_subset_closedBall)
  obtain ⟨a₀, ha₀, hφa₀⟩ := exists_lt_subset_ball (isClosed_tsupport φ) hφB
  let a : ℝ := max a₀ (1 / 2)
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have ha1 : a < 1 := max_lt ha₀ (by norm_num)
  have hφa : tsupport φ ⊆ Metric.ball (0 : V) a :=
    hφa₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let c : ℝ := (a + 1) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hc1 : c < 1 := by dsimp only [c]; linarith
  let hwa (i : Fin n) : DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball (0 : V) a) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball (Metric.ball_subset_ball ha1.le) (hw i)
  have hwKa : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) a), w x ∈ K :=
    ae_mono (Measure.restrict_mono_set volume (Metric.ball_subset_ball ha1.le)) hwK
  have hret : ContDiffOn ℝ ∞ (Φ ∘ r) U := (hΦ.comp_contMDiffOn hr).contDiffOn
  have hretK : MapsTo (Φ ∘ r) U K := fun y _ => mem_range_self _
  have hretfix : ∀ y ∈ K, (Φ ∘ r) y = y := by
    rintro y ⟨p, rfl⟩
    exact congrArg Φ (hleft p)
  obtain ⟨Ut, T, L, hUt, hKUt, hUtU, hTeq, hT, _, _, hTL, _, _⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_retraction_extension_fderiv_bound
      hK hU hΦU (Φ ∘ r) hret hretK hretfix
  obtain ⟨P₀, hP₀⟩ := hφ.continuous.bounded_above_of_compact_support hφs
  let P : ℝ := max P₀ 0
  have hP : 0 ≤ P := le_max_right _ _
  have hPφ (x : V) : ‖φ x‖ ≤ P := (hP₀ x).trans (le_max_left _ _)
  obtain ⟨δ, hδ, C, _, hbound⟩ := exists_compact_metric_range_bounds
    hUt (hA.mono hUtU) hK hKUt P hP
  have hsym (y : F) (_hy : y ∈ K) (v z : F) : A y v z = A y z v := by
    exact g.symm (r y) _ _
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), metricDirichletEnergy A hwa ≤
      metricDirichletEnergy A
        (DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hwa hφ hφs t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have htδ : |t| < δ := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have htU : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) c), w x + t • φ x ∈ Ut := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume
        (Metric.ball_subset_ball hc1.le)) hwK] with x hx
      exact (hbound (w x) hx (φ x) (hPφ x) t htδ).1
    obtain ⟨hqt, _, hqtK, hqtOutside, _, hqtEnergy⟩ :=
      exists_retracted_affine_variation_memW1p_energy_eq g (hΦ.of_le (by simp)) hU
        (hr.of_le (by simp)) hleft hUt hKUt hUtU T (hT.of_le (by simp)) hTL hTeq
        Metric.isOpen_ball hw hwK (Metric.closedBall_subset_ball hc1)
        hφ (hφa.trans (Metric.ball_subset_ball hac.le)) t htU
    have hqtCollar : (fun x => T (w x + t • φ x)) =ᵐ[
        volume.restrict (Metric.ball (0 : V) c \ Metric.closedBall 0 a)] w := by
      have hsub : Metric.ball (0 : V) c \ Metric.closedBall 0 a ⊆ Metric.ball (0 : V) 1 :=
        sdiff_subset.trans (Metric.ball_subset_ball hc1.le)
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hsub) hqtOutside,
        ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff measurableSet_closedBall)]
        with x hx hxC
      apply hx
      exact fun hxφ => hxC.2 (Metric.ball_subset_closedBall (hφa hxφ))
    have hlocal := weak_replacement_energy_le_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak ha hac hc1
      (fun x => T (w x + t • φ x)) hqt hqtK hqtCollar
    let haff := DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hwa hφ hφs t
    have hbaseM : MemLp w 2 (volume.restrict (Metric.ball (0 : V) a)) :=
      MemLp.of_eval_piLp fun i => (hwa i).memLp
    have haffM : MemLp (fun x => w x + t • φ x) 2
        (volume.restrict (Metric.ball (0 : V) a)) :=
      MemLp.of_eval_piLp fun i => (haff i).memLp
    have hAm : Measurable (Ut.piecewise A 0) :=
      (hA.continuousOn.mono hUtU).measurable_piecewise
        continuous_zero.continuousOn hUt.measurableSet
    have hbaseA : AEStronglyMeasurable (fun x => A (w x))
        (volume.restrict (Metric.ball (0 : V) a)) := by
      apply (hAm.comp_aemeasurable hbaseM.aemeasurable).aestronglyMeasurable.congr
      filter_upwards [hwKa] with x hx
      exact Set.piecewise_eq_of_mem Ut A 0 (hKUt hx)
    have haffA : AEStronglyMeasurable (fun x => A (w x + t • φ x))
        (volume.restrict (Metric.ball (0 : V) a)) := by
      apply (hAm.comp_aemeasurable haffM.aemeasurable).aestronglyMeasurable.congr
      filter_upwards [hwKa] with x hx
      exact Set.piecewise_eq_of_mem Ut A 0 (hbound (w x) hx (φ x) (hPφ x) t htδ).1
    have hbaseBound : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) a), ‖A (w x)‖ ≤ C := by
      filter_upwards [hwKa] with x hx
      simpa only [zero_smul, add_zero] using
        (hbound (w x) hx (φ x) (hPφ x) 0 (by simpa using hδ)).2.1
    have haffBound : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) a),
        ‖A (w x + t • φ x)‖ ≤ C :=
      hwKa.mono fun x hx => (hbound (w x) hx (φ x) (hPφ x) t htδ).2.1
    have hiBase (j : Fin 2) := integrable_quadratic_weakGradientColumn hwa
      (fun x => A (w x)) hbaseA hbaseBound j
    have hiAff (j : Fin 2) := integrable_quadratic_weakGradientColumn haff
      (fun x => A (w x + t • φ x)) haffA haffBound j
    have heq (j : Fin 2) : (∫ x in Metric.closedBall (0 : V) a,
        A (T (w x + t • φ x)) (DeGiorgi.weakGradientColumn hqt x j)
          (DeGiorgi.weakGradientColumn hqt x j)) =
        ∫ x in Metric.ball (0 : V) a, A (w x + t • φ x)
          (DeGiorgi.weakGradientColumn haff x j) (DeGiorgi.weakGradientColumn haff x j) := by
      rw [← restrict_ball_eq_restrict_closedBall_plane]
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono_set volume
        (Metric.ball_subset_ball hac.le)) hqtEnergy] with x hx
      change A (T (w x + t • φ x)) (DeGiorgi.weakGradientColumn hqt x j)
          (DeGiorgi.weakGradientColumn hqt x j) =
        A (w x + t • φ x)
          (DeGiorgi.weakGradientColumn
            (DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hwa hφ hφs t) x j)
          (DeGiorgi.weakGradientColumn
            (DeGiorgi.componentAffineVariationWitness Metric.isOpen_ball hwa hφ hφs t) x j)
      rw [DeGiorgi.weakGradientColumn_componentAffineVariationWitness]
      exact hx j
    change (∑ j, ∫ x in Metric.closedBall (0 : V) a,
      A (w x) (DeGiorgi.weakGradientColumn hwa x j) (DeGiorgi.weakGradientColumn hwa x j)) ≤
        ∑ j, ∫ x in Metric.closedBall (0 : V) a,
          A (T (w x + t • φ x)) (DeGiorgi.weakGradientColumn hqt x j)
            (DeGiorgi.weakGradientColumn hqt x j) at hlocal
    simp_rw [heq, ← restrict_ball_eq_restrict_closedBall_plane] at hlocal
    unfold metricDirichletEnergy
    rw [integral_finsetSum _ (fun j _ => hiBase j),
      integral_finsetSum _ (fun j _ => hiAff j)]
    exact hlocal
  have hel := integral_metric_energy_variation_eq_zero_of_eventually_energy_le
    Metric.isOpen_ball hwa hU hA hK hΦU hwKa hsym hφ hφs hmin
  have houtside (x : V) (hx : x ∉ Metric.ball (0 : V) a) :
      (∑ j : Fin 2, ((fderiv ℝ A (w x) (φ x))
          (DeGiorgi.weakGradientColumn hw x j) (DeGiorgi.weakGradientColumn hw x j) +
        2 * A (w x) (DeGiorgi.weakGradientColumn hw x j)
          (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 := by
    have hxφ : x ∉ tsupport φ := fun hx' => hx (hφa hx')
    rw [image_eq_zero_of_notMem_tsupport hxφ, fderiv_of_notMem_tsupport ℝ hxφ]
    simp only [map_zero, zero_apply, mul_zero, add_zero, Finset.sum_const_zero]
  change (∫ x in Metric.ball (0 : V) 1, ∑ j : Fin 2,
    ((fderiv ℝ A (w x) (φ x)) (DeGiorgi.weakGradientColumn hw x j)
      (DeGiorgi.weakGradientColumn hw x j) + 2 * A (w x) (DeGiorgi.weakGradientColumn hw x j)
        (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet
    (Metric.ball_subset_ball ha1.le) (fun x hx => houtside x hx.2)]
  exact hel

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_continuous_weak_euler_lagrange_representative_of_disk_energy_minimizing_sequence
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
    : ∃ (v : V → F) (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1)),
      ContinuousOn v (Metric.ball (0 : V) 1) ∧
      (v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w) ∧
      MapsTo v (Metric.ball (0 : V) 1) (range Φ) ∧
      (∀ i, (hv i).weakGrad = (hw i).weakGrad) ∧
      (∀ φ : V → F, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball (0 : V) 1 →
        (∫ x in Metric.ball (0 : V) 1, ∑ j : Fin 2,
          ((fderiv ℝ (pullbackMetricCoefficients g r) (v x) (φ x))
            (DeGiorgi.weakGradientColumn hv x j) (DeGiorgi.weakGradientColumn hv x j) +
          2 * pullbackMetricCoefficients g r (v x) (DeGiorgi.weakGradientColumn hv x j)
            (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0) ∧
      ∀ x₀ ∈ Metric.ball (0 : V) 1,
        let p := r (v x₀)
        let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
        let z : V → H := χ ∘ v
        ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
          MapsTo (r ∘ v) (Metric.closedBall x₀ ρ) (extChartAt 𝓘(ℝ, E) p).source ∧
          MapsTo z (Metric.closedBall x₀ ρ)
            (DifferentialGeometry.Analysis.Laplacian.MetricExtension.chartTargetEuclid
              (I := 𝓘(ℝ, E)) p) ∧ ContinuousOn z (Metric.closedBall x₀ ρ) ∧
          (∀ x ∈ Metric.closedBall x₀ ρ,
            (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (z x)) = r (v x)) ∧
          ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
            ∀ x ∈ Metric.ball x₀ ρ, ∀ j,
              WithLp.toLp 2 (fun k => (hz k).weakGrad x j) =
                fderiv ℝ χ (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j)) := by
  obtain ⟨v, hv, hvc, hvw, hvK, hgrad, _⟩ :=
    exists_continuous_weak_representative_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  refine ⟨v, hv, hvc, hvw, hvK, hgrad, ?_, ?_⟩
  · intro φ hφ hφB
    have h := integral_pullback_metric_energy_variation_eq_zero_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak hφ hφB
    have heq (x : V) (j : Fin 2) : DeGiorgi.weakGradientColumn hv x j =
        DeGiorgi.weakGradientColumn hw x j := by
      unfold DeGiorgi.weakGradientColumn
      simp_rw [hgrad]
    rw [← h]
    apply integral_congr_ae
    filter_upwards [hvw] with x hx
    simp only [hx, heq]
  · intro x₀ hx₀
    exact exists_weak_chart_coordinates_of_continuousOn Metric.isOpen_ball hvc hv hU hr
      (fun x hx => hΦU (hvK hx)) hx₀

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/FirstVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/WeakHarmonicMap.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_weak_chart_variational_equation_of_disk_energy_minimizing_sequence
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
    (hgrad : ∀ i, (hv i).weakGrad = (hw i).weakGrad)
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1) :
    let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let Ψ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
    let z : V → H := χ ∘ v
    let B := pullbackMetricCoefficients g Ψ
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      MapsTo z (Metric.closedBall x₀ ρ) (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ∧
      ContinuousOn z (Metric.closedBall x₀ ρ) ∧
      (∀ x ∈ Metric.closedBall x₀ ρ, Ψ (z x) = r (v x)) ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          DeGiorgi.weakGradientColumn hz x j =
            fderiv ℝ χ (v x) (DeGiorgi.weakGradientColumn hv x j)) ∧
        ∀ φ : V → H, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x₀ ρ →
          (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
            ((fderiv ℝ B (z x) (φ x)) (DeGiorgi.weakGradientColumn hz x j)
                (DeGiorgi.weakGradientColumn hz x j) +
              2 * B (z x) (DeGiorgi.weakGradientColumn hz x j)
                (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 := by
  classical
  obtain ⟨r₀, hr₀, hball₀, hrmap, hzmap, hzc, hzback, hz₀, hzgrad⟩ :=
    exists_weak_chart_coordinates_of_continuousOn Metric.isOpen_ball hvc hv hU hr
      (fun x hx => hΦU (hvK hx)) hx₀
  let p := r (v x₀)
  let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
  let Ψ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
  let z : V → H := χ ∘ v
  let Uc := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  let β : H → F := Φ ∘ Ψ
  let A := pullbackMetricCoefficients g r
  let B := pullbackMetricCoefficients g Ψ
  have hUc : IsOpen Uc := chartTargetEuclid_isOpen p
  have hΨ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ Ψ Uc := contMDiffOn_chart_symm p
  have hβ : ContDiffOn ℝ ∞ β Uc := (hΦ.comp_contMDiffOn hΨ).contDiffOn
  have hB : ContDiffOn ℝ 1 B Uc :=
    (contDiffOn_pullback_metric_coefficients g hUc hΨ).of_le (by simp)
  have hxnorm : ‖x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx₀
  let R : ℝ := min (r₀ / 2) ((1 - ‖x₀‖) / 2)
  have hR : 0 < R := lt_min (half_pos hr₀) (by linarith)
  have hRr : R < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hRn : ‖x₀‖ + R < 1 := by
    have h := min_le_right (r₀ / 2) ((1 - ‖x₀‖) / 2)
    dsimp only [R]
    linarith
  have hRball : Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 :=
    (Metric.closedBall_subset_closedBall hRr.le).trans hball₀
  have hRrball : Metric.ball x₀ R ⊆ Metric.ball x₀ r₀ := Metric.ball_subset_ball hRr.le
  let hzR (k : Fin (Module.finrank ℝ E)) :=
    DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hRrball (hz₀ k)
  let hvR (i : Fin n) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hRball) (hv i)
  let K : Set H := z '' Metric.closedBall x₀ R
  have hK : IsCompact K := (isCompact_closedBall x₀ R).image_of_continuousOn
    (hzc.mono (Metric.closedBall_subset_closedBall hRr.le))
  have hKUc : K ⊆ Uc := by
    rintro y ⟨x, hx, rfl⟩
    exact hzmap (Metric.closedBall_subset_closedBall hRr.le hx)
  have hzK : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), z x ∈ K := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact mem_image_of_mem z (Metric.ball_subset_closedBall hx)
  let ρ := R / 4
  let c := R / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρc : ρ < c := by dsimp only [ρ, c]; linarith
  have hcR : c < R := half_lt_self hR
  have hρR : ρ < R := hρc.trans hcR
  have hsource : Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 :=
    (Metric.closedBall_subset_closedBall hρR.le).trans hRball
  let hzρ (k : Fin (Module.finrank ℝ E)) := DeGiorgi.MemW1pWitness.restrict
    Metric.isOpen_ball (Metric.ball_subset_ball hρR.le) (hzR k)
  refine ⟨ρ, hρ, hsource, ?_, ?_, ?_, hzρ, ?_, ?_⟩
  · exact hzmap.mono_left (Metric.closedBall_subset_closedBall (hρR.le.trans hRr.le))
  · exact hzc.mono (Metric.closedBall_subset_closedBall (hρR.le.trans hRr.le))
  · intro x hx
    exact hzback x (Metric.closedBall_subset_closedBall (hρR.le.trans hRr.le) hx)
  · intro x hx j
    exact hzgrad x (Metric.ball_subset_ball (hρR.le.trans hRr.le) hx) j
  · intro φ hφ hφρ
    have hβz : (fun x => β (z x)) =ᵐ[volume.restrict (Metric.ball x₀ R)] v := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      change Φ (Ψ (z x)) = v x
      have hzx : Ψ (z x) = r (v x) :=
        hzback x (Metric.closedBall_subset_closedBall hRr.le (Metric.ball_subset_closedBall hx))
      rw [hzx]
      obtain ⟨m, hm⟩ := hvK (hRball (Metric.ball_subset_closedBall hx))
      rw [← hm, hleft]
    have hmetric (y : H) (hy : y ∈ Uc) (u₁ u₂ : H) :
        A (β y) (fderiv ℝ β y u₁) (fderiv ℝ β y u₂) = B y u₁ u₂ :=
      pullbackMetricCoefficients_inverse_chart_of_leftInverse g p hΦ hU hr hΦU hleft
        (toEuclidean_symm_mem_target hy) u₁ u₂
    have hbase : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), ∀ j : Fin 2,
        A (v x) (DeGiorgi.weakGradientColumn hvR x j) (DeGiorgi.weakGradientColumn hvR x j) =
          B (z x) (DeGiorgi.weakGradientColumn hzR x j) (DeGiorgi.weakGradientColumn hzR x j) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      intro j
      have hx₀ := hRball (Metric.ball_subset_closedBall hx)
      change A (v x) (DeGiorgi.weakGradientColumn hv x j) (DeGiorgi.weakGradientColumn hv x j) =
        B (z x) (WithLp.toLp 2 (fun k => (hz₀ k).weakGrad x j))
          (WithLp.toLp 2 (fun k => (hz₀ k).weakGrad x j))
      rw [hzgrad x (hRrball hx) j]
      exact (pullbackMetricCoefficients_chart_fderiv g p hU hr
        ⟨hΦU (hvK hx₀), hrmap (Metric.closedBall_subset_closedBall hRr.le
          (Metric.ball_subset_closedBall hx))⟩ _ _).symm
    apply integral_metric_energy_variation_eq_zero_of_coordinate_replacement
      Metric.isOpen_ball hρc (Metric.closedBall_subset_ball hcR) hzR hK hUc hKUc hzK β hβ hvR
      hβz A B hB (fun y _ u₁ u₂ => g.symm (Ψ y) _ _)
      (fun y _ => mem_range_self (Ψ y)) hmetric hbase
      (φ := φ) (hφ := hφ) (hφa := hφρ)
    intro qt hqt hqtK hqv
    have hcb : ‖x₀‖ + c < 1 := by dsimp only [c]; linarith
    have hsub : Metric.ball x₀ c \ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 :=
      sdiff_subset.trans ((Metric.ball_subset_ball hcR.le).trans
        (Metric.ball_subset_closedBall.trans hRball))
    have hqw := hqv.trans (ae_mono (Measure.restrict_mono_set volume hsub) hvw)
    have hm := weak_replacement_energy_le_on_interior_ball_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak hρ hρc hcb qt hqt hqtK hqw
    have heq (j : Fin 2) : (∫ x in Metric.closedBall x₀ ρ,
        A (v x) (DeGiorgi.weakGradientColumn hvR x j) (DeGiorgi.weakGradientColumn hvR x j)) =
        ∫ x in Metric.closedBall x₀ ρ,
          A (w x) (DeGiorgi.weakGradientColumn hw x j) (DeGiorgi.weakGradientColumn hw x j) := by
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hsource) hvw] with x hx
      change A (v x) (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j)) = _
      simp only [hx, hgrad, DeGiorgi.weakGradientColumn]
    simp_rw [heq]
    exact hm

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_weak_chart_harmonic_map_equation_of_disk_energy_minimizing_sequence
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
    (hgrad : ∀ i, (hv i).weakGrad = (hw i).weakGrad)
    {x₀ : V} (hx₀ : x₀ ∈ Metric.ball (0 : V) 1) :
    let p := r (v x₀)
    let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
    let Ψ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
    let z : V → H := χ ∘ v
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
      MapsTo z (Metric.closedBall x₀ ρ) (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ∧
      ContinuousOn z (Metric.closedBall x₀ ρ) ∧
      (∀ x ∈ Metric.closedBall x₀ ρ, Ψ (z x) = r (v x)) ∧
      ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
        (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
          DeGiorgi.weakGradientColumn hz x j =
            fderiv ℝ χ (v x) (DeGiorgi.weakGradientColumn hv x j)) ∧
        (∀ k, IntegrableOn (fun x => ∑ j : Fin 2, ∑ a, ∑ b,
          chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
            (DeGiorgi.weakGradientColumn hz x j) a *
            (DeGiorgi.weakGradientColumn hz x j) b) (Metric.ball x₀ ρ)) ∧
        ∀ k (ζ : V → ℝ), ContDiff ℝ ∞ ζ → tsupport ζ ⊆ Metric.ball x₀ ρ →
          (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
            (DeGiorgi.weakGradientColumn hz x j) k *
              fderiv ℝ ζ x (EuclideanSpace.single j 1)) =
            ∫ x in Metric.ball x₀ ρ, ζ x * (∑ j : Fin 2, ∑ a, ∑ b,
              chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
                (DeGiorgi.weakGradientColumn hz x j) a *
                (DeGiorgi.weakGradientColumn hz x j) b) := by
  obtain ⟨ρ, hρ, hball, hzmap, hzc, hback, hz, hgradz, hEL⟩ :=
    exists_weak_chart_variational_equation_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hgrad hx₀
  refine ⟨ρ, hρ, hball, hzmap, hzc, hback, hz, hgradz, ?_, ?_⟩
  · exact fun k => integrable_christoffel_weakGradientColumn_sum g (r (v x₀)) hzc hzmap hz k
  · intro k ζ hζ hζsupp
    exact integral_weak_chart_gradient_test_eq_integral_christoffel
      g (r (v x₀)) hzc hzmap hz hEL k hζ hζsupp

theorem exists_continuous_weak_chart_harmonic_map_of_disk_energy_minimizing_sequence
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
    : ∃ (v : V → F)
      (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 1)),
      ContinuousOn v (Metric.ball (0 : V) 1) ∧
      (v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w) ∧
      MapsTo v (Metric.ball (0 : V) 1) (range Φ) ∧
      (∀ i, (hv i).weakGrad = (hw i).weakGrad) ∧
      ∀ x₀ ∈ Metric.ball (0 : V) 1,
        let p := r (v x₀)
        let χ : F → H := fun y => toEuclidean (extChartAt 𝓘(ℝ, E) p (r y))
        let Ψ : H → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
        let z : V → H := χ ∘ v
        ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ Metric.ball (0 : V) 1 ∧
          MapsTo z (Metric.closedBall x₀ ρ) (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ∧
          ContinuousOn z (Metric.closedBall x₀ ρ) ∧
          (∀ x ∈ Metric.closedBall x₀ ρ, Ψ (z x) = r (v x)) ∧
          ∃ hz : ∀ k, DeGiorgi.MemW1pWitness 2 (fun x => z x k) (Metric.ball x₀ ρ),
            (∀ x ∈ Metric.ball x₀ ρ, ∀ j,
              DeGiorgi.weakGradientColumn hz x j =
                fderiv ℝ χ (v x) (DeGiorgi.weakGradientColumn hv x j)) ∧
            (∀ k, IntegrableOn (fun x => ∑ j : Fin 2, ∑ a, ∑ b,
              chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
                (DeGiorgi.weakGradientColumn hz x j) a *
                (DeGiorgi.weakGradientColumn hz x j) b) (Metric.ball x₀ ρ)) ∧
            ∀ k (ζ : V → ℝ), ContDiff ℝ ∞ ζ → tsupport ζ ⊆ Metric.ball x₀ ρ →
              (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
                (DeGiorgi.weakGradientColumn hz x j) k *
                  fderiv ℝ ζ x (EuclideanSpace.single j 1)) =
                ∫ x in Metric.ball x₀ ρ, ζ x * (∑ j : Fin 2, ∑ a, ∑ b,
                  chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
                    (DeGiorgi.weakGradientColumn hz x j) a *
                    (DeGiorgi.weakGradientColumn hz x j) b) := by
  obtain ⟨v, hv, hvc, hvw, hvK, hgrad, _⟩ :=
    exists_continuous_weak_representative_of_disk_energy_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  refine ⟨v, hv, hvc, hvw, hvK, hgrad, ?_⟩
  intro x₀ hx₀
  exact exists_weak_chart_harmonic_map_equation_of_disk_energy_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK hgrad hx₀

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/WeakHarmonicMap.lean ======
