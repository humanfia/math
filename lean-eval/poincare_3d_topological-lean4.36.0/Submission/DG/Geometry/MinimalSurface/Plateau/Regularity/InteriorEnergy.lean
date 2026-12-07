-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/SmallBalls.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/InteriorEnergy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Scaling
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.WeakReplacement
import Submission.DG.Geometry.HarmonicMap.HoleFilling
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Integrability
import Submission.DG.Analysis.Asymptotics.GeometricDecay
import Submission.DG.Geometry.HarmonicMap.WeakGradientBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/SmallBalls.lean ======
section


section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis

theorem exists_pos_abs_integral_ball_lt
    {e : EuclideanSpace ℝ (Fin 2) → ℝ}
    (he : IntegrableOn e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ R ∈ Ioc (0 : ℝ) δ,
      |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, e x| < ε := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1)
  have hvolume : Tendsto
      (fun R : ℝ => volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hpow := ENNReal.Tendsto.pow (n := 2) (ENNReal.continuous_ofReal.tendsto (0 : ℝ))
    have hmul := ENNReal.Tendsto.mul_const
      (b := ENNReal.ofReal Real.pi) hpow (Or.inr ENNReal.ofReal_ne_top)
    simpa only [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_zero,
      zero_pow (by decide : 2 ≠ 0), zero_mul] using hmul
  have hmeasure : Tendsto
      (fun R : ℝ => μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
      (𝓝 (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvolume
      (fun _ => bot_le) (fun R => Measure.restrict_apply_le _ _)
  have hint : Integrable e μ := he
  have hlimit := hint.tendsto_setIntegral_nhds_zero hmeasure
  obtain ⟨a, ha, hsmall⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hlimit ε hε)
  let δ := min (a / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos ha) (by norm_num)
  have hδone : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ, hδone, ?_⟩
  intro R hR
  have hRa : R < a :=
    (hR.2.trans (min_le_left _ _)).trans_lt (half_lt_self ha)
  have hRball : R ∈ Metric.ball (0 : ℝ) a := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR.1] using hRa
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (hR.2.trans hδone.le)
  have hrestrict :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, e x ∂μ) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, e x := by
    change (∫ x, e x ∂(((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (Metric.ball 0 1)).restrict (Metric.ball 0 R))) = _
    rw [Measure.restrict_restrict_of_subset hsub]
  have ht : |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, e x ∂μ| < ε := by
    simpa only [mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs] using hsmall hRball
  rwa [hrestrict] at ht


end DifferentialGeometry.Analysis

end

section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis

theorem exists_pos_uniform_abs_integral_ball_lt
    {e : EuclideanSpace ℝ (Fin 2) → ℝ}
    (he : IntegrableOn e (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R → R ≤ δ →
        Metric.ball b R ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        |∫ x in Metric.ball b R, e x| < ε := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.ball 0 1)
  have hint : Integrable e μ := he
  have hfinite : (∫⁻ x, ENNReal.ofReal ‖e x‖ ∂μ) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_norm e).mp hint.hasFiniteIntegral).ne
  obtain ⟨η, hη, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfinite
    (ENNReal.ofReal_pos.mpr hε).ne'
  have hvolume : Tendsto
      (fun R : ℝ => volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hpow := ENNReal.Tendsto.pow (n := 2) (ENNReal.continuous_ofReal.tendsto (0 : ℝ))
    have hmul := ENNReal.Tendsto.mul_const
      (b := ENNReal.ofReal Real.pi) hpow (Or.inr ENNReal.ofReal_ne_top)
    simpa only [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_zero,
      zero_pow (by decide : 2 ≠ 0), zero_mul] using hmul
  obtain ⟨a, ha, havolume⟩ := Metric.mem_nhds_iff.mp
    (hvolume.eventually (Iio_mem_nhds hη))
  let δ := min (a / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos ha) (by norm_num)
  have hδone : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ, hδone, ?_⟩
  intro b R hR hRδ hsub
  have hRa : R < a :=
    (hRδ.trans (min_le_left _ _)).trans_lt (half_lt_self ha)
  have hRball : R ∈ Metric.ball (0 : ℝ) a := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR] using hRa
  have hvol : volume (Metric.ball b R) < η := by
    have h := havolume hRball
    change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) < η at h
    simpa only [EuclideanSpace.volume_ball_fin_two] using h
  have hμball : μ (Metric.ball b R) < η :=
    (Measure.restrict_apply_le _ _).trans_lt hvol
  have hlin := hsmall (Metric.ball b R) hμball
  have hlinfinite : (∫⁻ x in Metric.ball b R, ENNReal.ofReal ‖e x‖ ∂μ) ≠ ⊤ :=
    (hlin.trans_le le_top).ne
  have hreal : (∫⁻ x in Metric.ball b R, ENNReal.ofReal ‖e x‖ ∂μ).toReal < ε := by
    have h := (ENNReal.toReal_lt_toReal hlinfinite ENNReal.ofReal_ne_top).mpr hlin
    simpa only [ENNReal.toReal_ofReal hε.le] using h
  have hnorm : ‖∫ x in Metric.ball b R, e x ∂μ‖ < ε :=
    (norm_integral_le_lintegral_norm e).trans_lt hreal
  have hrestrict : (∫ x in Metric.ball b R, e x ∂μ) =
      ∫ x in Metric.ball b R, e x := by
    change (∫ x, e x ∂(((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (Metric.ball 0 1)).restrict (Metric.ball b R))) = _
    rw [Measure.restrict_restrict_of_subset hsub]
  simpa only [hrestrict, Real.norm_eq_abs] using hnorm

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/SmallBalls.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/InteriorEnergy.lean ======
section


noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weak_energy_hole_filling_factor_on_interior_balls_of_minimizing_sequence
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
    : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ 0 ≤ C / (1 + C) ∧ C / (1 + C) < 1 ∧
      ∀ (b : V) (R : ℝ), 0 < R → ‖b‖ + R < 1 →
      (∫ x in Metric.ball b R,
        ∑ j : Fin 2, pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) < ε →
      (∫ x in Metric.ball b (R / 2),
        ∑ j : Fin 2, pullbackMetricCoefficients g r (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
        C / (1 + C) * ∫ x in Metric.ball b R,
          ∑ j : Fin 2, pullbackMetricCoefficients g r (w x)
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
  obtain ⟨ε, C, hε, hC, hC0, hC1, hdecay⟩ :=
    exists_weak_energy_hole_filling_factor g hΦ hU hr hΦU hleft
  refine ⟨ε, C, hε, hC, hC0, hC1, ?_⟩
  intro b R hR hRb hsmall
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ range Φ :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  let c := (1 - ‖b‖ + R) / 2
  have hRc : R < c := by dsimp only [c]; linarith
  have hbc : ‖b‖ + c < 1 := by dsimp only [c]; linarith
  have hc : 0 < c := hR.trans hRc
  have hcne : c ≠ 0 := hc.ne'
  let S : V → V := fun x => b + c • x
  let Ω := S ⁻¹' Metric.ball (0 : V) 1
  let w' : V → F := fun x => w (S x)
  let hw' (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => w' x i) Ω :=
    (hw i).compAddSmul b hcne
  have hS : Continuous S := (continuous_const (y := b)).add (continuous_id.const_smul c)
  have hΩ : IsOpen Ω := Metric.isOpen_ball.preimage hS
  have hball : Metric.closedBall (0 : V) 1 ⊆ Ω := by
    intro x hx
    change b + c • x ∈ Metric.ball (0 : V) 1
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hn : ‖c • x‖ ≤ c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_of_le_one_right hc.le hx'
    exact (norm_add_le b (c • x)).trans_lt (by linarith)
  have hw'K : ∀ᵐ x ∂volume.restrict Ω, w' x ∈ range Φ :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (quasiMeasurePreserving_add_smul_restrict volume b hcne _) hwK
  let A := pullbackMetricCoefficients g r
  have henergy (t : ℝ) :
      (∫ x in Metric.ball (0 : V) (t / c), ∑ j : Fin 2, A (w' x)
        (WithLp.toLp 2 (fun i => (hw' i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw' i).weakGrad x j))) =
      ∫ x in Metric.ball b t, ∑ j : Fin 2, A (w x)
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
    have hh := integral_sum_weak_metric_compAddSmul hw A b hcne (Metric.ball b t)
    have hpre : (fun x : V => b + c • x) ⁻¹' Metric.ball b t =
        Metric.ball (0 : V) (t / c) := by
      simpa only [smul_zero, add_zero] using preimage_add_smul_ball_plane b 0 hc t
    rw [hpre] at hh
    exact hh
  have hRscaled : 0 < R / c := div_pos hR hc
  have hRscaled1 : R / c < 1 := (div_lt_one hc).mpr hRc
  have hsmall' : (∫ x in Metric.ball (0 : V) (R / c), ∑ j : Fin 2, A (w' x)
      (WithLp.toLp 2 (fun i => (hw' i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hw' i).weakGrad x j))) < ε := by
    rw [henergy]
    exact hsmall
  have hmin' := weak_replacement_minimality_comp_add_smul_center hw A b hc
    (fun q hq hqK hqw =>
      weak_replacement_energy_le_on_interior_ball_of_disk_energy_minimizing_sequence
        g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak hR hRc hbc q hq hqK hqw)
  have hfinal := hdecay Ω hΩ w' hw' hw'K hball (R / c) hRscaled hRscaled1 hsmall' hmin'
  have hhalf : R / c / 2 = (R / 2) / c := by ring
  rw [hhalf, henergy, henergy] at hfinal
  exact hfinal

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_dyadic_weak_energy_decay_on_interior_balls_of_minimizing_sequence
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
    : ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ θ ∧ θ < 1 ∧
      (∀ (b : V) (R : ℝ), 0 < R → R ≤ δ → ‖b‖ + R < 1 →
        (∫ x in Metric.ball b (R / 2),
          ∑ j : Fin 2, pullbackMetricCoefficients g r (w x)
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
          θ * ∫ x in Metric.ball b R,
            ∑ j : Fin 2, pullbackMetricCoefficients g r (w x)
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ∧
      ∀ b : V, ‖b‖ + δ < 1 → ∀ k : ℕ,
        (∫ x in Metric.ball b (δ / 2 ^ k),
          ∑ j : Fin 2, pullbackMetricCoefficients g r (w x)
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
          θ ^ k * ∫ x in Metric.ball b δ,
            ∑ j : Fin 2, pullbackMetricCoefficients g r (w x)
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
  obtain ⟨ε, C, hε, _, hθ0, hθ1, hdecay⟩ :=
    exists_weak_energy_hole_filling_factor_on_interior_balls_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  let A := pullbackMetricCoefficients g r
  let e := fun x => ∑ j : Fin 2, A (w x)
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ range Φ :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hA : ContinuousOn A (range Φ) :=
    (contDiffOn_pullback_metric_coefficients g hU hr).continuousOn.mono hΦU
  have hei : IntegrableOn e (Metric.ball (0 : V) 1) :=
    integrable_sum_quadratic_weakGrad hw hK A hA hwK
  obtain ⟨δ, hδ, hδ1, hδsmall⟩ := exists_pos_uniform_abs_integral_ball_lt hei hε
  have hstep (b : V) (R : ℝ) (hR : 0 < R) (hRδ : R ≤ δ) (hbR : ‖b‖ + R < 1) :
      (∫ x in Metric.ball b (R / 2), e x) ≤
        C / (1 + C) * ∫ x in Metric.ball b R, e x := by
    have hball : Metric.ball b R ⊆ Metric.ball (0 : V) 1 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have hx' : ‖x - b‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
      have hn : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - b) b
      linarith
    exact hdecay b R hR hbR
      ((le_abs_self _).trans_lt (hδsmall b R hR hRδ hball))
  refine ⟨δ, C / (1 + C), hδ, hδ1, hθ0, hθ1, hstep, ?_⟩
  intro b hb
  exact le_pow_mul_of_half_le (E := fun R => ∫ x in Metric.ball b R, e x)
    hδ hθ0 (fun R hR => hstep b R hR.1 hR.2 (by linarith [hR.2]))

end DifferentialGeometry.Geometry

end

noncomputable section
open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weak_gradient_power_bound_on_interior_balls_of_minimizing_sequence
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
    : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < 1 →
      ∃ δ K : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ K ∧
        ∀ b : V, ‖b‖ ≤ t → ∀ R : ℝ, 0 < R → R ≤ δ → ∀ i : ι,
          (∫ x in Metric.ball b R, ‖(hw i).weakGrad x‖ ^ 2) ≤ K * R ^ (2 * α) := by
  obtain ⟨δ₀, θ, hδ₀, hδ₀1, hθ, hθ1, hstep, _⟩ :=
    exists_dyadic_weak_energy_decay_on_interior_balls_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak
  obtain ⟨α, hα, hα1, hpower⟩ := exists_power_bound_of_half_contraction hθ hθ1
  obtain ⟨C, _, hcoercive⟩ :=
    exists_weak_gradient_norm_sq_le_pullback_metric_on_ball g hΦ hU hr hΦU hleft
  let A := pullbackMetricCoefficients g r
  let e := fun x => ∑ j : Fin 2, A (w x)
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), w x ∈ range Φ :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hA : ContinuousOn A (range Φ) :=
    (contDiffOn_pullback_metric_coefficients g hU hr).continuousOn.mono hΦU
  have hei : IntegrableOn e (Metric.ball (0 : V) 1) :=
    integrable_sum_quadratic_weakGrad hw hK A hA hwK
  have hepos (x : V) : 0 ≤ e x := Finset.sum_nonneg fun j _ =>
    metric_inner_self_nonneg g (r (w x)) _
  let M := ∫ x in Metric.ball (0 : V) 1, e x
  have hM : 0 ≤ M := integral_nonneg hepos
  refine ⟨α, hα, hα1, ?_⟩
  intro t ht ht1
  let δ := min δ₀ ((1 - t) / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hδ₀1
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have htδ : t + δ < 1 := by
    have hm := min_le_right δ₀ ((1 - t) / 2)
    dsimp only [δ]
    linarith
  let B := (2 : ℝ) ^ (2 * α) * M / δ ^ (2 * α)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨δ, (C : ℝ) ^ 2 * B, hδ, hδ1, mul_nonneg (sq_nonneg _) hB, ?_⟩
  intro b hb R hR hRδ i
  have hball (s : ℝ) (hs : s ≤ δ) : Metric.closedBall b s ⊆ Metric.ball (0 : V) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x - b‖ ≤ s := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - b) b
    linarith
  let E := fun s => ∫ x in Metric.ball b s, e x
  have hmono : MonotoneOn E (Ioc (0 : ℝ) δ) := by
    intro s hs t ht hst
    exact setIntegral_mono_set
      (hei.mono_set (Metric.ball_subset_closedBall.trans (hball t ht.2)))
      (Eventually.of_forall hepos) (Eventually.of_forall (Metric.ball_subset_ball hst))
  have hEM : E δ ≤ M := setIntegral_mono_set hei (Eventually.of_forall hepos)
    (Eventually.of_forall (Metric.ball_subset_closedBall.trans (hball δ le_rfl)))
  have hrec (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) δ) : E (s / 2) ≤ θ * E s :=
    hstep b s hs.1 (hs.2.trans hδδ₀) (by linarith [hs.2])
  have hEp : E R ≤ B * R ^ (2 * α) := hpower E δ M hδ hM hEM hmono hrec R ⟨hR, hRδ⟩
  have hcoer : ∀ᵐ x ∂volume.restrict (Metric.ball b R),
      ‖(hw i).weakGrad x‖ ^ 2 ≤ (C : ℝ) ^ 2 * e x := by
    have hall := ae_all_iff.mpr (fun j : Fin 2 =>
      hcoercive 2 (Metric.ball (0 : V) 1) Metric.isOpen_ball w hw hwK b R (hball R hRδ) j)
    filter_upwards [hall] with x hx
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ j : Fin 2, ‖(hw i).weakGrad x j‖ ^ 2) ≤
      (C : ℝ) ^ 2 * ∑ j : Fin 2, A (w x)
        (WithLp.toLp 2 (fun k => (hw k).weakGrad x j))
        (WithLp.toLp 2 (fun k => (hw k).weakGrad x j))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hcol : ‖(hw i).weakGrad x j‖ ≤
        ‖(WithLp.toLp 2 (fun k => (hw k).weakGrad x j) : F)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (fun k => (hw k).weakGrad x j) : F) i
    exact (pow_le_pow_left₀ (norm_nonneg _) hcol 2).trans (hx j)
  have hGi : IntegrableOn (fun x => ‖(hw i).weakGrad x‖ ^ 2) (Metric.ball b R) :=
    (show IntegrableOn (fun x => ‖(hw i).weakGrad x‖ ^ 2) (Metric.ball (0 : V) 1) volume from
      (hw i).weakGrad_memLp.norm.integrable_sq).mono_set
      (Metric.ball_subset_closedBall.trans (hball R hRδ))
  have hcompare : (∫ x in Metric.ball b R, ‖(hw i).weakGrad x‖ ^ 2) ≤ (C : ℝ) ^ 2 * E R := by
    rw [← integral_const_mul]
    exact integral_mono_ae hGi
      ((hei.mono_set (Metric.ball_subset_closedBall.trans (hball R hRδ))).const_mul _) hcoer
  have hfin := hcompare.trans (mul_le_mul_of_nonneg_left hEp (sq_nonneg (C : ℝ)))
  simpa only [mul_assoc] using hfin

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/InteriorEnergy.lean ======
