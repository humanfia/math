-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/FatouMass.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/GalerkinLadder.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/HigherOrder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.FatouIdentification
import Submission.DG.Analysis.Spectral.Intrinsic.GalerkinCompactness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/FatouMass.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral
  (eigenIdxFinset fatou_sq_mass galerkinEnergy tendsto_eigenIdxFinset_atTop)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem weightedEnergyLimit_bound
    (g₀ : SmoothRiemannianMetric I M) {T σ τ Φ : ℝ}
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hconv : ∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2),
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
          (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t)))
    (hστ : σ ≤ τ)
    (hΦ : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) τ t ≤ Φ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤ Φ := by
  classical
  intro t ht
  have hdom : ∀ i : TensorEigenIdx (I := I) (M := M) g₀ 0 2,
      tensorSobolevWeight (I := I) (M := M) i σ ≤
        tensorSobolevWeight (I := I) (M := M) i τ := fun i =>
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_lambda (I := I) (M := M) i)
      hστ
  have hpartial : ∀ N : ℕ,
      ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i σ *
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2 ≤ Φ := by
    intro N
    refine le_trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _))) ?_
    exact hΦ N t ht
  exact fatou_sq_mass (eigenIdxFinset (I := I) (M := M) g₀)
    (tendsto_eigenIdxFinset_atTop (I := I) (M := M) g₀)
    (fun i => tensorSobolevWeight (I := I) (M := M) i σ)
    (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    (fun N i => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i)
    (fun i => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
      (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t)
    (fun i => hconv i t ht) Φ hpartial

theorem exists_weighted_energy_bound_up_to_three_of_adapted_solution
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∀ σ : ℝ, σ ≤ 3 → ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤
          Cσ := by
  classical
  obtain ⟨fseq, hconv, Φ, hΦ⟩ :=
    exists_fatou_galerkin_approximation_energy_three_bound (I := I) (M := M) g₀ hT hT1 fLo hlo
  intro σ hσ
  refine ⟨Φ, fun t ht => ?_⟩
  have hdom : ∀ i : TensorEigenIdx (I := I) (M := M) g₀ 0 2,
      tensorSobolevWeight (I := I) (M := M) i σ ≤
        tensorSobolevWeight (I := I) (M := M) i 3 := fun i =>
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_lambda (I := I) (M := M) i)
      hσ
  have hpartial : ∀ N : ℕ,
      ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i σ *
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2 ≤ Φ := by
    intro N
    refine le_trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _))) ?_
    exact hΦ N t ht
  exact fatou_sq_mass (eigenIdxFinset (I := I) (M := M) g₀)
    (tendsto_eigenIdxFinset_atTop (I := I) (M := M) g₀)
    (fun i => tensorSobolevWeight (I := I) (M := M) i σ)
    (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    (fun N i => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i)
    (fun i => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
      (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t)
    (fun i => hconv i t ht) Φ hpartial

theorem exists_weighted_energy_bound_up_to_three (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsLowRegularitySolution (I := I) (M := M) g₀ hT fLo) :
    ∃ Ctop B1 ρ P Ctop₂ Kr2 Kr1 Cδ : ℝ,
      0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Cδ ∧
      ∀ {ε : ℝ}, 0 < ε →
        Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∀ σ : ℝ, σ ≤ 3 → ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
              (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
                (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
            ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
                (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
                  (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤
              Cσ := by
  classical
  obtain ⟨Ctop, B1, ρ, P, fseq, hconv, Ctop₂, Kr2, Kr1, Cδ, h2, hr2, hr1, hcδ,
    hgate⟩ := exists_fatou_galerkin_approximation_energy_three_bound_from_dimension (I := I) (M := M) hDim g₀ hT hT1 fLo hlo
  refine ⟨Ctop, B1, ρ, P, Ctop₂, Kr2, Kr1, Cδ, h2, hr2, hr1, hcδ, ?_⟩
  intro ε hε habs σ hσ
  obtain ⟨Φ, hΦ⟩ := hgate hε habs
  refine ⟨Φ, fun t ht => ?_⟩
  have hdom : ∀ i : TensorEigenIdx (I := I) (M := M) g₀ 0 2,
      tensorSobolevWeight (I := I) (M := M) i σ ≤
        tensorSobolevWeight (I := I) (M := M) i 3 := fun i =>
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_lambda (I := I) (M := M) i)
      hσ
  have hpartial : ∀ N : ℕ,
      ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i σ *
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2 ≤ Φ := by
    intro N
    refine le_trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _))) ?_
    exact hΦ N t ht
  exact fatou_sq_mass (eigenIdxFinset (I := I) (M := M) g₀)
    (tendsto_eigenIdxFinset_atTop (I := I) (M := M) g₀)
    (fun i => tensorSobolevWeight (I := I) (M := M) i σ)
    (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    (fun N i => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i)
    (fun i => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
      (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t)
    (fun i => hconv i t ht) Φ hpartial

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/FatouMass.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/GalerkinLadder.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
  (eigenIdxFinset fatou_sq_mass galerkinEnergy tendsto_eigenIdxFinset_atTop)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def HasGalerkinApproximationEnergyFiveBound (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap T : ℝ} {hT : 0 < T} {hT1 : T ≤ 1}
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hsol : IsLowRegularitySolutionAt (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T) : Prop :=
  (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
        (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
    (∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn
        (fun t => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i)
        (Set.Icc (0 : ℝ) T)) ∧
    (∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      HasDerivWithinAt
        (fun s => galerkinSolutionMode (I := I) (M := M) g₀ fseq N s i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) *
            galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i +
          galerkinTameForce (I := I) (M := M) g₀ 1
            (lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos).le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
              hsol.outer_pos hsol.realize_pos hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i)
        (Set.Ici t) t) ∧
    (∀ N i, galerkinSolutionMode (I := I) (M := M) g₀ fseq N 0 i = 0) ∧
    ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 5 t ≤ Φ

theorem exists_galerkin_approximation_energy_five_bound
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      HasGalerkinApproximationEnergyFiveBound (I := I) (M := M) g₀ fLo hlo.toIsLowRegularitySolutionAt fseq := by
  classical
  have hsol := hlo.toIsLowRegularitySolutionAt
  obtain ⟨fseq, _hconv, hmode, hpack⟩ :=
    exists_galerkin_projected_forcing_sequence_with_mode_convergence (I := I) (M := M) g₀ hT hT1 fLo hsol
  obtain ⟨A, B, hgate, hA3, hB3, ε, hε, hbudget⟩ := hlo.exists_absorption_constants_and_margin
  have hstate : 0 ≤ lowRegularityStateRadius Ctop B1 ρ P :=
    (lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos).le
  have hdom3 := energyLadder_absorption_coefficient_le hA3 hB3 hsol.threshold_nonneg hstate
  have habs3 :
      Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
          Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
          Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 := by
    linarith only [hdom3, hbudget]
  have hL2H3 (N : ℕ) := galerkin_energy_three_integral_bound (I := I) (M := M) g₀ hT N fseq _
    ((hpack N).2.2.1) ((hpack N).2.2.2.2.2)
  obtain ⟨Φ3, hE3⟩ := exists_uniform_galerkin_energy_three_bound_of_integral_bound (I := I) (M := M) g₀ hT
    hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third hsol.top_nonneg hsol.base_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos
    hsol.metric_realization hsol.smoothCore_continuous hsol.remainder_lipschitz fseq (fun N => (hpack N).2.1)
    (fun N => (hpack N).2.2.1) (Bd := ((1 + T) *
      (lowRegularityStateRadius Ctop B1 ρ P / 4)) ^ 2) hL2H3
    hlo.toHasGalerkinEnergyThreeBound hε habs3
  let R3 : ℝ := Real.sqrt (max Φ3 0)
  have hR3 : 0 ≤ R3 := by dsimp only [R3]; positivity
  have hE3cap : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t) ≤ R3 := by
    intro N t ht
    dsimp only [R3]
    exact Real.sqrt_le_sqrt ((hE3 N t ht).trans (le_max_left _ _))
  let U : ℕ → ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ :=
    galerkinSolutionMode (I := I) (M := M) g₀ fseq
  have hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T) :=
    fun N i _ => galerkinSolutionMode_continuous (I := I) (M := M) g₀ hT.le fseq N i
  have hUinit : ∀ N i, U N 0 i = 0 :=
    fun N i => lowRegularityProjMode_zero (I := I) (M := M) g₀ fseq N i
  have hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      HasDerivWithinAt (fun s => U N s i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
          galerkinTameForce (I := I) (M := M) g₀ 1 hstate
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
              hsol.outer_pos hsol.realize_pos hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
        (Set.Ici t) t := by
    intro N t ht i _
    refine galerkinSolutionMode_hasDerivWithinAt (I := I) (M := M) g₀ hT hstate N fseq i ?_ ?_ ht
    · exact galerkinProjectedForce_mode_continuous (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.base_nonneg
        hsol.slope_nonneg hsol.outer_pos hsol.realize_pos hsol.metric_realization hsol.remainder_lipschitz N (U N)
        (fun j _ => hUcont N j (by assumption)) i
    · exact galerkinProjectedForce_mode_eq (I := I) (M := M) g₀ hstate hT N fseq
        ((hpack N).2.1) ((hpack N).2.2.1) i
  obtain ⟨C3, Kr24, Kr14, K3, hord4, hA4, hB4⟩ := hgate.2.2.2.1
  have hdom4 := energyLadder_absorption_coefficient_le hA4 hB4 hsol.threshold_nonneg hstate
  have habs4 :
      C3 * (K3 * (δ / (1 - δ) ^ 2)) +
          Kr24 * lowRegularityStateRadius Ctop B1 ρ P +
          Kr14 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 := by
    linarith only [hdom4, hbudget]
  obtain ⟨Φ4, hE4⟩ := hord4.2.2.2.2
    (δ := δ) (Ctop := Ctop) (B1 := B1) (ρ := ρ) (P := P) (T := T) (R3 := R3)
    hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos
    hsol.metric_realization hsol.smoothCore_continuous hUcont hUderiv hUinit hR3 hE3cap hε habs4
  let R4 : ℝ := Real.sqrt (max Φ4 0)
  have hR4 : 0 ≤ R4 := by dsimp only [R4]; positivity
  have hE4cap : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 4 t) ≤ R4 := by
    intro N t ht
    dsimp only [R4]
    exact Real.sqrt_le_sqrt ((hE4 N t ht).trans (le_max_left _ _))
  obtain ⟨C4, Kr25, Kr15, K4, hord5, hA5, hB5⟩ := hgate.2.2.2.2.1
  have hdom5 := energyLadder_absorption_coefficient_le hA5 hB5 hsol.threshold_nonneg hstate
  have habs5 :
      C4 * (K4 * (δ / (1 - δ) ^ 2)) +
          Kr25 * lowRegularityStateRadius Ctop B1 ρ P +
          Kr15 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 := by
    linarith only [hdom5, hbudget]
  obtain ⟨Φ5, hE5⟩ := hord5.2.2.2.2
    (δ := δ) (Ctop := Ctop) (B1 := B1) (ρ := ρ) (P := P) (T := T)
    (R3 := R3) (R4 := R4) hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third hsol.top_nonneg hsol.slope_nonneg
    hsol.outer_pos hsol.realize_pos hsol.metric_realization hsol.smoothCore_continuous hUcont hUderiv hUinit
    hR3 hE3cap hR4 hE4cap hε habs5
  refine ⟨fseq, ?_⟩
  exact ⟨hmode, hUcont, by simpa only [U] using hUderiv,
    by simpa only [U] using hUinit, Φ5, by simpa only [U] using hE5⟩

theorem exists_galerkin_approximation_converging_with_energy_five_bound
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
          (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
      ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N)
          (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 5 t ≤ Φ := by
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_energy_five_bound (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  exact ⟨fseq, hpath.1, hpath.2.2.2.2⟩

theorem per_mode_limit_weighted_energy_five_bound
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∀ σ : ℝ, σ ≤ 5 → ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤
          Cσ := by
  classical
  obtain ⟨fseq, hconv, Φ, hΦ⟩ := exists_galerkin_approximation_converging_with_energy_five_bound (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  intro σ hσ
  refine ⟨Φ, fun t ht => ?_⟩
  have hdom : ∀ i : TensorEigenIdx (I := I) (M := M) g₀ 0 2,
      tensorSobolevWeight (I := I) (M := M) i σ ≤
        tensorSobolevWeight (I := I) (M := M) i 5 := fun i =>
    Real.rpow_le_rpow_of_exponent_le (one_le_one_add_lambda (I := I) (M := M) i)
      hσ
  have hpartial : ∀ N : ℕ,
      ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i σ *
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2 ≤ Φ := by
    intro N
    refine le_trans (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _))) ?_
    exact hΦ N t ht
  exact fatou_sq_mass (eigenIdxFinset (I := I) (M := M) g₀)
    (tendsto_eigenIdxFinset_atTop (I := I) (M := M) g₀)
    (fun i => tensorSobolevWeight (I := I) (M := M) i σ)
    (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
    (fun N i => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i)
    (fun i => perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
      (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t)
    (fun i => hconv i t ht) Φ hpartial

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/GalerkinLadder.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/HigherOrder.lean ======
section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic (zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (cc_partial_le_norm smoothCcTensorBilinForm_ccTensor02Symm_symm eigenIdxFinset galerkinEnergy
    galerkin_energy_uniform_bound_perScale smoothCcToTensorHs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem galerkin_action_all_order_tame_bound (g₀ : SmoothRiemannianMetric I M)
    {κ R δ R5 : ℝ} (hhm : HasDeTurckRemainderAllOrderLadderBound (I := I) (M := M) g₀ κ)
    (hR : 0 ≤ R) (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
    (m : ℕ) :
    ∃ Kmid : ℝ, 0 ≤ Kmid ∧
      ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) ≤ R5 →
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            ((galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c).coeff i) ^ 2) ≤
          κ * (δ / (1 - δ) ^ 2) *
              Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) *
                  (c i) ^ 2) +
            Kmid * Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                (c i) ^ 2) := by
  classical
  obtain ⟨Clower, hClower, hladder⟩ := hhm.2 hδ0 hδ3
  refine ⟨Clower R5 m, hClower R5 m, ?_⟩
  intro F c hE5
  let T : SmoothCcTensor g₀ 0 2 :=
    ccTensor02Symm (I := I) (M := M) g₀
      (galerkinCoreRep (I := I) (M := M) g₀ R F c)
  have hsym : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g₀ T x u v =
        ccTensorBilin (I := I) g₀ T x v u := by
    dsimp only [T]
    exact smoothCcTensorBilinForm_ccTensor02Symm_symm
      (I := I) (M := M) g₀ _
  have hδg : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ := by
    dsimp only [T]
    exact galerkinRepFib (I := I) (M := M) g₀ hR hreal F c
  have hδZ : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ :=
    zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal
  have hT5 :
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ 5 T‖ ≤ R5 := by
    dsimp only [T]
    exact (galerkinRepHs_le (I := I) (M := M) g₀ 5 hR F c).trans hE5
  have hb := hladder T hsym hδg hδZ hT5 m
  obtain ⟨_, _, hsplit⟩ := lowData_split (I := I) (M := M) g₀ g₀
  rw [(hsplit T hsym hδ3 hδ0 hδg hδZ).1] at hb
  have htop := galerkinRepHs_le (I := I) (M := M) g₀ ((m : ℝ) + 2) hR F c
  have hmid := galerkinRepHs_le (I := I) (M := M) g₀ ((m : ℝ) + 1) hR F c
  have hrate : 0 ≤ δ / (1 - δ) ^ 2 := div_nonneg hδ0 (sq_nonneg _)
  have hα : 0 ≤ κ * (δ / (1 - δ) ^ 2) := mul_nonneg hhm.1 hrate
  have hb' := hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left htop hα)
    (mul_le_mul_of_nonneg_left hmid (hClower R5 m)))
  let W : SmoothCcTensor g₀ 0 2 :=
    (lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀ T hδ hδg hδZ).secondOrderAction
        (I := I) (M := M) T +
      (lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀ T hδ hδg hδZ).firstOrderAction
        (I := I) (M := M) T
  have hmass := cc_partial_le_norm (I := I) (M := M) g₀ 2 (m : ℝ) W F
  have hcc :
      _root_.DifferentialGeometry.Analysis.Spectral.ccTensorToHs
          (I := I) (M := M) g₀ 2 (m : ℝ) W =
        smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W := by
    refine TensorHs.ext ?_
    funext i
    simp only [_root_.DifferentialGeometry.Analysis.Spectral.ccTensorToHs_coeff,
      _root_.DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_coeff]
  rw [hcc] at hmass
  have hmassSmooth :
      ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          ((smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W).coeff i) ^ 2 ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W‖ ^ 2 := by
    simpa only [_root_.DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_coeff]
      using hmass
  have hgal :
      galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c =
        smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ) W := by
    unfold galerkinActionVector
    dsimp only [T, W]
  have hcoeff : ∀ i,
      (galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c).coeff i =
        (smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W).coeff i := by
    intro i
    rw [hgal]
    simp only [_root_.DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_coeff]
  have hmass' :
      ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          ((galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c).coeff i) ^ 2 ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W‖ ^ 2 := by
    simpa only [hcoeff] using hmassSmooth
  have hsqrtMass := Real.sqrt_le_sqrt hmass'
  have hsqrtNorm := Real.sqrt_sq (norm_nonneg
    (smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W))
  have hbW :
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (m : ℝ) W‖ ≤
        κ * (δ / (1 - δ) ^ 2) *
            Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) * (c i) ^ 2) +
          Clower R5 m * Real.sqrt (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) * (c i) ^ 2) := by
    simpa only [W] using hb'
  exact (hsqrtMass.trans_eq hsqrtNorm).trans hbW

theorem exists_uniform_galerkin_energy_bound_all_orders_above_five
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap T κ ε : ℝ}
    {hT : 0 < T} {hT1 : T ≤ 1}
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hsol : IsLowRegularitySolutionAt (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap)
    {fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (hpath : HasGalerkinApproximationEnergyFiveBound (I := I) (M := M) g₀ fLo hsol fseq)
    (hhm : HasDeTurckRemainderAllOrderLadderBound (I := I) (M := M) g₀ κ)
    (hε : 0 < ε)
    (habs : κ * (δ / (1 - δ) ^ 2) + ε < 1) :
    ∀ k : ℕ, ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
        (6 + (k : ℝ)) t ≤ Φ := by
  classical
  obtain ⟨Φ5, hE5⟩ := hpath.2.2.2.2
  let R5 : ℝ := Real.sqrt (max Φ5 0)
  have hE5cap : ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 5 t) ≤ R5 := by
    intro N t ht
    dsimp only [R5]
    exact Real.sqrt_le_sqrt ((hE5 N t ht).trans (le_max_left _ _))
  have hRpos : 0 < lowRegularityStateRadius Ctop B1 ρ P :=
    lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos
  let hmassPack : ∀ k : ℕ, ∃ Kmid : ℝ, 0 ≤ Kmid ∧
      ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) ≤ R5 →
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i ((5 + k : ℕ) : ℝ) *
            ((galerkinActionVector (I := I) (M := M) g₀ hRpos.le hsol.threshold_lt_one
              (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                (ρ := ρ) hsol.realize_pos.le hsol.metric_realization) F c).coeff i) ^ 2) ≤
          κ * (δ / (1 - δ) ^ 2) *
              Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i
                  (((5 + k : ℕ) : ℝ) + 2) * (c i) ^ 2) +
            Kmid * Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i
                (((5 + k : ℕ) : ℝ) + 1) * (c i) ^ 2) := fun k =>
    galerkin_action_all_order_tame_bound (I := I) (M := M) g₀ hhm hRpos.le hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third
      (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
        (ρ := ρ) hsol.realize_pos.le hsol.metric_realization) (5 + k)
  let Kmid : ℕ → ℝ := fun k => (hmassPack k).choose
  have hKmid : ∀ k, 0 ≤ Kmid k := fun k => (hmassPack k).choose_spec.1
  have hmass : ∀ k : ℕ,
      ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) ≤ R5 →
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i ((5 + k : ℕ) : ℝ) *
            ((galerkinActionVector (I := I) (M := M) g₀ hRpos.le hsol.threshold_lt_one
              (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                (ρ := ρ) hsol.realize_pos.le hsol.metric_realization) F c).coeff i) ^ 2) ≤
          κ * (δ / (1 - δ) ^ 2) *
              Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i
                  (((5 + k : ℕ) : ℝ) + 2) * (c i) ^ 2) +
            Kmid k * Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i
                (((5 + k : ℕ) : ℝ) + 1) * (c i) ^ 2) :=
    fun k => (hmassPack k).choose_spec.2
  obtain ⟨Cseed, hCseed, hseed⟩ := exists_zero_state_deTurck_remainder_spectral_bound (I := I) (M := M) g₀ g₀
    hRpos hsol.threshold_lt_one
    (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
      (ρ := ρ) hsol.realize_pos.le hsol.metric_realization) hsol.smoothCore_continuous
  let α : ℝ := κ * (δ / (1 - δ) ^ 2)
  have hα : 0 ≤ α := by
    dsimp only [α]
    exact mul_nonneg hhm.1 (div_nonneg hsol.threshold_nonneg (sq_nonneg _))
  have hclosure : ∀ (N : ℕ) (k : ℕ), ∀ t ∈ Set.Ico (0 : ℝ) T,
      2 * ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i *
              galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
                (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
                  hsol.outer_pos hsol.realize_pos hsol.metric_realization)
                (eigenIdxFinset (I := I) (M := M) g₀ N)
                (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i) ≤
        (2 * α + ε) * galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
            (6 + (k : ℝ) + 1) t +
          (Kmid k ^ 2 / ε) * galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
            (6 + (k : ℝ)) t +
          2 * Cseed (6 + k) *
            Real.sqrt (galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N)
              (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
              (6 + (k : ℝ)) t) := by
    intro N k t ht
    have hsplit : ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
              hsol.outer_pos hsol.realize_pos hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i =
          (galerkinActionVector (I := I) (M := M) g₀ hRpos.le hsol.threshold_lt_one
            (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
              (ρ := ρ) hsol.realize_pos.le hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i +
          (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
            hsol.outer_pos hsol.realize_pos hsol.metric_realization
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i := by
      intro i hi
      rw [galerkinForceTerm (I := I) (M := M) g₀ hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third
        hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos hsol.metric_realization hsol.smoothCore_continuous
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i, ite_eq_left hi]
      simp only [galerkinActionVector]
      module
    have hstatRaw := hseed (6 + k) (eigenIdxFinset (I := I) (M := M) g₀ N)
    have hstat : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
          ((boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
            hsol.outer_pos hsol.realize_pos hsol.metric_realization
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i) ^ 2 ≤
          Cseed (6 + k) ^ 2 := by
      simpa only [boundedDeTurckRemainderOnLowerState, Nat.cast_add,
        Nat.cast_ofNat] using hstatRaw
    have hladder :
        Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i ((6 + (k : ℝ)) - 1) *
            ((galerkinActionVector (I := I) (M := M) g₀ hRpos.le hsol.threshold_lt_one
              (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                (ρ := ρ) hsol.realize_pos.le hsol.metric_realization)
              (eigenIdxFinset (I := I) (M := M) g₀ N)
              (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i) ^ 2) ≤
            α * Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
              tensorSobolevWeight (I := I) (M := M) i ((6 + (k : ℝ)) + 1) *
                (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2) +
              Kmid k * Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
                  (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2) := by
      have hm := hmass k (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)
        (hE5cap N t (Set.Ico_subset_Icc_self ht))
      dsimp only [α]
      rw [show (6 + (k : ℝ)) - 1 = (((5 + k : ℕ) : ℝ)) by push_cast; ring,
        show (6 + (k : ℝ)) + 1 = (((5 + k : ℕ) : ℝ)) + 2 by push_cast; ring,
        show (6 + (k : ℝ)) = (((5 + k : ℕ) : ℝ)) + 1 by push_cast; ring]
      exact hm
    have hres := two_mul_sum_ladder_le (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (6 + (k : ℝ))
      (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)
      (fun i => (galerkinActionVector (I := I) (M := M) g₀ hRpos.le hsol.threshold_lt_one
        (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
          (ρ := ρ) hsol.realize_pos.le hsol.metric_realization)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i)
      (fun i => (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
        hsol.outer_pos hsol.realize_pos hsol.metric_realization
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i)
      (galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
          hsol.outer_pos hsol.realize_pos hsol.metric_realization)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t))
      (hCseed (6 + k)) hε hsplit hladder hstat
    unfold galerkinEnergy
    exact hres
  refine galerkin_energy_uniform_bound_perScale (I := I) (M := M)
    (g := g₀) (r := 0) (s₀ := 2)
    (U := galerkinSolutionMode (I := I) (M := M) g₀ fseq)
    (Fseq := fun N t => galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
      (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
        hsol.outer_pos hsol.realize_pos hsol.metric_realization)
      (eigenIdxFinset (I := I) (M := M) g₀ N)
      (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t))
    (sseq := fun N => eigenIdxFinset (I := I) (M := M) g₀ N)
    (T := T) (σ₀ := 6) (Cδ := 2 * α + ε)
    (Cmid := fun k => Kmid k ^ 2 / ε)
    (seed := fun k => 2 * Cseed (6 + k)) (B0 := fun _ => 0)
    (by dsimp only [α] at habs ⊢; nlinarith)
    (fun k => div_nonneg (sq_nonneg _) hε.le)
    hpath.2.1 hpath.2.2.1 hclosure ?_
  intro N k
  unfold galerkinEnergy
  have hz : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
        galerkinSolutionMode (I := I) (M := M) g₀ fseq N 0 i ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hpath.2.2.2.1 N i]
    ring
  rw [hz]

def HasUniformGalerkinEnergyBounds (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T) :
    Prop :=
  (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
        (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
    ∀ k : ℕ, ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
        (5 + (k : ℝ)) t ≤ Φ

theorem exists_galerkin_approximation_with_uniform_all_order_energy_bounds
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      HasUniformGalerkinEnergyBounds (I := I) (M := M) g₀ fLo fseq := by
  classical
  have hsol := hlo.toIsLowRegularitySolutionAt
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_energy_five_bound (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  obtain ⟨A, B, hgate, _hA3, _hB3, ε, hε, hbudget⟩ := hlo.exists_absorption_constants_and_margin
  obtain ⟨κ, hhm, hκA⟩ := hgate.2.2.2.2.2
  have hrate : 0 ≤ δ / (1 - δ) ^ 2 :=
    div_nonneg hsol.threshold_nonneg (sq_nonneg _)
  have hstate : 0 ≤ lowRegularityStateRadius Ctop B1 ρ P :=
    (lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos).le
  have hκrate : κ * (δ / (1 - δ) ^ 2) ≤
      A * (δ / (1 - δ) ^ 2) :=
    mul_le_mul_of_nonneg_right hκA hrate
  have hBstate : 0 ≤ B * lowRegularityStateRadius Ctop B1 ρ P :=
    mul_nonneg hgate.2.1 hstate
  have habs : κ * (δ / (1 - δ) ^ 2) + ε < 1 := by
    linarith only [hκrate, hBstate, hbudget]
  have hhigh := exists_uniform_galerkin_energy_bound_all_orders_above_five (I := I) (M := M) g₀ fLo hsol hpath hhm hε habs
  refine ⟨fseq, hpath.1, ?_⟩
  intro k
  cases k with
  | zero =>
      obtain ⟨Φ5, hE5⟩ := hpath.2.2.2.2
      refine ⟨Φ5, ?_⟩
      simpa only [Nat.cast_zero, add_zero] using hE5
  | succ k =>
      obtain ⟨Φ, hΦ⟩ := hhigh k
      refine ⟨Φ, ?_⟩
      intro N t ht
      have hidx : (5 : ℝ) + ((Nat.succ k : ℕ) : ℝ) = 6 + (k : ℝ) := by
        push_cast
        ring
      rw [hidx]
      exact hΦ N t ht

theorem per_mode_limit_weighted_energy_bound_all_orders
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∀ σ : ℝ, ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤
          Cσ := by
  classical
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_with_uniform_all_order_energy_bounds (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  intro σ
  obtain ⟨k, hk⟩ := exists_nat_ge (σ - 5)
  have hστ : σ ≤ 5 + (k : ℝ) := by linarith
  obtain ⟨Φ, hΦ⟩ := hpath.2 k
  refine ⟨Φ, ?_⟩
  exact weightedEnergyLimit_bound (I := I) (M := M) g₀ fLo fseq hpath.1 hστ hΦ

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Energy/HigherOrder.lean ======
