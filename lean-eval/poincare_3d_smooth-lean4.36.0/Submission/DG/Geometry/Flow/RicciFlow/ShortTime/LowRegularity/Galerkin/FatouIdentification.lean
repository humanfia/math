-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/LowerScaleAffine.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Forcing/HighRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/SecondOrderExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/Adapted.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/FatouIdentification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.Affine
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.Estimates
import Submission.DG.Analysis.Spectral.Intrinsic.CompactResolvent
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.CrossScaleCompatibility
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.StaticForcing
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.Class
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.Absorption
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.ForcingSequence
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.Energy
import Submission.DG.Analysis.Spectral.Intrinsic.HeatSemigroup.Projection.TimeL2EigenProjection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/LowerScaleAffine.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic
  (lowerState norm_maximalRegularityDuhamelSolutionField_zero_le zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (ccTensorToHs ccToHsLin smoothCcToTensorHs tensorResolventL2_isCompactOperator)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private abbrev loH1 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private abbrev loH2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev loH3 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)

private abbrev loH4 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (4 : ℝ)

private noncomputable abbrev incl32 (g : SmoothRiemannianMetric I M) :
    loH3 (I := I) (M := M) g →L[ℝ] loH2 (I := I) (M := M) g :=
  tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (by norm_num)

private def affState
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) (t : ℝ) :
    loH3 (I := I) (M := M) g :=
  tensorHsCongr (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = 3 by norm_num)
    (maximalRegularityDuhamelSolutionField (I := I) (M := M)
      (1 : ℝ) hT 0 f t)

def stateField
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    timeL2
      (TensorHs (I := I) (M := M) g 0 2 (((1 : ℕ) : ℝ) + 2)) T :=
  (tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)).compLpL
      2 (timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT 0 f)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem stateField_ae
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    stateField (I := I) (M := M) g hT f =ᵐ[timeMeasure T]
      fun t => tensorHsCongr (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT 0 f t) := by
  exact (tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT 0 f)

def duhamelH3
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    timeL2 (loH3 (I := I) (M := M) g) T :=
  (tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num)).compLpL
      2 (timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem duhamelH3_ae
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    duhamelH3 (I := I) (M := M) g hT f =ᵐ[timeMeasure T]
      affState (I := I) (M := M) g hT f :=
  (tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem norm_congrLp (g : SmoothRiemannianMetric I M) {a b T : ℝ} (h : a = b)
    (u : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    ‖(tensorHsCongrL (I := I) (M := M) g 0 2 h).compLpL 2 (timeMeasure T) u‖ =
      ‖u‖ := by
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
  apply congrArg ENNReal.toReal
  refine eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable
      ((tensorHsCongrL (I := I) (M := M) g 0 2 h).compLpL 2 (timeMeasure T) u))
    (Lp.aestronglyMeasurable u) ?_
  filter_upwards [(tensorHsCongrL (I := I) (M := M) g 0 2 h).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) u] with t ht
  rw [ht, tensorHsCongrL_apply, norm_tensorHsCongr]

omit [BoundarylessManifold I M] in
theorem norm_duhamelH3_le
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ‖duhamelH3 (I := I) (M := M) g hT f‖ ≤ (1 + T) * ‖f‖ :=
  le_trans
    (le_of_eq (norm_congrLp (I := I) (M := M) g _ _))
    (norm_maximalRegularityDuhamelSolutionField_zero_le (I := I) (M := M) (g₀ := g) hT f)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem affState_aemeas
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
      (affState (I := I) (M := M) g hT f) (timeMeasure T) := by
  have hfield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f t)
      (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hraw :=
    (tensorHsCongrL (I := I) (M := M) g 0 2
      (show (1 : ℝ) + 2 = 3 by norm_num)).continuous
      |>.comp_aestronglyMeasurable hfield
  with_unfolding_all
    refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
    rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem hsCongr_trans
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {a b c : ℝ} (hab : a = b) (hbc : b = c) (hac : a = c)
    (u : TensorHs (I := I) (M := M) g r s a) :
    tensorHsCongr (I := I) (M := M) g r s hbc
        (tensorHsCongr (I := I) (M := M) g r s hab u) =
      tensorHsCongr (I := I) (M := M) g r s hac u := by
  cases hab
  cases hbc
  rfl

def lowAffineSecondOrderAction
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ℝ → TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2) →L[ℝ]
      loH1 (I := I) (M := M) g :=
  fun t =>
    (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))).comp
      ((radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (incl32 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (tensorHsCongrL (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 2 = 3 by norm_num)))

theorem lowAffineSecondOrderAction_norm_le
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖lowAffineSecondOrderAction (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
      ‖lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))‖ := by
  let A2 :=
    lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let R3 :=
    radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 3 by norm_num) ρ
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    tensorHsCongrL (I := I) (M := M) g 0 2
      (show (1 : ℝ) + 2 = 3 by norm_num)
  have hR3 : ‖R3‖ ≤ 1 :=
    radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR3Q : ‖R3.comp Q‖ ≤ 1 := by
    exact (opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) + 2 = 3 by norm_num) R3).trans hR3
  change ‖A2.comp (R3.comp Q)‖ ≤ ‖A2‖
  calc
    ‖A2.comp (R3.comp Q)‖ ≤ ‖A2‖ * ‖R3.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A2‖ * 1 :=
      mul_le_mul_of_nonneg_left hR3Q (norm_nonneg A2)
    _ = ‖A2‖ := mul_one _

theorem lowAffineSecondOrderAction_measurable_and_bounded
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ v : loH2 (I := I) (M := M) g,
      ‖lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ C)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ∃ C2 : NNReal, (C2 : ℝ) = C ∧
      AEStronglyMeasurable
          (lowAffineSecondOrderAction (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T,
          ‖lowAffineSecondOrderAction (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f t‖ ≤ (C2 : ℝ)) := by
  let u : ℝ → loH3 (I := I) (M := M) g :=
    affState (I := I) (M := M) g hT f
  have hfield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f t)
      (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hu : AEStronglyMeasurable u (timeMeasure T) := by
    have hraw :=
      (tensorHsCongrL (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = 3 by norm_num)).continuous
        |>.comp_aestronglyMeasurable hfield
    with_unfolding_all
      refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
      rfl
  have hju : AEStronglyMeasurable
      (fun t => incl32 (I := I) (M := M) g (u t)) (timeMeasure T) :=
    (incl32 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA2 : AEStronglyMeasurable
      (fun t => lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g (u t))) (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hju
  have hR3 : AEStronglyMeasurable
      (fun t => radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (incl32 (I := I) (M := M) g (u t))) (timeMeasure T) :=
    radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => tensorHsCongrL (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = 3 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR3Q : AEStronglyMeasurable
      (fun t =>
        (radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
            (incl32 (I := I) (M := M) g (u t))).comp
          (tensorHsCongrL (I := I) (M := M) g 0 2
            (show (1 : ℝ) + 2 = 3 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2))
      (loH3 (I := I) (M := M) g)
      (loH3 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR3 hQ
  have hmeas : AEStronglyMeasurable
      (lowAffineSecondOrderAction (I := I) (M := M)
        g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) := by
    have hraw :=
      (ContinuousLinearMap.compL ℝ
        (TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2))
        (loH3 (I := I) (M := M) g)
        (loH1 (I := I) (M := M) g)).continuous₂
          |>.comp_aestronglyMeasurable₂ hA2 hR3Q
    with_unfolding_all
      change @AEStronglyMeasurable ℝ
        (TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2) →L[ℝ]
          loH1 (I := I) (M := M) g)
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Real.measurableSpace Real.measurableSpace
        (lowAffineSecondOrderAction (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f) (timeMeasure T)
      refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
      rfl
  let C2 : NNReal := ⟨C, hC⟩
  have hbound : ∀ᵐ t ∂timeMeasure T,
      ‖lowAffineSecondOrderAction (I := I) (M := M)
        g hρ hδ0 hδ_le hreal hT f t‖ ≤ (C2 : ℝ) := by
    refine Filter.Eventually.of_forall fun t => ?_
    exact (lowAffineSecondOrderAction_norm_le (I := I) (M := M)
      g hρ hδ0 hδ_le hreal hT f t).trans
        (hbd (incl32 (I := I) (M := M) g (u t)))
  exact ⟨C2, rfl, hmeas, hbound⟩

def lowAffineSecondOrderActionHigh
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ℝ → TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2) →L[ℝ]
      loH2 (I := I) (M := M) g :=
  fun t =>
    (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))).comp
      ((radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 4 by norm_num) ρ
          (incl32 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (tensorHsCongrL (I := I) (M := M) g 0 2
          (show (2 : ℝ) + 2 = 4 by norm_num)))

theorem lowAffineSecondOrderActionHigh_norm_le
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖lowAffineSecondOrderActionHigh (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
      ‖lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))‖ := by
  let A2 :=
    lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let R4 :=
    radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 4 by norm_num) ρ
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    tensorHsCongrL (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 2 = 4 by norm_num)
  have hR4 : ‖R4‖ ≤ 1 :=
    radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR4Q : ‖R4.comp Q‖ ≤ 1 := by
    exact (opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) + 2 = 4 by norm_num) R4).trans hR4
  change ‖A2.comp (R4.comp Q)‖ ≤ ‖A2‖
  calc
    ‖A2.comp (R4.comp Q)‖ ≤ ‖A2‖ * ‖R4.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A2‖ * 1 :=
      mul_le_mul_of_nonneg_left hR4Q (norm_nonneg A2)
    _ = ‖A2‖ := mul_one _

theorem lowAffineSecondOrderActionHigh_measurable_and_bounded
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ v : loH2 (I := I) (M := M) g,
      ‖lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ C)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ∃ C2 : NNReal, (C2 : ℝ) = C ∧
      AEStronglyMeasurable
          (lowAffineSecondOrderActionHigh (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T,
          ‖lowAffineSecondOrderActionHigh (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f t‖ ≤ (C2 : ℝ)) := by
  have hu := affState_aemeas (I := I) (M := M) g hT f
  have hju : AEStronglyMeasurable
      (fun t => incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) (timeMeasure T) :=
    (incl32 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA2 : AEStronglyMeasurable
      (fun t => lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hju
  have hR4 : AEStronglyMeasurable
      (fun t => radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 4 by norm_num) ρ
          (incl32 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => tensorHsCongrL (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 2 = 4 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR4Q : AEStronglyMeasurable
      (fun t =>
        (radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 4 by norm_num) ρ
            (incl32 (I := I) (M := M) g
              (affState (I := I) (M := M) g hT f t))).comp
          (tensorHsCongrL (I := I) (M := M) g 0 2
            (show (2 : ℝ) + 2 = 4 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2))
      (loH4 (I := I) (M := M) g)
      (loH4 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR4 hQ
  have hmeas : AEStronglyMeasurable
      (lowAffineSecondOrderActionHigh (I := I) (M := M)
        g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) := by
    have hraw :=
      (ContinuousLinearMap.compL ℝ
        (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2))
        (loH4 (I := I) (M := M) g)
        (loH2 (I := I) (M := M) g)).continuous₂
          |>.comp_aestronglyMeasurable₂ hA2 hR4Q
    with_unfolding_all
      change @AEStronglyMeasurable ℝ
        (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2) →L[ℝ]
          loH2 (I := I) (M := M) g)
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Real.measurableSpace Real.measurableSpace
        (lowAffineSecondOrderActionHigh (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f) (timeMeasure T)
      refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
      rfl
  refine ⟨⟨C, hC⟩, rfl, hmeas, Filter.Eventually.of_forall fun t => ?_⟩
  exact (lowAffineSecondOrderActionHigh_norm_le (I := I) (M := M)
    g hρ hδ0 hδ_le hreal hT f t).trans (hbd _)

theorem lowAffineSecondOrderAction_compatible
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hsq : ∀ v : loH2 (I := I) (M := M) g,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v) =
        (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (3 : ℝ) ≤ 4 by norm_num)))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) (t : ℝ) :
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
        (lowAffineSecondOrderActionHigh (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f t) =
      (lowAffineSecondOrderAction (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f t).comp
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 2 by norm_num)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hpt := DFunLike.congr_fun
    (hsq (incl32 (I := I) (M := M) g
      (affState (I := I) (M := M) g hT f t)))
    ((radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 4 by norm_num) ρ
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t)))
      (tensorHsCongr (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 2 = 4 by norm_num) x))
  have hrad := DFunLike.congr_fun
    (radialCLM_incl (I := I) (M := M) g
      (show (0 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 4 by norm_num)
      (show (3 : ℝ) ≤ 4 by norm_num) ρ
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)))
    (tensorHsCongr (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 2 = 4 by norm_num) x)
  have hincl := tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (show (1 : ℝ) + 2 = 3 by norm_num)
    (show (2 : ℝ) + 2 = 4 by norm_num)
    (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 2 by norm_num)
    (show (3 : ℝ) ≤ 4 by norm_num) x
  simp only [ContinuousLinearMap.comp_apply] at hpt hrad
  rw [hrad] at hpt
  simp only [lowAffineSecondOrderActionHigh, lowAffineSecondOrderAction, ContinuousLinearMap.comp_apply,
    tensorHsCongrL_apply, hincl]
  exact hpt

def lowFirstOrderAffineOperator
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ℝ → TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1) →L[ℝ]
      loH1 (I := I) (M := M) g :=
  fun t =>
    (FLo (affState (I := I) (M := M) g hT f t)).comp
      ((radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 2 by norm_num) ρ
          (incl32 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (tensorHsCongrL (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 1 = 2 by norm_num)))

theorem lowFirstOrderAffineOperator_norm_le
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t‖ ≤
      ‖FLo (affState (I := I) (M := M) g hT f t)‖ := by
  let A1 := FLo (affState (I := I) (M := M) g hT f t)
  let R2 :=
    radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 2 by norm_num) ρ
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    tensorHsCongrL (I := I) (M := M) g 0 2
      (show (1 : ℝ) + 1 = 2 by norm_num)
  have hR2 : ‖R2‖ ≤ 1 :=
    radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR2Q : ‖R2.comp Q‖ ≤ 1 := by
    exact (opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) + 1 = 2 by norm_num) R2).trans hR2
  change ‖A1.comp (R2.comp Q)‖ ≤ ‖A1‖
  calc
    ‖A1.comp (R2.comp Q)‖ ≤ ‖A1‖ * ‖R2.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A1‖ * 1 :=
      mul_le_mul_of_nonneg_left hR2Q (norm_nonneg A1)
    _ = ‖A1‖ := mul_one _

theorem lowFirstOrderAffineOperator_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    (hFLo : Continuous FLo)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) (timeMeasure T) := by
  have hu := affState_aemeas (I := I) (M := M) g hT f
  have hju : AEStronglyMeasurable
      (fun t => incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) (timeMeasure T) :=
    (incl32 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA1 : AEStronglyMeasurable
      (fun t => FLo (affState (I := I) (M := M) g hT f t))
      (timeMeasure T) :=
    hFLo.comp_aestronglyMeasurable hu
  have hR2 : AEStronglyMeasurable
      (fun t => radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 2 by norm_num) ρ
          (incl32 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => tensorHsCongrL (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 1 = 2 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR2Q : AEStronglyMeasurable
      (fun t =>
        (radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 2 by norm_num) ρ
            (incl32 (I := I) (M := M) g
              (affState (I := I) (M := M) g hT f t))).comp
          (tensorHsCongrL (I := I) (M := M) g 0 2
            (show (1 : ℝ) + 1 = 2 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1))
      (loH2 (I := I) (M := M) g)
      (loH2 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR2 hQ
  have hraw :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1))
      (loH2 (I := I) (M := M) g)
      (loH1 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hA1 hR2Q
  with_unfolding_all
    change @AEStronglyMeasurable ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1) →L[ℝ]
        loH1 (I := I) (M := M) g)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Real.measurableSpace Real.measurableSpace
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f)
      (timeMeasure T)
    refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
    rfl

theorem lowFirstOrderAffineOperator_memLp
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    (hFLo : Continuous FLo)
    {Z L : ℝ} (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (hFbd : ∀ x : loH3 (I := I) (M := M) g, ‖FLo x‖ ≤ Z + L * ‖x‖)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ∃ hmem : MemLp
        (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) 2 (timeMeasure T),
      ‖hmem.toLp (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f)‖ ≤
        L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z := by
  refine memLp_clm_affine (duhamelH3 (I := I) (M := M) g hT f) _
    (lowFirstOrderAffineOperator_aestronglyMeasurable (I := I) (M := M) g ρ FLo hFLo hT f) hL hZ ?_
  filter_upwards [duhamelH3_ae (I := I) (M := M) g hT f] with t hd
  rw [hd]
  exact (lowFirstOrderAffineOperator_norm_le (I := I) (M := M) g hρ FLo hT f t).trans (hFbd _)

def highFirstOrderAffineOperator
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FHi : loH3 (I := I) (M := M) g →
      (loH3 (I := I) (M := M) g →L[ℝ] loH2 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ℝ → TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1) →L[ℝ]
      loH2 (I := I) (M := M) g :=
  fun t =>
    (FHi (affState (I := I) (M := M) g hT f t)).comp
      ((radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (incl32 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (tensorHsCongrL (I := I) (M := M) g 0 2
          (show (2 : ℝ) + 1 = 3 by norm_num)))

theorem highFirstOrderAffineOperator_norm_le
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FHi : loH3 (I := I) (M := M) g →
      (loH3 (I := I) (M := M) g →L[ℝ] loH2 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f t‖ ≤
      ‖FHi (affState (I := I) (M := M) g hT f t)‖ := by
  let A1 := FHi (affState (I := I) (M := M) g hT f t)
  let R3 :=
    radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 3 by norm_num) ρ
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    tensorHsCongrL (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 1 = 3 by norm_num)
  have hR3 : ‖R3‖ ≤ 1 :=
    radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR3Q : ‖R3.comp Q‖ ≤ 1 := by
    exact (opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) + 1 = 3 by norm_num) R3).trans hR3
  change ‖A1.comp (R3.comp Q)‖ ≤ ‖A1‖
  calc
    ‖A1.comp (R3.comp Q)‖ ≤ ‖A1‖ * ‖R3.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A1‖ * 1 :=
      mul_le_mul_of_nonneg_left hR3Q (norm_nonneg A1)
    _ = ‖A1‖ := mul_one _

theorem highFirstOrderAffineOperator_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FHi : loH3 (I := I) (M := M) g →
      (loH3 (I := I) (M := M) g →L[ℝ] loH2 (I := I) (M := M) g))
    (hFHi : Continuous FHi)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
      (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) (timeMeasure T) := by
  have hu := affState_aemeas (I := I) (M := M) g hT f
  have hju : AEStronglyMeasurable
      (fun t => incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) (timeMeasure T) :=
    (incl32 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA1 : AEStronglyMeasurable
      (fun t => FHi (affState (I := I) (M := M) g hT f t))
      (timeMeasure T) :=
    hFHi.comp_aestronglyMeasurable hu
  have hR3 : AEStronglyMeasurable
      (fun t => radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (incl32 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => tensorHsCongrL (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 1 = 3 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR3Q : AEStronglyMeasurable
      (fun t =>
        (radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
            (incl32 (I := I) (M := M) g
              (affState (I := I) (M := M) g hT f t))).comp
          (tensorHsCongrL (I := I) (M := M) g 0 2
            (show (2 : ℝ) + 1 = 3 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1))
      (loH3 (I := I) (M := M) g)
      (loH3 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR3 hQ
  have hraw :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1))
      (loH3 (I := I) (M := M) g)
      (loH2 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hA1 hR3Q
  with_unfolding_all
    change @AEStronglyMeasurable ℝ
      (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1) →L[ℝ]
        loH2 (I := I) (M := M) g)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Real.measurableSpace Real.measurableSpace
      (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)
      (timeMeasure T)
    refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
    rfl

theorem highFirstOrderAffineOperator_memLp
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FHi : loH3 (I := I) (M := M) g →
      (loH3 (I := I) (M := M) g →L[ℝ] loH2 (I := I) (M := M) g))
    (hFHi : Continuous FHi)
    {Z L : ℝ} (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (hFbd : ∀ x : loH3 (I := I) (M := M) g, ‖FHi x‖ ≤ Z + L * ‖x‖)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ∃ hmem : MemLp
        (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) 2 (timeMeasure T),
      ‖hmem.toLp (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)‖ ≤
        L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z := by
  refine memLp_clm_affine (duhamelH3 (I := I) (M := M) g hT f) _
    (highFirstOrderAffineOperator_aestronglyMeasurable (I := I) (M := M) g ρ FHi hFHi hT f) hL hZ ?_
  filter_upwards [duhamelH3_ae (I := I) (M := M) g hT f] with t hd
  rw [hd]
  exact (highFirstOrderAffineOperator_norm_le (I := I) (M := M) g hρ FHi hT f t).trans (hFbd _)

theorem firstOrderAffineOperators_compatible
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FHi : loH3 (I := I) (M := M) g →
      (loH3 (I := I) (M := M) g →L[ℝ] loH2 (I := I) (M := M) g))
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    (hFComm : ∀ x : loH3 (I := I) (M := M) g,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp (incl32 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) :
    ∀ᵐ t ∂timeMeasure T,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f t) =
        (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) + 1 ≤ (2 : ℝ) + 1 by norm_num)) := by
  have hsq : ∀ t : ℝ,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          ((FHi (duhamelH3 (I := I) (M := M) g hT f t)).comp
            (radialCLM (I := I) (M := M) g
              (show (0 : ℝ) ≤ 3 by norm_num) ρ
              (incl32 (I := I) (M := M) g
                (duhamelH3 (I := I) (M := M) g hT f t)))) =
        ((FLo (duhamelH3 (I := I) (M := M) g hT f t)).comp
            (radialCLM (I := I) (M := M) g
              (show (0 : ℝ) ≤ 2 by norm_num) ρ
              (incl32 (I := I) (M := M) g
                (duhamelH3 (I := I) (M := M) g hT f t)))).comp
          (incl32 (I := I) (M := M) g) := by
    intro t
    refine ContinuousLinearMap.ext fun x => ?_
    have hcoef := DFunLike.congr_fun
      (hFComm (duhamelH3 (I := I) (M := M) g hT f t))
      (radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
        (incl32 (I := I) (M := M) g
          (duhamelH3 (I := I) (M := M) g hT f t)) x)
    have hrad := DFunLike.congr_fun
      (radialCLM_incl (I := I) (M := M) g
        (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 3 by norm_num)
        (show (2 : ℝ) ≤ 3 by norm_num) ρ
        (incl32 (I := I) (M := M) g
          (duhamelH3 (I := I) (M := M) g hT f t))) x
    simp only [ContinuousLinearMap.comp_apply] at hcoef hrad ⊢
    rw [hcoef, hrad]
  filter_upwards [duhamelH3_ae (I := I) (M := M) g hT f] with t hd
  refine ContinuousLinearMap.ext fun x => ?_
  have hpt := DFunLike.congr_fun (hsq t)
    (tensorHsCongrL (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 1 = 3 by norm_num) x)
  rw [hd] at hpt
  simp only [ContinuousLinearMap.comp_apply] at hpt
  have hincl := tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (show (1 : ℝ) + 1 = 2 by norm_num)
    (show (2 : ℝ) + 1 = 3 by norm_num)
    (show (1 : ℝ) + 1 ≤ (2 : ℝ) + 1 by norm_num)
    (show (2 : ℝ) ≤ 3 by norm_num) x
  simp only [highFirstOrderAffineOperator, lowFirstOrderAffineOperator, ContinuousLinearMap.comp_apply,
    tensorHsCongrL_apply, hincl]
  exact hpt

private theorem firstOrderAffineOperator_self
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (loH1 (I := I) (M := M) g) T) (t : ℝ)
    (v : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1))
    (hv : tensorHsCongr (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 1 = 2 by norm_num) v =
      incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) :
    lowerScaleForce (I := I) (M := M) g +
        (lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal hT f t
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              (1 : ℝ) hT 0 f t) +
          lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t v) =
      lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g hρ.le hδ0 hδ_le hreal FLo
        (affState (I := I) (M := M) g hT f t) := by
  have h3 : radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))
        (tensorHsCongr (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 2 = 3 by norm_num)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (1 : ℝ) hT 0 f t)) =
      lowRadialH3 (I := I) (M := M) g ρ
        (affState (I := I) (M := M) g hT f t) :=
    radialCLM_h3 (I := I) (M := M) g hρ
      (affState (I := I) (M := M) g hT f t)
  have h2 : radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 2 by norm_num) ρ
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t)) =
      lowRadialHs (I := I) (M := M) g ρ
        (incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t)) :=
    radialCLM_h2 (I := I) (M := M) g hρ.le
      (incl32 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  simp only [lowAffineSecondOrderAction, lowFirstOrderAffineOperator, lowerScaleNonlinearityWithFirstOrderOperator,
    ContinuousLinearMap.comp_apply, tensorHsCongrL_apply]
  rw [hv, h3, h2]
  abel

theorem low_order_forcing_eq_affine_fixed_point
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {R ρ δ T : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hRρ : R ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g g hδ hreal))
    (hA2cont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (combinedLowerScaleActionCoefficients (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder (I := I) (M := M))
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    (hFLo : Continuous FLo)
    (hFcore : ∀ S : SmoothCcTensor g 0 2,
      FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (firstOrderCoreActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (loH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      stateField (I := I) (M := M) g hT f t ∈
        lowerState (I := I) (M := M) g 1 R)
    (hforce : f =ᵐ[timeMeasure T] fun t =>
      tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal
          (aeSetLift
            (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t)))
    (hA2 : AEStronglyMeasurable
      (lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
        hT f) (timeMeasure T))
    (C2 : NNReal)
    (hC2 : ∀ᵐ t ∂timeMeasure T,
      ‖lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
        hT f t‖ ≤ (C2 : ℝ))
    (hA1 : MemLp
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) 2 (timeMeasure T)) :
    f =
      nonautL2Map (I := I) (M := M) hT hT1
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) g 0 2)
          (lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
            hT f) hA2 C2 hC2
          (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) hA1 f +
        liftForceLo (I := I) (M := M) g g T := by
  let field :=
    maximalRegularityDuhamelSolutionField (I := I) (M := M)
      (1 : ℝ) hT
      (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f
  let state := stateField (I := I) (M := M) g hT f
  let A2 :=
    lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' hT f
  let A1 := lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f
  have hlift := aeSetLift_coe_ae
    (zero_mem_lowerState (I := I) (M := M) g 1 hR.le) state hball
  have hstateCoe := stateField_ae (I := I) (M := M) g hT f
  have htop := timeOp_apply_ae A2 hA2 C2 hC2 field
  have hfirst := timeOpL2_apply_ae A1 hA1
    (fun t => (zeroDuhamelCross (I := I) (M := M)
      hT
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      f).repr t)
    (zeroRepr_meas (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) f)
    (zeroReprNN (I := I) (M := M) hT f)
    (zeroRepr_ae_le (I := I) (M := M) hT
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) f)
  have hduh := duhamel_incl (I := I) (M := M) hT hT1
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
    (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f
  have hzero := zeroRepr_ae (I := I) (M := M) hT hT1
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) f
  rw [← hduh] at hzero
  have hincl :=
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)).coeFn_compLpL
        (p := 2) (μ := timeMeasure T) field
  have hrepr :
      (fun t => (zeroDuhamelCross (I := I) (M := M)
          hT
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          f).repr t) =ᵐ[timeMeasure T]
        fun t => tensorHsInclusion (I := I) (M := M)
          (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith) (field t) := by
    filter_upwards [hzero, hincl] with t hz hi
    exact hz.trans hi
  have hconst :
      liftForceLo (I := I) (M := M) g g T =ᵐ[timeMeasure T]
        fun _ => lowerScaleForce (I := I) (M := M) g := by
    rw [liftForceLo_lowerScale (I := I) (M := M)]
    exact timeConstL2_coeFn T (lowerScaleForce (I := I) (M := M) g)
  refine Lp.ext ?_
  filter_upwards [hforce, hlift, hstateCoe, htop, hfirst, hrepr, hconst,
    Lp.coeFn_add
      (nonautL2Map (I := I) (M := M) hT hT1
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        A2 hA2 C2 hC2 A1 hA1 f)
      (liftForceLo (I := I) (M := M) g g T),
    Lp.coeFn_add
      (timeOp A2 hA2 C2 hC2 field)
      (a1L2Term (I := I) (M := M) hT hT1
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        A1 hA1 f)] with t hft hlt hst h2 h1 hr hc houter hinner
  have hstate := deTurckRemainderOnLowerState_affine (I := I) (M := M) hDim g
    hR hρ hRρ hδ0 hδ_le hδ hreal hreal' hNcont hcore hA2cont
    hA2core FLo hFLo hFcore
    (aeSetLift
      (zero_mem_lowerState (I := I) (M := M) g 1 hR.le) state t)
  have hstate' :
      tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
          (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal
            (aeSetLift
              (zero_mem_lowerState (I := I) (M := M) g 1 hR.le) state t)) =
        lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' FLo
          (affState (I := I) (M := M) g hT f t) := by
    rw [hstate]
    congr 1
    rw [hlt, hst]
    simpa only [affState, field] using
      hsCongr_trans (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)
        (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
        (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num) (field t)
  have hv :
      tensorHsCongr (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 1 = 2 by norm_num)
          ((zeroDuhamelCross (I := I) (M := M)
            hT
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            f).repr t) =
        incl32 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t) := by
    rw [hr]
    simpa only [affState, field] using
      tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 = 2 by norm_num)
        (show (1 : ℝ) + 2 = 3 by norm_num)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (show (2 : ℝ) ≤ 3 by norm_num) (field t)
  have hself := firstOrderAffineOperator_self (I := I) (M := M) g
    hρ hδ0 hδ_le hreal' FLo hT f t
    ((zeroDuhamelCross (I := I) (M := M)
      hT
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      f).repr t) hv
  change (timeOp A2 hA2 C2 hC2 field) t = A2 t (field t) at h2
  change
    (a1L2Term (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A1 hA1 f) t =
        A1 t ((zeroDuhamelCross (I := I) (M := M)
          hT
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          f).repr t) at h1
  change (f : timeL2 (loH1 (I := I) (M := M) g) T) t =
    (nonautL2Map (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A2 hA2 C2 hC2 A1 hA1 f +
        liftForceLo (I := I) (M := M) g g T) t
  rw [houter, Pi.add_apply]
  change (f : timeL2 (loH1 (I := I) (M := M) g) T) t =
    (timeOp A2 hA2 C2 hC2 field +
      a1L2Term (I := I) (M := M) hT hT1
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        A1 hA1 f) t +
      (liftForceLo (I := I) (M := M) g g T) t
  rw [hinner, Pi.add_apply, h2, h1, hc]
  rw [hft, hstate', ← hself]
  abel

theorem exists_affine_forcing_operator_with_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {R ρ δ T B2 Z L : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g g hδ hreal))
    (hA2cont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (combinedLowerScaleActionCoefficients (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder (I := I) (M := M))
    (hB2 : 0 ≤ B2)
    (hA2bd : ∀ v : loH2 (I := I) (M := M) g,
      ‖lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v‖ ≤ B2)
    (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (FHi : loH3 (I := I) (M := M) g →
      (loH3 (I := I) (M := M) g →L[ℝ] loH2 (I := I) (M := M) g))
    (FLo : loH3 (I := I) (M := M) g →
      (loH2 (I := I) (M := M) g →L[ℝ] loH1 (I := I) (M := M) g))
    (hFHi : Continuous FHi) (hFLo : Continuous FLo)
    (hFLoCore : ∀ S : SmoothCcTensor g 0 2,
      FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (firstOrderCoreActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (hFHiBd : ∀ x : loH3 (I := I) (M := M) g, ‖FHi x‖ ≤ Z + L * ‖x‖)
    (hFLoBd : ∀ x : loH3 (I := I) (M := M) g, ‖FLo x‖ ≤ Z + L * ‖x‖)
    (hFComm : ∀ x : loH3 (I := I) (M := M) g,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp (incl32 (I := I) (M := M) g))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (loH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      stateField (I := I) (M := M) g hT f t ∈
        lowerState (I := I) (M := M) g 1 R)
    (hforce : f =ᵐ[timeMeasure T] fun t =>
      tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal
          (aeSetLift
            (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t))) :
    ∃ (C2 : NNReal)
      (hA2 : AEStronglyMeasurable
        (lowAffineSecondOrderAction (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' hT f) (timeMeasure T))
      (hC2 : ∀ᵐ t ∂timeMeasure T,
        ‖lowAffineSecondOrderAction (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' hT f t‖ ≤ (C2 : ℝ))
      (hA1 : MemLp
        (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) 2
          (timeMeasure T))
      (hA1Hi : MemLp
        (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) 2
          (timeMeasure T)),
      (C2 : ℝ) = B2 ∧
      ‖hA1.toLp (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f)‖ ≤
          L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z ∧
        ‖hA1Hi.toLp
            (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)‖ ≤
          L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z ∧
        (∀ᵐ t ∂timeMeasure T,
          (tensorHsInclusion (I := I) (M := M)
              (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
              (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f t) =
            (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t).comp
              (tensorHsInclusion (I := I) (M := M)
                (g := g) (r := 0) (s := 2)
                (show (1 : ℝ) + 1 ≤ (2 : ℝ) + 1 by norm_num))) ∧
        f =
          nonautL2Map (I := I) (M := M) hT hT1
              (tensorResolventL2_isCompactOperator
                (I := I) (M := M) g 0 2)
              (lowAffineSecondOrderAction (I := I) (M := M) g
                hρ.le hδ0 hδ_le hreal' hT f) hA2 C2 hC2
              (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) hA1 f +
            liftForceLo (I := I) (M := M) g g T := by
  obtain ⟨C2, hC2eq, hA2, hC2⟩ :=
    lowAffineSecondOrderAction_measurable_and_bounded (I := I) (M := M) g
      hρ.le hδ0 hδ_le hreal' hA2cont hB2 hA2bd hT f
  obtain ⟨hA1, hA1norm⟩ :=
    lowFirstOrderAffineOperator_memLp (I := I) (M := M) g hρ.le FLo hFLo hZ hL hFLoBd hT f
  obtain ⟨hA1Hi, hA1HiNorm⟩ :=
    highFirstOrderAffineOperator_memLp (I := I) (M := M) g hρ.le FHi hFHi hZ hL hFHiBd
      hT f
  have hsq :=
    firstOrderAffineOperators_compatible (I := I) (M := M) g ρ FHi FLo hFComm hT f
  have heq := low_order_forcing_eq_affine_fixed_point (I := I) (M := M) hDim g
    hR hρ hRρ hδ0 hδ_le hδ hreal hreal'
    hNcont hcore hA2cont hA2core FLo hFLo hFLoCore
    hT hT1 f hball hforce hA2 C2 hC2 hA1
  exact ⟨C2, hA2, hC2, hA1, hA1Hi, hC2eq, hA1norm, hA1HiNorm, hsq, heq⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/LowerScaleAffine.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Forcing/HighRegularity.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic (lowerState zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (ccTensorToHs ccToHsLin deTurckSmoothN smoothCcToTensorHs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem force_hi_smooth
    (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ P : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) P‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (field : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2
      (((1 : ℕ) : ℝ) + 2)) T)
    (fHi : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ)) T)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2
      ((1 : ℕ) : ℝ)) T)
    (hstate : ∀ᵐ t ∂timeMeasure T,
      field t ∈ lowerState (I := I) (M := M) g₀ 1 R)
    (hforce : fLo =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le) field t))
    (hincl : ∀ᵐ t ∂timeMeasure T,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num) (fHi t) = fLo t)
    (F : ℝ → SmoothCcTensor g₀ 0 2)
    (hpin : ∀ᵐ t ∂timeMeasure T,
      smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 2) (F t) = field t)
    (hball : ∀ t : ℝ,
      ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
        (smoothCcToTensorHs (I := I) (M := M) g₀
          (((1 : ℕ) : ℝ) + 2) (F t))‖ ≤ R) :
    (fun t => fHi t) =ᵐ[timeMeasure T]
      fun t => deTurckSmoothN (I := I) (M := M) g₀ g_bg 2
        (ccTensor02Symm (I := I) (M := M) g₀ (F t)) hδ
        (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ (F t) (hball t))) := by
  have hlo := deTurck_remainder_forcing_eq_smooth_remainder_ae (I := I) (M := M) g₀ g_bg hR hδ
    hreal hcore field fLo hstate hforce F hpin hball
  filter_upwards [hincl, hlo] with t hi hlow
  apply tensorHsInclusion_injective (I := I) (M := M) (g := g₀)
    (r := 0) (s := 2) (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num)
  calc
    tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num) (fHi t) = fLo t := hi
    _ = deTurckSmoothN (I := I) (M := M) g₀ g_bg 1
        (ccTensor02Symm (I := I) (M := M) g₀ (F t)) hδ
        (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ (F t) (hball t))) := hlow
    _ = tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num)
        (deTurckSmoothN (I := I) (M := M) g₀ g_bg 2
          (ccTensor02Symm (I := I) (M := M) g₀ (F t)) hδ
          (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ (F t) (hball t)))) :=
      (deTurckSmoothN_incl (I := I) (M := M) g₀ g_bg
        (a := 1) (b := 2) (by norm_num)
        (ccTensor02Symm (I := I) (M := M) g₀ (F t)) hδ
        (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ (F t) (hball t)))).symm

noncomputable def liftHiN
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (FHi : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)))
    (v : TensorHs (I := I) (M := M) g 0 2 (4 : ℝ)) :
    TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) :=
  staticForce (I := I) (M := M) g g (2 : ℝ) +
    lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (4 : ℝ) by norm_num) v)
        (radialCLM (I := I) (M := M) g (show (0 : ℝ) ≤ (4 : ℝ) by norm_num) ρ
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (4 : ℝ) by norm_num) v) v) +
    FHi (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) v)
        (lowRadialH3 (I := I) (M := M) g ρ
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) v))

theorem hiN_incl
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (FHi : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)))
    (FLo : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)))
    (hA2sq : ∀ w : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal w) =
        (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal w).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (3 : ℝ) ≤ (4 : ℝ) by norm_num)))
    (hFComm : ∀ x : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)))
    (v : TensorHs (I := I) (M := M) g 0 2 (4 : ℝ)) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)
        (liftHiN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal FHi v) =
      lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g hρ.le hδ0 hδ_le hreal FLo
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) v) := by
  set u : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) :=
    tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) v with hudef
  set w : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) :=
    tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (4 : ℝ) by norm_num) v with hwdef
  have hwu : tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u = w := by
    rw [hudef, hwdef]
    exact (tensorHsInclusion_trans_apply (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
      (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) v).symm
  have hstat : tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)
      (staticForce (I := I) (M := M) g g (2 : ℝ)) =
      lowerScaleForce (I := I) (M := M) g := by
    rw [staticForce_incl (I := I) (M := M) g g
      (show (1 : ℝ) ≤ (2 : ℝ) by norm_num),
      lowerScaleForce_eq_static (I := I) (M := M) g]
  have hrad4 : tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (3 : ℝ) ≤ (4 : ℝ) by norm_num)
      (radialCLM (I := I) (M := M) g (show (0 : ℝ) ≤ (4 : ℝ) by norm_num) ρ
        w v) =
      radialCLM (I := I) (M := M) g (show (0 : ℝ) ≤ (3 : ℝ) by norm_num) ρ
        w u := by
    have h := DFunLike.congr_fun
      (radialCLM_incl (I := I) (M := M) g
        (show (0 : ℝ) ≤ (3 : ℝ) by norm_num)
        (show (0 : ℝ) ≤ (4 : ℝ) by norm_num)
        (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) ρ w) v
    simpa only [ContinuousLinearMap.comp_apply, hudef] using h
  have hrad3 : radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ (3 : ℝ) by norm_num) ρ w u =
      lowRadialH3 (I := I) (M := M) g ρ u := by
    rw [← hwu]
    exact radialCLM_h3 (I := I) (M := M) g hρ u
  have hradlo : tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
      (lowRadialH3 (I := I) (M := M) g ρ u) =
      lowRadialHs (I := I) (M := M) g ρ
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u) :=
    lowRadialH3_incl (I := I) (M := M) g hρ u
  have hA2 : tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)
      (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal w
        (radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ (4 : ℝ) by norm_num) ρ w v)) =
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)
        (lowRadialH3 (I := I) (M := M) g ρ u) := by
    have h := DFunLike.congr_fun (hA2sq w)
      (radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ (4 : ℝ) by norm_num) ρ w v)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, hrad4, hrad3, hwu]
  have hA1 : tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)
      (FHi u (lowRadialH3 (I := I) (M := M) g ρ u)) =
      FLo u
        (lowRadialHs (I := I) (M := M) g ρ
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)) := by
    have h := DFunLike.congr_fun (hFComm u)
      (lowRadialH3 (I := I) (M := M) g ρ u)
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, hradlo]
  rw [show lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g hρ.le hδ0 hδ_le hreal FLo u =
      lowerScaleForce (I := I) (M := M) g +
        lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)
          (lowRadialH3 (I := I) (M := M) g ρ u) +
        FLo u
          (lowRadialHs (I := I) (M := M) g ρ
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)) from rfl,
    show liftHiN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal FHi v =
      staticForce (I := I) (M := M) g g (2 : ℝ) +
        lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal w
          (radialCLM (I := I) (M := M) g
            (show (0 : ℝ) ≤ (4 : ℝ) by norm_num) ρ w v) +
        FHi u (lowRadialH3 (I := I) (M := M) g ρ u) from rfl,
    map_add, map_add, hstat, hA2, hA1]

theorem deTurck_remainder_lower_scale_eq_included_higher_order_forcing
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {R ρ δ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hreal' : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ hreal))
    (hA2cont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g₀ 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g₀ 2 (2 : ℝ) S) =
        (combinedLowerScaleActionCoefficients (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder
          (I := I) (M := M))
    (FHi : TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ)))
    (FLo : TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g₀ 0 2 (1 : ℝ)))
    (hFLo : Continuous FLo)
    (hFcore : ∀ S : SmoothCcTensor g₀ 0 2,
      FLo (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g₀ hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (firstOrderCoreActionCoefficients (I := I) (M := M)
            g₀ hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (hA2sq : ∀ w : TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' w) =
        (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' w).comp
          (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show (3 : ℝ) ≤ (4 : ℝ) by norm_num)))
    (hFComm : ∀ x : TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp
          (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)))
    (w : lowerState (I := I) (M := M) g₀ 1 R)
    (v : TensorHs (I := I) (M := M) g₀ 0 2 (4 : ℝ))
    (hv : tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) v =
      tensorHsCongr (I := I) (M := M) g₀ 0 2
        (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) w.1) :
    tensorHsCongr (I := I) (M := M) g₀ 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal w) =
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)
        (liftHiN (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' FHi v) := by
  rw [hiN_incl (I := I) (M := M) g₀ hρ hδ0 hδ_le hreal' FHi FLo
      hA2sq hFComm v, hv]
  exact deTurckRemainderOnLowerState_affine (I := I) (M := M) hDim g₀ hR hρ hRρ hδ0 hδ_le hδ
    hreal hreal' hNcont hcore hA2cont hA2core FLo hFLo hFcore w

theorem force_hi_id
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {R ρ δ T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hreal' : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ hreal))
    (hA2cont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g₀ 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g₀ 2 (2 : ℝ) S) =
        (combinedLowerScaleActionCoefficients (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder
          (I := I) (M := M))
    (FHi : TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ)))
    (FLo : TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g₀ 0 2 (1 : ℝ)))
    (hFLo : Continuous FLo)
    (hFcore : ∀ S : SmoothCcTensor g₀ 0 2,
      FLo (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g₀ hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (firstOrderCoreActionCoefficients (I := I) (M := M)
            g₀ hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (hA2sq : ∀ w : TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' w) =
        (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' w).comp
          (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show (3 : ℝ) ≤ (4 : ℝ) by norm_num)))
    (hFComm : ∀ x : TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp
          (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)))
    (state : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (hi : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 (4 : ℝ))
    (fHi : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ)) T)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hpin : ∀ᵐ t ∂timeMeasure T,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (3 : ℝ) ≤ (4 : ℝ) by norm_num) (hi t) =
        tensorHsCongr (I := I) (M := M) g₀ 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) (state t).1)
    (hincl : ∀ᵐ t ∂timeMeasure T,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num) (fHi t) = fLo t)
    (hforce : fLo =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal (state t)) :
    (fun t => fHi t) =ᵐ[timeMeasure T]
      fun t => liftHiN (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' FHi
        (hi t) := by
  filter_upwards [included_high_order_forcing_eq_deTurck_remainder_ae (I := I) (M := M) g₀ g₀ hR hδ hreal
    (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num) state fHi fLo hincl hforce,
    hpin] with t ht hp
  have hcongr := congrArg
    (fun z => tensorHsCongr (I := I) (M := M) g₀ 0 2
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) z) ht
  rw [tensorHsCongr_incl (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
      (show (2 : ℝ) = (2 : ℝ) from rfl)
      (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num)
      (show (1 : ℝ) ≤ (2 : ℝ) by norm_num) (fHi t),
    tensorHsCongr_refl,
    deTurck_remainder_lower_scale_eq_included_higher_order_forcing (I := I) (M := M) hDim g₀ hR hρ hRρ hδ0 hδ_le hδ
      hreal hreal' hNcont hcore hA2cont hA2core FHi FLo hFLo hFcore
      hA2sq hFComm (state t) (hi t) hp] at hcongr
  exact tensorHsInclusion_injective (I := I) (M := M) (g := g₀)
    (r := 0) (s := 2) (show (1 : ℝ) ≤ (2 : ℝ) by norm_num) hcongr

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Forcing/HighRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/SecondOrderExistence.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic (lowerState zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (ccTensorToHs ccToHsLin ccToHsLin_apply ccToHsLin_dense smoothCcToTensorHs
    tensorResolventL2_isCompactOperator)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def HasCompatibleSecondOrderSolution
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
    (Rcap : ℝ) : Prop :=
  ∃ (FHi : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
        (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
          TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)))
    (C2Hi : NNReal)
    (hA2Hi : AEStronglyMeasurable
      (lowAffineSecondOrderActionHigh (I := I) (M := M) g
        hρ.le hδ0 hδ_le hreal' hT f) (timeMeasure T))
    (hC2Hi : ∀ᵐ t ∂timeMeasure T,
      ‖lowAffineSecondOrderActionHigh (I := I) (M := M) g
        hρ.le hδ0 hδ_le hreal' hT f t‖ ≤ (C2Hi : ℝ))
    (hA1Hi : MemLp
      (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) 2
        (timeMeasure T))
    (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (2 : ℝ) T)
    (fHi : timeL2 (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) T)
    (u : CrossScaleField (I := I) (M := M) g 0 2 (2 : ℝ) T)
    (FLo : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)))
    (R : ℝ) (hR : 0 < R)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ),
    u.lowRegularity = uHi ∧
      u.highRegularity =
        maximalRegularityDuhamelSolutionField (I := I) (M := M) (2 : ℝ) hT 0 fHi ∧
      fHi =
        nonautL2Map (I := I) (M := M) hT hT1
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (lowAffineSecondOrderActionHigh (I := I) (M := M) g
              hρ.le hδ0 hδ_le hreal' hT f) hA2Hi C2Hi hC2Hi
            (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)
            hA1Hi fHi +
          liftForceHi (I := I) (M := M) g g T ∧
      timeH1.trace0 _ T u.lowRegularity =
        (0 : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) ∧
      timeH1.timeDeriv _ T u.lowRegularity =
        timeScaleLaplacian (I := I) (M := M) (2 : ℝ) u.highRegularity + fHi ∧
      timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num) fHi = f ∧
      (∀ᵐ t ∂timeMeasure T,
        tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) ≤ (2 : ℝ) by norm_num) (fHi t) = f t) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) ≤ (2 : ℝ) by norm_num) (u.lowRegularity.toFun t) =
          (maximalRegularityDuhamelMap (I := I) (M := M)
            (1 : ℝ) hT 0 f).toFun t) ∧
      u.repr 0 =
        (0 : TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1)) ∧
      ContinuousOn (fun t => ‖u.repr t‖ ^ 2) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (2 : ℝ) + 1 by norm_num) (u.repr t) =
          u.lowRegularity.toFun t) ∧
      ((fun t =>
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 1 by norm_num) (u.repr t)) =ᵐ[
            timeMeasure T]
        fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT 0 f t) ∧
      ((fun t => fHi t) =ᵐ[timeMeasure T]
        fun t => liftHiN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' FHi
          (tensorHsCongr (I := I) (M := M) g 0 2
            (show (2 : ℝ) + 2 = (4 : ℝ) by norm_num) (u.highRegularity t))) ∧
      R ≤ ρ ∧
      Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g g hR
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hreal) ∧
      Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g g
        (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hreal) ∧
      Continuous (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal') ∧
      (∀ S : SmoothCcTensor g 0 2,
        lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
            (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
          (combinedLowerScaleActionCoefficients (I := I) (M := M) g
            hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder (I := I) (M := M)) ∧
      Continuous (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal') ∧
      Continuous FHi ∧
      Continuous FLo ∧
      (∀ S : SmoothCcTensor g 0 2,
        FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
          (radialLowerScaleActionCoefficients (I := I) (M := M)
              g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
            (firstOrderCoreActionCoefficients (I := I) (M := M)
              g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M)) ∧
      (∀ v : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ),
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
            (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v) =
          (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v).comp
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show (3 : ℝ) ≤ 4 by norm_num))) ∧
      (∀ x : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
          (FLo x).comp
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show (2 : ℝ) ≤ (3 : ℝ) by norm_num))) ∧
      (∀ᵐ t ∂timeMeasure T, ‖u.lowRegularity.toFun t‖ ≤ R) ∧
      R ≤ Rcap

theorem hasCompatibleSecondOrderSolution_of_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {R ρ δ T B2 B2Hi Z L c Rcap : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal))
    (hcoreN : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g g hδ hreal))
    (hA2cont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (combinedLowerScaleActionCoefficients (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder (I := I) (M := M))
    (hB2 : 0 ≤ B2)
    (hA2bd : ∀ v : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ),
      ‖lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v‖ ≤ B2)
    (hA2Hicont : Continuous
      (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'))
    (hB2Hi : 0 ≤ B2Hi)
    (hA2Hibd : ∀ v : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ),
      ‖lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v‖ ≤ B2Hi)
    (hA2sq : ∀ v : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v) =
        (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (3 : ℝ) ≤ 4 by norm_num)))
    (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (FHi : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)))
    (FLo : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
        TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)))
    (hFHi : Continuous FHi) (hFLo : Continuous FLo)
    (hFLoCore : ∀ S : SmoothCcTensor g 0 2,
      FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (firstOrderCoreActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (hFHiBd : ∀ x : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
      ‖FHi x‖ ≤ Z + L * ‖x‖)
    (hFLoBd : ∀ x : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
      ‖FLo x‖ ≤ Z + L * ‖x‖)
    (hFComm : ∀ x : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      stateField (I := I) (M := M) g hT f t ∈
        lowerState (I := I) (M := M) g 1 R)
    (hforce : f =ᵐ[timeMeasure T] fun t =>
      tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal
          (aeSetLift
            (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t)))
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hB2c : B2 ≤ c) (hB2Hic : B2Hi ≤ c)
    (hmargin : 6 * (2 * L * ‖f‖) ≤ (1 - c) / 2)
    (hTle : T ≤ affineLiftTimeHorizon c Z) (hRcap : R ≤ Rcap) :
    HasCompatibleSecondOrderSolution (I := I) (M := M) g hρ hδ0 hδ_le hreal' hT hT1 f Rcap := by
  obtain ⟨C2, hA2, hC2, hA1, hA1Hi, hC2eq, hA1norm, hA1HiNorm,
      hA1compat, heq⟩ :=
    exists_affine_forcing_operator_with_bounds (I := I) (M := M) hDim g hR hρ hRρ hδ0 hδ_le hδ
      hreal hreal' hNcont hcoreN hA2cont hA2core hB2 hA2bd hZ hL
      FHi FLo hFHi hFLo hFLoCore hFHiBd hFLoBd hFComm hT hT1 f hball hforce
  have hduh : L * ‖duhamelH3 (I := I) (M := M) g hT f‖ ≤ 2 * L * ‖f‖ := by
    have h1 := mul_le_mul_of_nonneg_left
      (norm_duhamelH3_le (I := I) (M := M) g hT f) hL
    have h2 : (0 : ℝ) ≤ (1 - T) * (L * ‖f‖) :=
      mul_nonneg (by linarith) (mul_nonneg hL (norm_nonneg f))
    nlinarith
  obtain ⟨C2Hi, hC2Hieq, hA2Hi, hC2Hi⟩ :=
    lowAffineSecondOrderActionHigh_measurable_and_bounded (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
      hA2Hicont hB2Hi hA2Hibd hT f
  have hnormHi : ‖hA1Hi.toLp
      (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)‖ ≤
      2 * L * ‖f‖ + Real.sqrt T * Z := by linarith
  have hnormLo : ‖hA1.toLp
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f)‖ ≤
      2 * L * ‖f‖ + Real.sqrt T * Z := by linarith
  have hmarginHi :
      (C2Hi : ℝ) * (1 + T) + 2 * Real.sqrt (1 + T) *
          ‖hA1Hi.toLp (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)‖ ≤
        1 - (1 - c) / 4 :=
    lift_aff_margin (A := 2 * L * ‖f‖) (Z := Z)
      hc0 hc1 hZ hmargin hT hTle
      (show (C2Hi : ℝ) ≤ c from hC2Hieq.trans_le hB2Hic)
      (norm_nonneg _) hnormHi
  have hsmallHi :
      (C2Hi : ℝ) * (1 + T) + 2 * Real.sqrt (1 + T) *
          ‖hA1Hi.toLp (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)‖ < 1 := by
    linarith only [hmarginHi, hc1]
  have hmarginLo : 6 * (2 * L * ‖f‖) < 1 - c := by linarith only [hmargin, hc1]
  have hsmallLo :=
    lift_small_aff
      (Y := TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1) →L[ℝ]
        TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))
      (A1 := lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) hA1
      (show (C2 : ℝ) ≤ c from hC2eq.trans_le hB2c)
      hc0 hc1 hZ hmarginLo hT hTle hnormLo
  obtain ⟨uHi, fHi, u, hpacket⟩ :=
    exists_compatible_cross_scale_field_realization (I := I) (M := M) (g := g)
      (aLo := (1 : ℝ)) (aHi := (2 : ℝ)) (T := T)
      (show (1 : ℝ) = (2 : ℝ) - 1 by norm_num)
      (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)
      (show (1 : ℝ) + 1 ≤ (2 : ℝ) + 1 by norm_num)
      (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 2 by norm_num)
      (show (2 : ℝ) ≤ (2 : ℝ) + 1 by norm_num)
      (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 1 by norm_num)
      hT hT1
      (lowAffineSecondOrderActionHigh (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' hT f)
      hA2Hi C2Hi hC2Hi
      (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) hA1Hi
      (liftForceHi (I := I) (M := M) g g T) hsmallHi
      (lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' hT f)
      hA2 C2 hC2
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) hA1
      (liftForceLo (I := I) (M := M) g g T) hsmallLo
      (Filter.Eventually.of_forall fun t =>
        lowAffineSecondOrderAction_compatible (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' hA2sq
          hT f t)
      hA1compat (lift_force_incl (I := I) (M := M) g g T) f heq
  obtain ⟨hlo, hhi, hfHieq, htr, hpde, hL2incl, hincl, hlopin, hrepr0,
    hreprcont, hreprpin, hreprae⟩ := hpacket
  have hctrans : ∀ {a b c : ℝ} (hab : a = b) (hbc : b = c)
      (x : TensorHs (I := I) (M := M) g 0 2 a),
      tensorHsCongr (I := I) (M := M) g 0 2 hbc
          (tensorHsCongr (I := I) (M := M) g 0 2 hab x) =
        tensorHsCongr (I := I) (M := M) g 0 2 (hab.trans hbc) x := by
    intro a b c hab hbc x
    cases hab
    cases hbc
    rfl
  have hstate := aeSetLift_coe_ae
    (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
    (stateField (I := I) (M := M) g hT f) hball
  have hsf : ∀ᵐ t ∂timeMeasure T,
      (stateField (I := I) (M := M) g hT f) t =
        tensorHsCongr (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT 0 f t) := by
    filter_upwards [(tensorHsCongrL (I := I) (M := M) g 0 2
      (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f)] with t ht
    simpa only [stateField, tensorHsCongrL_apply] using ht
  have hballU : ∀ᵐ t ∂timeMeasure T, ‖u.lowRegularity.toFun t‖ ≤ R := by
    filter_upwards [hreprae, hsf, hball,
      ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := T))]
      with t hrae hsfa hbl htmem
    have hmem : ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by norm_num)
        (stateField (I := I) (M := M) g hT f t)‖ ≤ R := hbl
    calc ‖u.lowRegularity.toFun t‖
        = ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (2 : ℝ) + 1 by norm_num) (u.repr t)‖ := by
          rw [hreprpin t htmem]
      _ = ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (1 : ℝ) + 2 by norm_num)
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 1 by norm_num) (u.repr t))‖ := by
          rw [tensorHsInclusion_trans_apply (I := I) (M := M) (g := g)
            (r := 0) (s := 2) (show (2 : ℝ) ≤ (1 : ℝ) + 2 by norm_num)
            (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 1 by norm_num)]
      _ = ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (1 : ℝ) + 2 by norm_num)
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT 0 f t)‖ := by
          rw [hrae]
      _ = ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by norm_num)
            (tensorHsCongr (I := I) (M := M) g 0 2
              (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                (1 : ℝ) hT 0 f t))‖ :=
          (norm_incl_congr (I := I) (M := M) g
            (show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num)
            (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)
            (show (2 : ℝ) ≤ (1 : ℝ) + 2 by norm_num)
            (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by norm_num) _).symm
      _ = ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by norm_num)
            (stateField (I := I) (M := M) g hT f t)‖ := by rw [hsfa]
      _ ≤ R := hmem
  refine ⟨FHi, C2Hi, hA2Hi, hC2Hi, hA1Hi, uHi, fHi, u, FLo, R, hR, hreal,
    hlo, hhi, hfHieq, htr, hpde, hL2incl, hincl, hlopin, hrepr0, hreprcont,
    hreprpin, hreprae, ?_, hRρ, hNcont, hcoreN, hA2cont, hA2core, hA2Hicont,
    hFHi, hFLo, hFLoCore, hA2sq, hFComm, hballU, hRcap⟩
  have hpin : ∀ᵐ t ∂timeMeasure T,
      tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (3 : ℝ) ≤ (4 : ℝ) by norm_num)
          (tensorHsCongr (I := I) (M := M) g 0 2
            (show (2 : ℝ) + 2 = (4 : ℝ) by norm_num) (u.highRegularity t)) =
        tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
          ((aeSetLift (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t).1) := by
    filter_upwards [u.link, hreprae, hstate, hsf,
      ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := T))]
      with t hlink hrae hst hsfa htmem
    have h3 : tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (2 : ℝ) + 1 ≤ (2 : ℝ) + 2 by norm_num) (u.highRegularity t) =
        u.repr t := by
      apply tensorHsInclusion_injective (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (2 : ℝ) ≤ (2 : ℝ) + 1 by norm_num)
      rw [← tensorHsInclusion_trans_apply (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (2 : ℝ) ≤ (2 : ℝ) + 1 by norm_num)
        (show (2 : ℝ) + 1 ≤ (2 : ℝ) + 2 by norm_num), hlink]
      exact (hreprpin t htmem).symm
    have hRHS : tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
          ((aeSetLift (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t).1) =
        tensorHsCongr (I := I) (M := M) g 0 2
          (show (2 : ℝ) + 1 = (3 : ℝ) by norm_num) (u.repr t) := by
      rw [hst, hsfa, hctrans, ← hrae,
        tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num)
          (show (2 : ℝ) + 1 = (3 : ℝ) by norm_num)
          (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 1 by norm_num)
          (show (3 : ℝ) ≤ (3 : ℝ) from le_rfl) (u.repr t)]
      exact tensorHsInclusion_refl_apply (I := I) (M := M) (g := g)
        (r := 0) (s := 2)
        (tensorHsCongr (I := I) (M := M) g 0 2
          (show (2 : ℝ) + 1 = (3 : ℝ) by norm_num) (u.repr t))
    rw [← tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (2 : ℝ) + 1 = (3 : ℝ) by norm_num)
        (show (2 : ℝ) + 2 = (4 : ℝ) by norm_num)
        (show (2 : ℝ) + 1 ≤ (2 : ℝ) + 2 by norm_num)
        (show (3 : ℝ) ≤ (4 : ℝ) by norm_num),
      h3, hRHS]
  filter_upwards [hincl, hforce, hpin] with t h1 h2 h3
  apply tensorHsInclusion_injective (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)
  rw [h1, h2]
  exact deTurck_remainder_lower_scale_eq_included_higher_order_forcing (I := I) (M := M) hDim g hR hρ hRρ hδ0 hδ_le hδ
    hreal hreal' hNcont hcoreN hA2cont hA2core FHi FLo hFLo hFLoCore
    hA2sq hFComm _ _ h3

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem congrLp_self (g : SmoothRiemannianMetric I M) {a T : ℝ}
    (h : a = a) (u : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    (tensorHsCongrL (I := I) (M := M) g 0 2 h).compLpL 2 (timeMeasure T) u =
      u := by
  have hrfl : h = rfl := rfl
  rw [hrfl]
  apply MeasureTheory.Lp.ext
  filter_upwards [(tensorHsCongrL (I := I) (M := M) g 0 2
    (rfl : a = a)).coeFn_compLpL (p := 2) (μ := timeMeasure T) u] with t ht
  rw [ht, tensorHsCongrL_refl, ContinuousLinearMap.id_apply]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem duhamel_congr (g : SmoothRiemannianMetric I M) {a b : ℝ}
    (h : a = b) {T : ℝ} (hT : 0 < T)
    (u : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    (tensorHsCongrL (I := I) (M := M) g 0 2
          (show b + 2 = a + 2 by rw [h])).compLpL 2 (timeMeasure T)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) b hT
          (0 : TensorHs (I := I) (M := M) g 0 2 (b + 2))
          ((tensorHsCongrL (I := I) (M := M) g 0 2 h).compLpL
            2 (timeMeasure T) u)) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2)) u := by
  cases h
  rw [congrLp_self, congrLp_self]

private theorem a2Lo_congr (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {A B : LowerScaleActionCoefficients g}
    (h : A.secondOrderCoefficient = B.secondOrderCoefficient) :
    A.secondOrderActionThirdToFirstOrder (I := I) (M := M) = B.secondOrderActionThirdToFirstOrder (I := I) (M := M) := by
  have ha2 : ∀ W : SmoothCcTensor g 0 2,
      A.secondOrderAction (I := I) (M := M) W = B.secondOrderAction (I := I) (M := M) W := by
    intro W
    rw [LowerScaleActionCoefficients.secondOrderAction, LowerScaleActionCoefficients.secondOrderAction, h]
  refine ContinuousLinearMap.ext fun v => ?_
  refine (ccToHsLin_dense (I := I) (M := M) g 2
    (by norm_num : (0 : ℝ) ≤ (3 : ℝ))).induction_on v
      (isClosed_eq (A.secondOrderActionThirdToFirstOrder (I := I) (M := M)).continuous
        (B.secondOrderActionThirdToFirstOrder (I := I) (M := M)).continuous) ?_
  intro W
  rw [ccToHsLin_apply, secondOrderActionThirdToFirstOrder_ccTensorToHs (I := I) (M := M) hDim g A W,
    secondOrderActionThirdToFirstOrder_ccTensorToHs (I := I) (M := M) hDim g B W, ha2 W]

theorem exists_compatible_second_order_solution_with_contraction
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {Rcap : ℝ} (hRcap : 0 < Rcap)
    {thr : ℝ} (hthr : 0 < thr) (hthr3 : thr ≤ 1 / 3) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ)
      (hreal' : ∀ S : SmoothCcTensor g 0 2,
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g S) thr)
      (B2 : ℝ), 0 ≤ B2 ∧ B2 < 1 ∧
      ∀ {c : ℝ}, B2 ≤ c → c < 1 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ {T : ℝ} (hT : 0 < T) (_ : T ≤ T₀) (hT1 : T ≤ 1),
            ∃ (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
              (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
              (Ctop B0 B1 D ρout P : ℝ),
              HasCompatibleSecondOrderSolution (I := I) (M := M) g hρ hthr.le hthr3 hreal' hT hT1 f
                  Rcap ∧
                (∀ᵐ t ∂timeMeasure T, f t =
                  tensorHsCongr (I := I) (M := M) g 0 2
                    (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (fLo t)) ∧
                IsLowRegularitySolutionAt (I := I) (M := M) (δ := thr) (Ctop := Ctop)
                  (B0 := B0) (B1 := B1) (D := D) (ρ := ρout) (P := P)
                  g hT hT1 fLo Rcap := by
  classical
  have hδ0 : 0 ≤ thr := hthr.le
  have hδ_le : thr ≤ 1 / 3 := hthr3
  have hδ : thr < 1 := lt_of_le_of_lt hthr3 (by norm_num)
  obtain ⟨ρA, hρA, hpack⟩ := exists_first_order_continuous_operator_extensions (I := I) (M := M) hDim g
  obtain ⟨Pr, hPr, hrealPr⟩ := realize_at_delta (I := I) (M := M) hDim g hthr
  obtain ⟨ρN, CtopN, B0N, B1N, hρN, -, -, -, houterN⟩ :=
    deTurckRemainderOnLowerState_outer_bound (I := I) (M := M) hDim g g hδ0 hδ
  have hcap : 0 < min ρA Pr := lt_min hρA hPr
  have hrealcap : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ min ρA Pr →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) thr := by
    intro S hS
    refine hrealPr S ?_
    rw [norm_smoothCc_congr (I := I) (M := M) g
      (show ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) by norm_num) S,
      smoothCcToTensorHs_eq_ccToHs]
    exact hS.trans (min_le_right _ _)
  obtain ⟨ρL, CL, hρL, hρL_le, hlip⟩ :=
    radialSecondOrderAction_lipschitz (I := I) (M := M) hDim g hcap hδ0 hδ_le hrealcap
  have hrealL : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρL →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) thr :=
    fun S hS => hrealcap S (hS.trans hρL_le)
  obtain ⟨ρ, C, hρ, hρ_le, hC, hCρ, hA2small⟩ :=
    lowerScaleSecondOrderAction_norm_lt_one (I := I) (M := M) hDim g hρL hδ0 hδ_le hrealL
  have hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) thr :=
    fun S hS => hrealL S (hS.trans hρ_le)
  obtain ⟨hA2Hicont, hA2cont, hA2Hibd, hA2bd, hA2sq⟩ := hA2small hρ.le hreal'
  obtain ⟨-, -, -, hcoreLo, -⟩ := hlip (r := ρ) hρ.le hρ_le
  have hA2core : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (combinedLowerScaleActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder
          (I := I) (M := M) := by
    intro S
    refine (hcoreLo S).trans (a2Lo_congr (I := I) (M := M) hDim g ?_)
    rfl
  obtain ⟨Z, L, hZ, hL, FHi, FLo, hFHi, hFLo, -, hFLoCore,
      hFHiBd, hFLoBd, hFComm⟩ :=
    hpack hρ (hρ_le.trans (hρL_le.trans (min_le_left _ _)))
      hδ0 hδ_le hreal'
  refine ⟨ρ, hρ, hreal', C * ρ, mul_nonneg hC hρ.le, hCρ, ?_⟩
  intro c hB2c hc1
  have hc0 : 0 ≤ c := (mul_nonneg hC hρ.le).trans hB2c
  have h1c : (0 : ℝ) < 1 - c := by linarith
  have hL1 : (0 : ℝ) < 6 * (L + 1) := by linarith
  set P : ℝ :=
    min (min (min ρ ρN) ((1 - c) / (6 * (L + 1)))) Rcap with hPdef
  have hPle0 : P ≤ min (min ρ ρN) ((1 - c) / (6 * (L + 1))) := min_le_left _ _
  have hPle1 : P ≤ min ρ ρN := hPle0.trans (min_le_left _ _)
  have hPρ : P ≤ ρ := hPle1.trans (min_le_left _ _)
  have hPN : P ≤ ρN := hPle1.trans (min_le_right _ _)
  have hPc : P ≤ (1 - c) / (6 * (L + 1)) := hPle0.trans (min_le_right _ _)
  have hPcap : P ≤ Rcap := min_le_right _ _
  have hPpos : 0 < P :=
    lt_min (lt_min (lt_min hρ hρN) (div_pos h1c hL1)) hRcap
  have hrealP := realizeOfLE (I := I) (M := M) g
    (show P ≤ Pr from
      hPρ.trans (hρ_le.trans (hρL_le.trans (min_le_right _ _)))) hrealPr
  obtain ⟨Ctop, B0, B1, D, ρout, hCtop, hB1, hρout, hB0, hcont, htame,
      hzero⟩ :=
    exists_lowRegularity_remainder_bounds (I := I) (M := M) hDim g g hδ0 hδ hPpos hrealP
  have hD : 0 ≤ D := (norm_nonneg _).trans hzero
  have hR : 0 < lowRegularityStateRadius Ctop B1 ρout P :=
    lowRegularityStateRadius_pos hCtop hB1 hρout hPpos
  have hRP : lowRegularityStateRadius Ctop B1 ρout P ≤ P :=
    lowRegularityStateRadius_le_P hPpos.le
  have hrealR := lowRegularityMetricRealization (I := I) (M := M) g
    (Ctop := Ctop) (B1 := B1) (ρ := ρout) hPpos.le hrealP
  obtain ⟨-, hcoreN, -⟩ := houterN hR.le (hRP.trans hPN) hR le_rfl hrealR
  refine ⟨min (lowRegularityTimeHorizon Ctop B0 B1 D ρout P) (affineLiftTimeHorizon c Z),
    lt_min (lowRegularityTimeHorizon_pos hCtop hB0 hB1 hD hρout hPpos)
      (affineLiftTimeHorizon_pos hc0 hc1 hZ), ?_⟩
  intro T hT hTT₀ hT1
  obtain ⟨-, gforce, -, hball, hforce, -, -, hgf⟩ :=
    exists_lowRegularity_solution_of_remainder_bounds (I := I) (M := M) g g hδ hCtop hB0 hB1 hρout
      hPpos hrealP hcont htame hzero hT
      (hTT₀.trans (min_le_left _ _))
  set f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T :=
    (tensorHsCongrL (I := I) (M := M) g 0 2
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).compLpL 2 (timeMeasure T)
      gforce with hfdef
  have hstate : stateField (I := I) (M := M) g hT f =
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g 0 2 (((1 : ℕ) : ℝ) + 2)) gforce := by
    rw [hfdef]
    exact duhamel_congr (I := I) (M := M) g
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) hT gforce
  have hfae : ∀ᵐ t ∂timeMeasure T,
      f t = tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (gforce t) := by
    rw [hfdef]
    exact (tensorHsCongrL (I := I) (M := M) g 0 2
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) gforce
  have hball' : ∀ᵐ t ∂timeMeasure T,
      stateField (I := I) (M := M) g hT f t ∈
        lowerState (I := I) (M := M) g 1
          (lowRegularityStateRadius Ctop B1 ρout P) := by
    rw [hstate]
    exact hball
  have hforce' : f =ᵐ[timeMeasure T] fun t =>
      tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hrealR
          (aeSetLift
            (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t)) := by
    rw [hstate]
    filter_upwards [hfae, hforce] with t h1 h2
    rw [h1, h2]
    rfl
  have hfnorm : ‖f‖ = ‖gforce‖ := by
    rw [hfdef]
    exact norm_congrLp (I := I) (M := M) g
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) gforce
  have hfP : ‖f‖ ≤ P / 4 := by
    rw [hfnorm]
    refine hgf.trans ?_
    linarith
  have hkey : P * (6 * (L + 1)) ≤ 1 - c := by
    rw [← le_div_iff₀ hL1]
    exact hPc
  have hmargin : 6 * (2 * L * ‖f‖) ≤ (1 - c) / 2 := by
    have h1 : 12 * L * ‖f‖ ≤ 12 * L * (P / 4) :=
      mul_le_mul_of_nonneg_left hfP (by linarith : (0 : ℝ) ≤ 12 * L)
    linarith only [h1, hkey, hPpos]
  refine ⟨f, gforce, Ctop, B0, B1, D, ρout, P,
    hasCompatibleSecondOrderSolution_of_bounds (I := I) (M := M) hDim g hR hρ (hRP.trans hPρ)
      hδ0 hδ_le hδ hrealR hreal' hcont hcoreN hA2cont hA2core
      (mul_nonneg hC hρ.le) hA2bd hA2Hicont (mul_nonneg hC hρ.le) hA2Hibd hA2sq
      hZ hL FHi FLo hFHi hFLo hFLoCore hFHiBd hFLoBd hFComm
      hT hT1 f hball' hforce' hc0 hc1 hB2c hB2c hmargin
      (hTT₀.trans (min_le_right _ _)) (hRP.trans hPcap),
    hfae, ?_⟩
  exact isLowRegularitySolutionAt_of_remainder_bounds (I := I) (M := M) g hδ hCtop hB0 hB1 hρout hPpos
    hrealP hδ0 hδ_le hcoreN hcont htame hzero hT
    (hTT₀.trans (min_le_left _ _)) hT1 gforce hgf hforce (hRP.trans hPcap)

theorem exists_compatible_second_order_solution_at_threshold
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {Rcap : ℝ} (hRcap : 0 < Rcap)
    {thr : ℝ} (hthr : 0 < thr) (hthr3 : thr ≤ 1 / 3) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ)
      (hreal' : ∀ S : SmoothCcTensor g 0 2,
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g S) thr)
      (B2 : ℝ), 0 ≤ B2 ∧
      ∀ {c : ℝ}, B2 ≤ c → c < 1 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ {T : ℝ} (hT : 0 < T) (_ : T ≤ T₀) (hT1 : T ≤ 1),
            ∃ (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
              (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
              (Ctop B0 B1 D ρout P : ℝ),
              HasCompatibleSecondOrderSolution (I := I) (M := M) g hρ hthr.le hthr3 hreal' hT hT1 f
                  Rcap ∧
                (∀ᵐ t ∂timeMeasure T, f t =
                  tensorHsCongr (I := I) (M := M) g 0 2
                    (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (fLo t)) ∧
                IsLowRegularitySolutionAt (I := I) (M := M) (δ := thr) (Ctop := Ctop)
                  (B0 := B0) (B1 := B1) (D := D) (ρ := ρout) (P := P)
                  g hT hT1 fLo Rcap := by
  obtain ⟨ρ, hρ, hreal', B2, hB2, -, hsolve⟩ :=
    exists_compatible_second_order_solution_with_contraction (I := I) (M := M) hDim g hRcap hthr hthr3
  exact ⟨ρ, hρ, hreal', B2, hB2, hsolve⟩

theorem exists_compatible_second_order_solution
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {Rcap : ℝ} (hRcap : 0 < Rcap)
    {thr : ℝ} (hthr : 0 < thr) (hthr3 : thr ≤ 1 / 3) :
    ∃ (ρ δ : ℝ) (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
      (hreal' : ∀ S : SmoothCcTensor g 0 2,
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g S) δ)
      (B2 : ℝ), 0 ≤ B2 ∧
      ∀ {c : ℝ}, B2 ≤ c → c < 1 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ {T : ℝ} (hT : 0 < T) (_ : T ≤ T₀) (hT1 : T ≤ 1),
            ∃ (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
              (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T),
              HasCompatibleSecondOrderSolution (I := I) (M := M) g hρ hδ0 hδ_le hreal' hT hT1 f
                  Rcap ∧
                (∀ᵐ t ∂timeMeasure T, f t =
                  tensorHsCongr (I := I) (M := M) g 0 2
                    (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (fLo t)) ∧
                IsLowRegularitySolution (I := I) (M := M) g hT fLo := by
  obtain ⟨ρ, hρ, hreal', B2, hB2, hsolve⟩ :=
    exists_compatible_second_order_solution_at_threshold (I := I) (M := M) hDim g hRcap hthr hthr3
  refine ⟨ρ, thr, hρ, hthr.le, hthr3, hreal', B2, hB2, ?_⟩
  intro c hB2c hc1
  obtain ⟨T₀, hT₀, hpack⟩ := hsolve hB2c hc1
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT hTT₀ hT1
  obtain ⟨f, fLo, Ctop, B0, B1, D, ρout, P, hre, hfae, hlo⟩ :=
    hpack hT hTT₀ hT1
  exact ⟨f, fLo, hre, hfae, hlo.toIsLowRegularitySolution⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/SecondOrderExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/Adapted.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral (ccTensorToHs)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def IsAdaptedLowRegularitySolution (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ) : Prop :=
  IsLowRegularitySolutionAt (I := I) (M := M) (δ := δ) (Ctop := Ctop) (B0 := B0)
      (B1 := B1) (D := D) (ρ := ρ) (P := P) g₀ hT hT1 fLo Rcap ∧
    HasGalerkinEnergyThreeBound (I := I) (M := M) g₀ Ctop₂ Kr2 Kr1 Kcap ∧
    ∃ A B : ℝ, HasEnergyLadderAbsorptionConstants (I := I) (M := M) g₀ A B ∧
      Ctop₂ * Kcap ≤ A ∧ Kr2 + Kr1 ≤ B ∧
      ∃ ε : ℝ, 0 < ε ∧
        A * (δ / (1 - δ) ^ 2) +
          B * lowRegularityStateRadius Ctop B1 ρ P + ε < 1

theorem IsAdaptedLowRegularitySolution.toIsLowRegularitySolutionAt {g₀ : SmoothRiemannianMetric I M}
    {δ Ctop B0 B1 D ρ P T Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ}
    {hT : 0 < T} {hT1 : T ≤ 1}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    IsLowRegularitySolutionAt (I := I) (M := M) (δ := δ) (Ctop := Ctop) (B0 := B0)
      (B1 := B1) (D := D) (ρ := ρ) (P := P) g₀ hT hT1 fLo Rcap :=
  h.1

theorem IsAdaptedLowRegularitySolution.toIsLowRegularitySolution {g₀ : SmoothRiemannianMetric I M}
    {δ Ctop B0 B1 D ρ P T Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ}
    {hT : 0 < T} {hT1 : T ≤ 1}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    IsLowRegularitySolution (I := I) (M := M) g₀ hT fLo :=
  h.toIsLowRegularitySolutionAt.toIsLowRegularitySolution

theorem IsAdaptedLowRegularitySolution.toHasGalerkinEnergyThreeBound {g₀ : SmoothRiemannianMetric I M}
    {δ Ctop B0 B1 D ρ P T Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ}
    {hT : 0 < T} {hT1 : T ≤ 1}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    HasGalerkinEnergyThreeBound (I := I) (M := M) g₀ Ctop₂ Kr2 Kr1 Kcap :=
  h.2.1

theorem IsAdaptedLowRegularitySolution.exists_absorption_constants_and_margin {g₀ : SmoothRiemannianMetric I M}
    {δ Ctop B0 B1 D ρ P T Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ}
    {hT : 0 < T} {hT1 : T ≤ 1}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ A B : ℝ, HasEnergyLadderAbsorptionConstants (I := I) (M := M) g₀ A B ∧
      Ctop₂ * Kcap ≤ A ∧ Kr2 + Kr1 ≤ B ∧
      ∃ ε : ℝ, 0 < ε ∧
        A * (δ / (1 - δ) ^ 2) +
          B * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 :=
  h.2.2

theorem IsAdaptedLowRegularitySolution.absorb {g₀ : SmoothRiemannianMetric I M}
    {δ Ctop B0 B1 D ρ P T Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ}
    {hT : 0 < T} {hT1 : T ≤ 1}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ ε : ℝ, 0 < ε ∧
      Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
          Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
          Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 :=
  by
    obtain ⟨A, B, _hgate, hA, hB, ε, hε, hbudget⟩ := h.exists_absorption_constants_and_margin
    have hR : 0 ≤ lowRegularityStateRadius Ctop B1 ρ P :=
      (lowRegularityStateRadius_pos h.1.top_nonneg h.1.slope_nonneg h.1.outer_pos h.1.realize_pos).le
    have hdom := energyLadder_absorption_coefficient_le hA hB h.1.threshold_nonneg hR
    exact ⟨ε, hε, by linarith only [hdom, hbudget]⟩

theorem exists_absorption_radius_and_margin {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ δ Rcap ε : ℝ,
      0 < δ ∧ δ ≤ 1 / 3 ∧ 0 < Rcap ∧ 0 < ε ∧
      ∀ {R : ℝ}, R ≤ Rcap →
        A * (δ / (1 - δ) ^ 2) + B * R + ε < 1 := by
  let δ : ℝ := 1 / (16 * (A + 1))
  let Rcap : ℝ := 1 / (8 * (B + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ16 : δ ≤ 1 / 16 := by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hA])
  have hδ3 : δ ≤ 1 / 3 := hδ16.trans (by norm_num)
  have hRpos : 0 < Rcap := by
    dsimp [Rcap]
    positivity
  refine ⟨δ, Rcap, 1 / 4, hδpos, hδ3, hRpos, by norm_num, ?_⟩
  intro R hR
  have h1δ : 0 < 1 - δ := by nlinarith
  have hden : 0 < (1 - δ) ^ 2 := pow_pos h1δ 2
  have hsq : (1 / 2 : ℝ) ≤ (1 - δ) ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hrate : δ / (1 - δ) ^ 2 ≤ 2 * δ := by
    rw [div_le_iff₀ hden]
    have hm := mul_le_mul_of_nonneg_left hsq hδpos.le
    nlinarith [hm]
  have hAδ : A * δ ≤ 1 / 16 := by
    have hA1 : A + 1 ≠ 0 := by nlinarith [hA]
    dsimp [δ]
    calc
      A * (1 / (16 * (A + 1))) ≤
          (A + 1) * (1 / (16 * (A + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 16 := by field_simp [hA1]
  have hgate : A * (δ / (1 - δ) ^ 2) ≤ 1 / 8 := by
    calc
      A * (δ / (1 - δ) ^ 2) ≤ A * (2 * δ) :=
        mul_le_mul_of_nonneg_left hrate hA
      _ ≤ 1 / 8 := by nlinarith [hAδ]
  have hBR : B * Rcap ≤ 1 / 8 := by
    have hB1 : B + 1 ≠ 0 := by nlinarith [hB]
    dsimp [Rcap]
    calc
      B * (1 / (8 * (B + 1))) ≤
          (B + 1) * (1 / (8 * (B + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 8 := by field_simp [hB1]
  have hrad : B * R ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hR hB).trans hBR
  nlinarith [hgate, hrad]

theorem exists_lowRegularity_absorption_radius_and_margin {Ctop₂ Kr2 Kr1 Kcap : ℝ}
    (hCtop₂ : 0 ≤ Ctop₂) (hKr2 : 0 ≤ Kr2)
    (hKr1 : 0 ≤ Kr1) (hKcap : 0 ≤ Kcap) :
    ∃ δ Rcap ε : ℝ,
      0 < δ ∧ δ ≤ 1 / 3 ∧ 0 < Rcap ∧ 0 < ε ∧
      ∀ {R : ℝ}, R ≤ Rcap →
        Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
          Kr2 * R + Kr1 * R + ε < 1 := by
  obtain ⟨δ, Rcap, ε, hδ, hδ3, hRcap, hε, hbudget⟩ :=
    exists_absorption_radius_and_margin (A := Ctop₂ * Kcap) (B := Kr2 + Kr1)
      (mul_nonneg hCtop₂ hKcap) (add_nonneg hKr2 hKr1)
  refine ⟨δ, Rcap, ε, hδ, hδ3, hRcap, hε, ?_⟩
  intro R hR
  calc
    Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) + Kr2 * R + Kr1 * R + ε =
        (Ctop₂ * Kcap) * (δ / (1 - δ) ^ 2) + (Kr2 + Kr1) * R + ε := by
          ring
    _ < 1 := hbudget hR

theorem exists_adapted_lowRegularity_solution_parameters_with_contraction_threshold
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {Rmax : ℝ} (hRmax : 0 < Rmax) :
    ∃ (Ctop₂ Kr2 Kr1 Kcap δ Rcap ρ : ℝ)
      (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3)
      (_ : 0 < Rcap) (_ : Rcap ≤ Rmax) (hρ : 0 < ρ)
      (hreal' : ∀ S : SmoothCcTensor g 0 2,
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g S) δ)
      (B2 : ℝ), 0 ≤ B2 ∧ B2 < 1 ∧
      ∀ {c : ℝ}, B2 ≤ c → c < 1 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ {T : ℝ} (hT : 0 < T) (_ : T ≤ T₀) (hT1 : T ≤ 1),
            ∃ (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
              (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
              (Ctop B0 B1 D ρout P : ℝ),
              HasCompatibleSecondOrderSolution (I := I) (M := M) g hρ hδ.le hδ3 hreal' hT hT1 f
                  Rcap ∧
                (∀ᵐ t ∂timeMeasure T, f t =
                  tensorHsCongr (I := I) (M := M) g 0 2
                    (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (fLo t)) ∧
                IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
                  (B0 := B0) (B1 := B1) (D := D) (ρ := ρout) (P := P)
                  g hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap := by
  obtain ⟨A, B, hgate⟩ := exists_energy_ladder_absorption_constants (I := I) (M := M) hDim g
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hord, hA, hB⟩ := hgate.2.2.1
  obtain ⟨δ, Rabs, ε, hδ, hδ3, hRabs, hε, hbudget⟩ :=
    exists_absorption_radius_and_margin hgate.1 hgate.2.1
  let Rcap : ℝ := min Rmax Rabs
  have hRcap : 0 < Rcap := lt_min hRmax hRabs
  have hRcapMax : Rcap ≤ Rmax := min_le_left _ _
  have hRcapAbs : Rcap ≤ Rabs := min_le_right _ _
  obtain ⟨ρ, hρ, hreal', B2, hB2, hB2lt, hsolve⟩ :=
    exists_compatible_second_order_solution_with_contraction (I := I) (M := M) hDim g hRcap hδ hδ3
  refine ⟨Ctop₂, Kr2, Kr1, Kcap, δ, Rcap, ρ, hδ, hδ3, hRcap, hRcapMax,
    hρ, hreal', B2, hB2, hB2lt, ?_⟩
  intro c hB2c hc1
  obtain ⟨T₀, hT₀, hpack⟩ := hsolve hB2c hc1
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT hTT₀ hT1
  obtain ⟨f, fLo, Ctop, B0, B1, D, ρout, P, hre, hfae, hlo⟩ :=
    hpack hT hTT₀ hT1
  refine ⟨f, fLo, Ctop, B0, B1, D, ρout, P, hre, hfae, hlo, hord,
    A, B, hgate, hA, hB, ε, hε, ?_⟩
  exact hbudget (hlo.stateRadius_le.trans hRcapAbs)

theorem exists_adapted_lowRegularity_solution_parameters
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {Rmax : ℝ} (hRmax : 0 < Rmax) :
    ∃ (Ctop₂ Kr2 Kr1 Kcap δ Rcap ρ : ℝ)
      (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3)
      (_ : 0 < Rcap) (_ : Rcap ≤ Rmax) (hρ : 0 < ρ)
      (hreal' : ∀ S : SmoothCcTensor g 0 2,
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g S) δ)
      (B2 : ℝ), 0 ≤ B2 ∧
      ∀ {c : ℝ}, B2 ≤ c → c < 1 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ {T : ℝ} (hT : 0 < T) (_ : T ≤ T₀) (hT1 : T ≤ 1),
            ∃ (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
              (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
              (Ctop B0 B1 D ρout P : ℝ),
              HasCompatibleSecondOrderSolution (I := I) (M := M) g hρ hδ.le hδ3 hreal' hT hT1 f
                  Rcap ∧
                (∀ᵐ t ∂timeMeasure T, f t =
                  tensorHsCongr (I := I) (M := M) g 0 2
                    (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (fLo t)) ∧
                IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
                  (B0 := B0) (B1 := B1) (D := D) (ρ := ρout) (P := P)
                  g hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap := by
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, δ, Rcap, ρ, hδ, hδ3, hRcap, hRcapMax,
      hρ, hreal', B2, hB2, -, hsolve⟩ :=
    exists_adapted_lowRegularity_solution_parameters_with_contraction_threshold (I := I) (M := M) hDim g hRmax
  exact ⟨Ctop₂, Kr2, Kr1, Kcap, δ, Rcap, ρ, hδ, hδ3, hRcap, hRcapMax,
    hρ, hreal', B2, hB2, hsolve⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/Adapted.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/FatouIdentification.lean ======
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
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic
  (lowerState norm_maximalRegularityDuhamelSolutionField_zero_le zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (eigenIdxFinset finiteEigenComboHs finiteEigenComboHs_coeff
    finiteEigenCombo_spectral_normSq galerkinEnergy galerkinEnergy_continuousOn
    galerkinEnergy_nonneg mem_eigenIdxFinset
    smoothCcToTensorHs spatialEigenProj spatialEigenProj_apply tensorResolventL2_isCompactOperator
    timeL2EigenProj)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def galerkinSolutionMode (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (N : ℕ) (t : ℝ) (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2) : ℝ :=
  perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
    (fun u => (timeModeCoeff (I := I) (M := M) (fseq N) i) u) t

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
@[simp] theorem lowRegularityProjMode_zero (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (N : ℕ) (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    galerkinSolutionMode (I := I) (M := M) g₀ fseq N 0 i = 0 :=
  perModeConvolution_zero_left _ _

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem galerkinSolutionMode_continuous (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 ≤ T)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (N : ℕ) (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    ContinuousOn (fun t => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i)
      (Set.Icc (0 : ℝ) T) :=
  continuousOn_perModeConvolution_timeL2 _ _ hT

omit [BoundarylessManifold I M] in
theorem galerkinSolutionMode_finiteEigenCombo (g₀ : SmoothRiemannianMetric I M) {R T : ℝ}
    (hT : 0 < T) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ 1 R →
      TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)}
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (hnem : ⇑(fseq N) =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ 1 N Nfun (u t)) :
    ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N) t =
        finiteEigenComboHs (I := I) (M := M) g₀
          (eigenIdxFinset (I := I) (M := M) g₀ N)
          (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) (((1 : ℕ) : ℝ) + 2) := by
  classical
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  set fld := maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
    (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N) with hfld
  have hfix : timeL2EigenProj (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) T N fld
      = fld := projField_fixed (I := I) (M := M) g₀ 1 hT N (fseq N) u hnem
  have hproj : ⇑(timeL2EigenProj (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) T N fld)
      =ᵐ[timeMeasure T] fun t =>
        spatialEigenProj (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) N (fld t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  have hpt : (fun t => fld t) =ᵐ[timeMeasure T] fun t =>
      spatialEigenProj (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 2) N (fld t) := by
    rw [hfix] at hproj
    exact hproj
  have hmodes : ∀ᵐ t ∂(timeMeasure T),
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        (fld t).coeff i = galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i := by
    refine Filter.eventually_all_finset _ |>.2 (fun i _ => ?_)
    exact timeModeCoeff_eq_perModeConvolution_forcing (I := I) (M := M)
      (h_compact := h_compact) hT (fseq N) i
  filter_upwards [hpt, hmodes] with t h1 h2
  rw [h1, spatialEigenProj_apply]
  refine TensorHs.ext (funext fun j => ?_)
  rw [finiteEigenComboHs_coeff, finiteEigenComboHs_coeff]
  by_cases hj : j ∈ eigenIdxFinset (I := I) (M := M) g₀ N
  · rw [ite_eq_left hj, ite_eq_left hj, h2 j hj]
  · rw [ite_eq_right hj, ite_eq_right hj]

omit [BoundarylessManifold I M] in
theorem galerkinProjectedForce_mode_eq (g₀ : SmoothRiemannianMetric I M) {R T : ℝ}
    (hR : 0 ≤ R) (hT : 0 < T) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ 1 R →
      TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)}
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N) t ∈
        lowerState (I := I) (M := M) g₀ 1 R)
    (hnem : ⇑(fseq N) =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ 1 N Nfun
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1 hR)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N)) t))
    (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    ⇑(timeModeCoeff (I := I) (M := M) (fseq N) i) =ᵐ[timeMeasure T]
      fun t => galerkinTameForce (I := I) (M := M) g₀ 1 hR Nfun
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i := by
  classical
  set fld := maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
    (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N) with hfld
  set lift := aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1 hR) fld
    with hlift
  have hcombo := galerkinSolutionMode_finiteEigenCombo (I := I) (M := M) g₀ hT N (Nfun := Nfun)
    fseq lift hnem
  have hcoe := aeSetLift_coe_ae (zero_mem_lowerState (I := I) (M := M) g₀ 1 hR)
    fld hball
  filter_upwards [timeModeCoeff_coeFn (I := I) (M := M) (fseq N) i, hnem, hball,
    hcombo, hcoe] with t h1 h2 h3 h4 h5
  have hstate : ‖galerkinLowView (I := I) (M := M) g₀ 1
      (finiteEigenComboHs (I := I) (M := M) g₀
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) (((1 : ℕ) : ℝ) + 2))‖ ≤ R := by
    rw [← h4]; exact h3
  have hsub : lift t =
      (⟨finiteEigenComboHs (I := I) (M := M) g₀
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) (((1 : ℕ) : ℝ) + 2),
        hstate⟩ : lowerState (I := I) (M := M) g₀ 1 R) :=
    Subtype.ext (h5.trans h4)
  rw [h1, h2, hsub]
  simp only [projNfun, spatialProj_coeff]
  rw [galerkinTameForce_eq (I := I) (M := M) g₀ 1 hR Nfun
    (eigenIdxFinset (I := I) (M := M) g₀ N) hstate i]

theorem galerkinProjectedForce_mode_continuous (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 ρ P : ℝ} (hδ : δ < 1) (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0)
    (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (htame : ∀ u v : lowerState (I := I) (M := M) g₀ 1
        (lowRegularityStateRadius Ctop B1 ρ P),
      ‖boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal u -
          boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal v‖ ≤
        Ctop * lowRegularityOuterRadius Ctop ρ P *
            ‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2)) - v.1‖ +
          B0 *
            ‖galerkinLowView (I := I) (M := M) g₀ 1
              ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖ +
          B1 *
              (‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2))‖ +
                ‖(v.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖) *
            ‖galerkinLowView (I := I) (M := M) g₀ 1
              ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖)
    {T : ℝ} (N : ℕ) (c : ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ)
    (hc : ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn (fun t => c t i) (Set.Icc (0 : ℝ) T))
    (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2) :
    ContinuousOn (fun t => galerkinTameForce (I := I) (M := M) g₀ 1
        (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal)
        (eigenIdxFinset (I := I) (M := M) g₀ N) (c t) i)
      (Set.Icc (0 : ℝ) T) := by
  classical
  have hRpos : 0 < lowRegularityStateRadius Ctop B1 ρ P :=
    lowRegularityStateRadius_pos hCtop hB1 hρ hP
  have hQnn : 0 ≤ lowRegularityOuterRadius Ctop ρ P :=
    (lowRegularityOuterRadius_pos hCtop hρ hP).le
  have hκ0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hκ : ∀ j ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      1 + TensorEigenIdx.lambda (I := I) (M := M) j ≤ (N : ℝ) + 1 := by
    intro j hj
    rw [mem_eigenIdxFinset] at hj
    linarith
  obtain ⟨K, hK⟩ :=
    tame_lip_balls
      (X := TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
      (D := lowerState (I := I) (M := M) g₀ 1 (lowRegularityStateRadius Ctop B1 ρ P))
      (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal)
      (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) id isometry_id rfl
      (galerkinLowView (I := I) (M := M) g₀ 1) Ctop B0 B1
      (lowRegularityOuterRadius Ctop ρ P) hCtop hB0 hB1 hQnn htame
      (Real.sqrt ((N : ℝ) + 1) * lowRegularityStateRadius Ctop B1 ρ P)
  exact galerkinTameForce_contOn (I := I) (M := M) g₀ 1 hRpos.le
    (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal)
    (eigenIdxFinset (I := I) (M := M) g₀ N) hκ0 hκ hK c hc i

omit [BoundarylessManifold I M] in
theorem galerkinSolutionMode_hasDerivWithinAt (g₀ : SmoothRiemannianMetric I M) {R T : ℝ}
    (hT : 0 < T) (hR : 0 ≤ R) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ 1 R →
      TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)}
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2)
    (hFcont : ContinuousOn (fun t => galerkinTameForce (I := I) (M := M) g₀ 1 hR Nfun
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i) (Set.Icc (0 : ℝ) T))
    (hFmode : ⇑(timeModeCoeff (I := I) (M := M) (fseq N) i) =ᵐ[timeMeasure T]
      fun t => galerkinTameForce (I := I) (M := M) g₀ 1 hR Nfun
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) :
    HasDerivWithinAt (fun s => galerkinSolutionMode (I := I) (M := M) g₀ fseq N s i)
      (-(TensorEigenIdx.lambda (I := I) (M := M) i) *
          galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i +
        galerkinTameForce (I := I) (M := M) g₀ 1 hR Nfun
          (eigenIdxFinset (I := I) (M := M) g₀ N)
          (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i)
      (Set.Ici t) t := by
  classical
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam
  set G : ℝ → ℝ := fun s => galerkinTameForce (I := I) (M := M) g₀ 1 hR Nfun
    (eigenIdxFinset (I := I) (M := M) g₀ N)
    (galerkinSolutionMode (I := I) (M := M) g₀ fseq N s) i with hG
  set F : ℝ → ℝ := Set.IccExtend hT.le (fun p : Set.Icc (0 : ℝ) T => G p.1) with hF
  have hFc : Continuous F := Continuous.Icc_extend' hFcont.domRestrict
  have hFeq : ∀ s ∈ Set.Icc (0 : ℝ) T, F s = G s := fun s hs =>
    Set.IccExtend_of_mem hT.le _ hs
  have hae : (fun s => (timeModeCoeff (I := I) (M := M) (fseq N) i) s)
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] F := by
    filter_upwards [hFmode, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with s hs hsmem
    rw [hs, hFeq s hsmem]
  have hconv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      galerkinSolutionMode (I := I) (M := M) g₀ fseq N s i = perModeConvolution lam F s :=
    fun s hs => perModeConvolution_timeL2_congr lam hae hs
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
  have hderiv := perModeConvolution_hasDerivAt lam hFc t
  rw [hFeq t htIcc, ← hconv t htIcc] at hderiv
  have hval : G t - lam * galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i =
      -lam * galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i + G t := by ring
  rw [hval] at hderiv
  have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici t] t := by
    have h1 : Set.Iio T ∈ 𝓝[Set.Ici t] t :=
      nhdsWithin_le_nhds (Iio_mem_nhds ht.2)
    refine Filter.mem_of_superset (Filter.inter_mem h1 self_mem_nhdsWithin) ?_
    rintro s ⟨hs1, hs2⟩
    exact ⟨le_trans ht.1 hs2, hs1.le⟩
  refine (hderiv.hasDerivWithinAt (s := Set.Ici t)).congr_of_eventuallyEq ?_
    (hconv t htIcc)
  filter_upwards [hmem] with s hs using hconv s hs

theorem exists_uniform_galerkin_energy_three_bound_of_integral_bound
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 ρ P T Bd Ctop₂ Kr2 Kr1 Kcap ε : ℝ}
    (hT : 0 < T)
    (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
      (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)))
    (htame : ∀ u v : lowerState (I := I) (M := M) g₀ 1
        (lowRegularityStateRadius Ctop B1 ρ P),
      ‖boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal u -
          boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal v‖ ≤
        Ctop * lowRegularityOuterRadius Ctop ρ P *
            ‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2)) - v.1‖ +
          B0 *
            ‖galerkinLowView (I := I) (M := M) g₀ 1
              ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖ +
          B1 *
              (‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2))‖ +
                ‖(v.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖) *
            ‖galerkinLowView (I := I) (M := M) g₀ 1
              ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hball : ∀ N : ℕ, ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N) t ∈
        lowerState (I := I) (M := M) g₀ 1 (lowRegularityStateRadius Ctop B1 ρ P))
    (hnem : ∀ N : ℕ, ⇑(fseq N) =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ 1 N
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
            (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
            (fseq N)) t))
    (hL2H3 : ∀ N : ℕ, ∫ t, galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t ∂(timeMeasure T) ≤ Bd)
    (hrung : HasGalerkinEnergyThreeBound (I := I) (M := M) g₀ Ctop₂ Kr2 Kr1 Kcap)
    (hε : 0 < ε)
    (habs : Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
      Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
      Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1) :
    ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t ≤ Φ := by
  classical
  set U : ℕ → ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ :=
    galerkinSolutionMode (I := I) (M := M) g₀ fseq with hU
  have hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T) :=
    fun N i _ => galerkinSolutionMode_continuous (I := I) (M := M) g₀ hT.le fseq N i
  have hUinit : ∀ N i, U N 0 i = 0 :=
    fun N i => lowRegularityProjMode_zero (I := I) (M := M) g₀ fseq N i
  have hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      HasDerivWithinAt (fun s => U N s i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
          galerkinTameForce (I := I) (M := M) g₀ 1
            (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
        (Set.Ici t) t := by
    intro N t ht i _
    refine galerkinSolutionMode_hasDerivWithinAt (I := I) (M := M) g₀ hT
      (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le N fseq i ?_ ?_ ht
    · exact galerkinProjectedForce_mode_continuous (I := I) (M := M) g₀ g₀ hδ hCtop hB0 hB1 hρ hP hreal
        htame N (U N) (fun j _ => hUcont N j (by assumption)) i
    · exact galerkinProjectedForce_mode_eq (I := I) (M := M) g₀
        (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le hT N fseq (hball N) (hnem N) i
  set EE : ℕ → ℝ → ℝ := fun N => Set.IccExtend hT.le
    (fun p : Set.Icc (0 : ℝ) T => galerkinEnergy (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 p.1) with hEE
  have hEEc : ∀ N, Continuous (EE N) := by
    intro N
    exact Continuous.Icc_extend'
      (galerkinEnergy_continuousOn (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 (hUcont N)).domRestrict
  have hEEnn : ∀ N, ∀ s : ℝ, 0 ≤ EE N s := fun N s =>
    galerkinEnergy_nonneg (I := I) (M := M) _ _ _ _
  have hEEeq : ∀ N, ∀ s ∈ Set.Icc (0 : ℝ) T,
      EE N s = galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 s :=
    fun N s hs => Set.IccExtend_of_mem hT.le _ hs
  set Pr : ℕ → ℝ → ℝ := fun N t => ∫ s in (0 : ℝ)..t, EE N s with hPr
  have hPrHas : ∀ N, ∀ t : ℝ, HasDerivAt (Pr N) (EE N t) t := by
    intro N t
    exact intervalIntegral.integral_hasDerivAt_right
      ((hEEc N).intervalIntegrable 0 t)
      (hEEc N).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hEEc N).continuousAt
  have hPr0 : ∀ N, Pr N 0 = 0 := fun N => intervalIntegral.integral_same
  have hPrnn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Pr N t := by
    intro N t ht
    exact intervalIntegral.integral_nonneg ht.1 (fun s _ => hEEnn N s)
  have hPrcont : ∀ N, ContinuousOn (Pr N) (Set.Icc (0 : ℝ) T) := by
    intro N
    exact (continuous_iff_continuousAt.2
      (fun t => (hPrHas N t).continuousAt)).continuousOn
  have hPrderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (Pr N)
        (galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) (Set.Ici t) t := by
    intro N t ht
    have h := hPrHas N t
    rw [hEEeq N t ⟨ht.1, ht.2.le⟩] at h
    exact h.hasDerivWithinAt
  have hPrbd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, Pr N t ≤ Bd := by
    intro N t ht
    have hTint : ∫ s in (0 : ℝ)..T, EE N s = ∫ s, galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 s ∂(timeMeasure T) := by
      rw [intervalIntegral.integral_congr
        (g := fun s => galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 s)
        (by rw [Set.uIcc_of_le hT.le]; exact fun s hs => hEEeq N s hs),
        intervalIntegral.integral_of_le hT.le, timeMeasure,
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hsplit : Pr N t + ∫ s in t..T, EE N s = ∫ s in (0 : ℝ)..T, EE N s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hEEc N).intervalIntegrable 0 t) ((hEEc N).intervalIntegrable t T)
    have hrest : 0 ≤ ∫ s in t..T, EE N s :=
      intervalIntegral.integral_nonneg ht.2 (fun s _ => hEEnn N s)
    have hfin := hL2H3 N
    rw [← hTint] at hfin
    linarith
  exact hrung.2.2.2.2 hδ hδ0 hδ3 hCtop hB1 hρ hP hreal hcore hUcont hUderiv
    hUinit hPr0 hPrnn hPrcont hPrderiv hPrbd hε habs

theorem exists_uniform_galerkin_energy_three_bound_for_projected_forcing_sequence (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ Ctop B0 B1 ρ P T Bd : ℝ}
    (hT : 0 < T)
    (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
      (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)))
    (htame : ∀ u v : lowerState (I := I) (M := M) g₀ 1
        (lowRegularityStateRadius Ctop B1 ρ P),
      ‖boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal u -
          boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal v‖ ≤
        Ctop * lowRegularityOuterRadius Ctop ρ P *
            ‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2)) - v.1‖ +
          B0 *
            ‖galerkinLowView (I := I) (M := M) g₀ 1
              ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖ +
          B1 *
              (‖(u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2))‖ +
                ‖(v.1 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖) *
            ‖galerkinLowView (I := I) (M := M) g₀ 1
              ((u.1 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hball : ∀ N : ℕ, ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N) t ∈
        lowerState (I := I) (M := M) g₀ 1 (lowRegularityStateRadius Ctop B1 ρ P))
    (hnem : ∀ N : ℕ, ⇑(fseq N) =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ 1 N
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
            (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
            (fseq N)) t))
    (hL2H3 : ∀ N : ℕ, ∫ t, galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t ∂(timeMeasure T) ≤ Bd) :
    ∃ Ctop₂ Kr2 Kr1 Cδ : ℝ, 0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Cδ ∧
      ∀ {ε : ℝ}, 0 < ε →
        Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t ≤ Φ := by
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hrung⟩ :=
    exists_galerkin_energy_three_bound_parameters (I := I) (M := M) hDim g₀
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  refine ⟨Ctop₂, Kr2, Kr1, Cδ, hrung.1, hrung.2.1, hrung.2.2.1,
    mul_nonneg hrung.2.2.2.1 (div_nonneg hδ0 (sq_nonneg _)), ?_⟩
  intro ε hε habs
  exact exists_uniform_galerkin_energy_three_bound_of_integral_bound (I := I) (M := M) g₀ hT hδ hδ0 hδ3 hCtop hB0
    hB1 hρ hP hreal hcore htame fseq hball hnem hL2H3 hrung hε
    (by simpa only [Cδ] using habs)

omit [BoundarylessManifold I M] in
theorem galerkin_energy_three_integral_bound (g₀ : SmoothRiemannianMetric I M) {R T b : ℝ}
    (hT : 0 < T) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ 1 R →
      TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)}
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (hnem : ⇑(fseq N) =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ 1 N Nfun (u t))
    (hnorm : ‖fseq N‖ ≤ b) :
    ∫ t, galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t ∂(timeMeasure T) ≤
      ((1 + T) * b) ^ 2 := by
  classical
  set fld := maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
    (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) (fseq N) with hfld
  have hexp : ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) := by norm_num
  have hae : (fun t => galerkinEnergy (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N)
      (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t)
      =ᵐ[timeMeasure T] fun t => ‖fld t‖ ^ 2 := by
    filter_upwards [galerkinSolutionMode_finiteEigenCombo (I := I) (M := M) g₀ hT N
      (Nfun := Nfun) fseq u hnem] with t ht
    rw [ht, finiteEigenCombo_spectral_normSq, hexp]
    simp only [galerkinEnergy, tensorSobolevWeight]
  rw [MeasureTheory.integral_congr_ae hae]
  have hint : ∫ t, ‖fld t‖ ^ 2 ∂(timeMeasure T) = ‖fld‖ ^ 2 :=
    (norm_sq_eq_integral fld).symm
  rw [hint]
  have hle : ‖fld‖ ≤ (1 + T) * b :=
    le_trans (norm_maximalRegularityDuhamelSolutionField_zero_le (I := I) (M := M) (g₀ := g₀)
      hT (fseq N))
      (mul_le_mul_of_nonneg_left hnorm (by linarith))
  nlinarith [norm_nonneg fld, hle]

theorem exists_fatou_galerkin_approximation_energy_three_bound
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
          (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t ≤ Φ := by
  have hsol := hlo.toIsLowRegularitySolutionAt
  obtain ⟨fseq, _hconv, hmode, hpack⟩ :=
    exists_galerkin_projected_forcing_sequence_with_mode_convergence (I := I) (M := M) g₀ hT hT1 fLo hsol
  obtain ⟨ε, hε, habs⟩ := hlo.absorb
  refine ⟨fseq, hmode, ?_⟩
  refine exists_uniform_galerkin_energy_three_bound_of_integral_bound (I := I) (M := M) g₀ hT hsol.threshold_lt_one hsol.threshold_nonneg
    hsol.threshold_le_third hsol.top_nonneg hsol.base_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos hsol.metric_realization
    hsol.smoothCore_continuous hsol.remainder_lipschitz fseq (fun N => (hpack N).2.1)
    (fun N => (hpack N).2.2.1) (Bd := ((1 + T) *
      (lowRegularityStateRadius Ctop B1 ρ P / 4)) ^ 2) (fun N => ?_)
    hlo.toHasGalerkinEnergyThreeBound hε habs
  exact galerkin_energy_three_integral_bound (I := I) (M := M) g₀ hT N fseq _ ((hpack N).2.2.1)
    ((hpack N).2.2.2.2.2)

theorem exists_fatou_galerkin_approximation_energy_three_bound_from_dimension (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsLowRegularitySolution (I := I) (M := M) g₀ hT fLo) :
    ∃ (Ctop B1 ρ P : ℝ)
      (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
          (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
      ∃ Ctop₂ Kr2 Kr1 Cδ : ℝ, 0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Cδ ∧
        ∀ {ε : ℝ}, 0 < ε →
          Ctop₂ * Cδ + Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
              Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
          ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
            galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N)
              (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 3 t ≤ Φ := by
  obtain ⟨δ, Ctop, B1, ρ, P, hδ, hCtop, hB1, hρ, hP, hreal, hδ0, hδ3, hcore,
    B0, hB0, hcont, htame, fseq, _hconv, hmode, hpack⟩ :=
    galerkin_projected_forcing_sequence_mode_tendsto (I := I) (M := M) g₀ hT hT1 fLo hlo
  refine ⟨Ctop, B1, ρ, P, fseq, hmode, ?_⟩
  refine exists_uniform_galerkin_energy_three_bound_for_projected_forcing_sequence (I := I) (M := M) hDim g₀ hT hδ hδ0 hδ3 hCtop hB0 hB1
    hρ hP hreal hcore htame fseq (fun N => (hpack N).2.1)
    (fun N => (hpack N).2.2.1) (Bd := ((1 + T) *
      (lowRegularityStateRadius Ctop B1 ρ P / 4)) ^ 2) (fun N => ?_)
  exact galerkin_energy_three_integral_bound (I := I) (M := M) g₀ hT N fseq _ ((hpack N).2.2.1)
    ((hpack N).2.2.2.2.2)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Galerkin/FatouIdentification.lean ======
