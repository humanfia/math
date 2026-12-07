-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Regularity/DuhamelBootstrap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Time/PrincipalAction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Forcing.SmoothIdentification
import Submission.DG.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceEnergy
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.FieldIdentification
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.TimeDependentH2

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Regularity/DuhamelBootstrap.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

def duhamelCross (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    CrossScaleField (I := I) (M := M) g r s a T where
  highRegularity := maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f
  lowRegularity := maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ f
  link := solutionField_toFun_ae (I := I) (M := M) hT
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) u₀ f

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_toFun
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith) (u.repr t) = u.lowRegularity.toFun t := by
  refine TensorHs.ext ?_
  funext i
  rw [tensorHsInclusion_coeff_apply, u.repr_coeff hT ht]
  rfl

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_hi_ae
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) :
    (fun t => u.repr t) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t) := by
  filter_upwards [u.ae_coeffFun_eq_hiL2,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hcoeff ht
  refine TensorHs.ext ?_
  funext i
  rw [u.repr_coeff hT ht, tensorHsInclusion_coeff_apply]
  exact hcoeff i

omit [BoundarylessManifold I M] in
theorem duhamelRepr_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith)
        ((duhamelCross (I := I) (M := M) g r s a hT u₀ f).repr t) =
      (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ f).toFun t := by
  simpa only [duhamelCross] using
    crossRepr_toFun (I := I) (M := M)
      (duhamelCross (I := I) (M := M) g r s a hT u₀ f) hT ht

omit [BoundarylessManifold I M] in
theorem duhamelRepr_field_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (fun t => (duhamelCross (I := I) (M := M) g r s a hT u₀ f).repr t)
      =ᵐ[timeMeasure T]
        fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t) := by
  simpa only [duhamelCross] using
    crossRepr_hi_ae (I := I) (M := M)
      (duhamelCross (I := I) (M := M) g r s a hT u₀ f) hT

omit [BoundarylessManifold I M] in
theorem duhamelRepr_meas
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    AEStronglyMeasurable
      (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t)
      (timeMeasure T) := by
  have hfield : AEStronglyMeasurable
      (fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t))
      (timeMeasure T) :=
    (tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (show a + 1 ≤ a + 2 by linarith)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT u₀ f))
  exact hfield.congr
    (duhamelRepr_field_ae (I := I) (M := M)
      g r s a hT u₀ f).symm

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_ball
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t)‖ ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u.repr t‖ ≤ R := by
  have hrepr := crossRepr_hi_ae (I := I) (M := M) u hT
  have hzero :
      (fun t => max (‖u.repr t‖ ^ 2 - R ^ 2) 0) =ᵐ[timeMeasure T]
        (fun _ => (0 : ℝ)) := by
    filter_upwards [hrepr, hball] with t htrepr htball
    rw [htrepr]
    have hsq :
        ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t)‖ ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hR).2 htball
    exact max_eq_right (sub_nonpos.mpr hsq)
  have hcont : ContinuousOn (fun t => max (‖u.repr t‖ ^ 2 - R ^ 2) 0)
      (Set.Icc (0 : ℝ) T) :=
    ((u.continuousOn_normSq_repr hT).sub continuousOn_const).sup continuousOn_const
  have hregular : Set.Icc (0 : ℝ) T ⊆
      closure (interior (Set.Icc (0 : ℝ) T)) := by
    rw [interior_Icc, closure_Ioo (ne_of_lt hT)]
  have heqOn : Set.EqOn (fun t => max (‖u.repr t‖ ^ 2 - R ^ 2) 0)
      (fun _ => (0 : ℝ)) (Set.Icc (0 : ℝ) T) :=
    MeasureTheory.Measure.eqOn_of_ae_eq hzero hcont continuousOn_const hregular
  intro t ht
  have hmax := heqOn ht
  have hsub : ‖u.repr t‖ ^ 2 - R ^ 2 ≤ 0 := by
    have hle := le_max_left (‖u.repr t‖ ^ 2 - R ^ 2) 0
    exact hle.trans_eq hmax
  exact (sq_le_sq₀ (norm_nonneg _) hR).1 (sub_nonpos.mp hsub)

omit [BoundarylessManifold I M] in
theorem duhamelRepr_ball
    (g₀ : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2
      ((1 : ℕ) : ℝ)) T)
    (hR : 0 ≤ R)
    (hstate : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2
            (((1 : ℕ) : ℝ) + 2)) f t ∈
        lowerState (I := I) (M := M) g₀ 1 R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(duhamelCross (I := I) (M := M) g₀ 0 2
        ((1 : ℕ) : ℝ) hT 0 f).repr t‖ ≤ R := by
  apply crossRepr_ball (I := I) (M := M)
    (duhamelCross (I := I) (M := M) g₀ 0 2
      ((1 : ℕ) : ℝ) hT 0 f) hT hR
  filter_upwards [hstate] with t ht
  exact ht

omit [BoundarylessManifold I M] in
theorem duhamelRepr_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    MemLp
      (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t)
      2 (timeMeasure T) := by
  refine MemLp.of_bound
    (duhamelRepr_meas (I := I) (M := M)
      g r s a hT u₀ f) R ?_
  have hrepr := crossRepr_ball (I := I) (M := M)
    (duhamelCross (I := I) (M := M)
      g r s a hT u₀ f) hT hR hball
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact hrepr t ht

def duhamelReprL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    timeL2 (TensorHs (I := I) (M := M) g r s (a + 1)) T :=
  (duhamelRepr_memLp (I := I) (M := M)
    g r s a hT u₀ f hR hball).toLp
      (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t)

omit [BoundarylessManifold I M] in
theorem duhamelReprL2_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    duhamelReprL2 (I := I) (M := M)
        g r s a hT u₀ f hR hball =ᵐ[timeMeasure T]
      fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t :=
  (duhamelRepr_memLp (I := I) (M := M)
    g r s a hT u₀ f hR hball).coeFn_toLp

omit [BoundarylessManifold I M] in
theorem duhamelReprL2_ae_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f t)‖ ≤ R) :
    ∀ᵐ t ∂(timeMeasure T),
      ‖duhamelReprL2 (I := I) (M := M)
        g r s a hT u₀ f hR hball t‖ ≤ R := by
  filter_upwards [
    duhamelReprL2_ae (I := I) (M := M)
      g r s a hT u₀ f hR hball,
    duhamelRepr_field_ae (I := I) (M := M)
      g r s a hT u₀ f,
    hball] with t hcoe hrepr ht
  rw [hcoe, hrepr]
  exact ht

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

def duhamelCross (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    CrossScaleField (I := I) (M := M) g r s a T :=
  IntrinsicSpectral.duhamelCross (I := I) (M := M)
    g r s a hT u₀ f

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_toFun
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith) (u.repr t) = u.lowRegularity.toFun t :=
  IntrinsicSpectral.crossRepr_toFun (I := I) (M := M) u hT ht

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_hi_ae
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) :
    (fun t => u.repr t) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t) :=
  IntrinsicSpectral.crossRepr_hi_ae (I := I) (M := M) u hT

omit [BoundarylessManifold I M] in
theorem duhamelRepr_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith)
        ((duhamelCross (I := I) (M := M) g r s a hT u₀ f).repr t) =
      (maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀ f).toFun t := by
  simpa only [duhamelCross] using
    IntrinsicSpectral.duhamelRepr_toFun (I := I) (M := M)
      g r s a hT u₀ f ht

omit [BoundarylessManifold I M] in
theorem duhamelRepr_field_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {T : ℝ} (hT : 0 < T)
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    (fun t => (duhamelCross (I := I) (M := M)
        g r s a hT u₀ f).repr t) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t) := by
  simpa only [duhamelCross] using
    IntrinsicSpectral.duhamelRepr_field_ae (I := I) (M := M)
      g r s a hT u₀ f

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem crossRepr_ball
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂(timeMeasure T),
      ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t)‖ ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u.repr t‖ ≤ R :=
  IntrinsicSpectral.crossRepr_ball (I := I) (M := M) u hT hR hball

omit [BoundarylessManifold I M] in
theorem duhamelRepr_ball
    (g₀ : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2
      ((1 : ℕ) : ℝ)) T)
    (hR : 0 ≤ R)
    (hstate : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2
            (((1 : ℕ) : ℝ) + 2)) f t ∈
        lowerState (I := I) (M := M) g₀ 1 R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(duhamelCross (I := I) (M := M) g₀ 0 2
        ((1 : ℕ) : ℝ) hT 0 f).repr t‖ ≤ R := by
  simpa only [duhamelCross] using
    IntrinsicSpectral.duhamelRepr_ball (I := I) (M := M)
      g₀ hT f hR hstate

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Regularity/DuhamelBootstrap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Time/PrincipalAction.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev metricH1 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private abbrev metricH2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev metricThirdOrderSobolev (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)

private abbrev metricH4 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (4 : ℝ)

def orderOneH2Iso (g : SmoothRiemannianMetric I M) :
    TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1) ≃ₗᵢ[ℝ]
      metricH2 (I := I) (M := M) g := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  exact LinearIsometryEquiv.refl ℝ _

def lowRegularityStateL2
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    timeL2 (metricH2 (I := I) (M := M) g) T :=
  (orderOneH2Iso (I := I) (M := M) g).toLinearIsometry.toContinuousLinearMap.compLpL
    2 (timeMeasure T)
      (duhamelReprL2 (I := I) (M := M)
        g 0 2 (1 : ℝ) hT 0 f hR hball)

omit [BoundarylessManifold I M] in
theorem lowRegularityState_ae
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    lowRegularityStateL2 (I := I) (M := M)
        g hT f hR hball =ᵐ[timeMeasure T]
      fun t => orderOneH2Iso (I := I) (M := M) g
        (tensorHsInclusion (I := I) (M := M)
          (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (1 : ℝ) hT
            (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)) := by
  have hmap :=
    (orderOneH2Iso (I := I) (M := M) g).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
      (p := 2) (μ := timeMeasure T)
      (duhamelReprL2 (I := I) (M := M)
        g 0 2 (1 : ℝ) hT 0 f hR hball)
  have hcoe := duhamelReprL2_ae (I := I) (M := M)
    g 0 2 (1 : ℝ) hT 0 f hR hball
  have hfield := duhamelRepr_field_ae (I := I) (M := M)
    g 0 2 (1 : ℝ) hT 0 f
  filter_upwards [hmap, hcoe, hfield] with t hm hc hf
  simpa only [lowRegularityStateL2] using
    hm.trans (congrArg
      (orderOneH2Iso (I := I) (M := M) g) (hc.trans hf))

omit [BoundarylessManifold I M] in
theorem lowRegularityState_ae_le
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityStateL2 (I := I) (M := M)
        g hT f hR hball t‖ ≤ R := by
  filter_upwards [
    lowRegularityState_ae (I := I) (M := M)
      g hT f hR hball,
    hball] with t ht hbound
  rw [ht, LinearIsometryEquiv.norm_map]
  exact hbound

def lowRegularityPrincipalSecondOrderActionTime
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    ℝ → (metricH4 (I := I) (M := M) g →L[ℝ]
      metricH2 (I := I) (M := M) g) :=
  timeDependentPrincipalOperatorH2 (I := I) (M := M) g hR
    (lowRegularityStateL2 (I := I) (M := M)
      g hT f hR hball)

theorem lowRegularityPrincipalSecondOrderActionTime_ae
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M)
        g hT f hR hball =ᵐ[timeMeasure T]
      fun t => lowRegularityPrincipalOperatorH2 (I := I) (M := M) g
        (orderOneH2Iso (I := I) (M := M) g
          (tensorHsInclusion (I := I) (M := M)
            (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              (1 : ℝ) hT
              (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t))) := by
  have hstate := lowRegularityState_ae_le (I := I) (M := M)
    g hT f hR hball
  have hprincipal := timeDependentPrincipalOperatorH2_ae_eq (I := I) (M := M)
    g hR
      (lowRegularityStateL2 (I := I) (M := M)
        g hT f hR hball) hstate
  have hfield := lowRegularityState_ae (I := I) (M := M)
    g hT f hR hball
  filter_upwards [hprincipal, hfield] with t hp hf
  simpa only [lowRegularityPrincipalSecondOrderActionTime] using hp.trans (congrArg
    (lowRegularityPrincipalOperatorH2 (I := I) (M := M) g) hf)

theorem lowRegularityPrincipalSecondOrderActionTime_measurable_bounded_and_ae_eq
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ (ρ : ℝ) (C : NNReal), 0 < ρ ∧
      ∀ {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (metricH1 (I := I) (M := M) g) T)
          (hball : ∀ᵐ t ∂timeMeasure T,
            ‖tensorHsInclusion (I := I) (M := M)
              (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                (1 : ℝ) hT
                (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M)
                g hT f hR hball)
              (timeMeasure T) ∧
            (∀ᵐ t ∂timeMeasure T,
              ‖lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M)
                g hT f hR hball t‖ ≤ (C : ℝ) * R) ∧
            lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M)
                g hT f hR hball =ᵐ[timeMeasure T]
              fun t => lowRegularityPrincipalOperatorH2 (I := I) (M := M) g
                (orderOneH2Iso (I := I) (M := M) g
                  (tensorHsInclusion (I := I) (M := M)
                    (g := g) (r := 0) (s := 2)
                    (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
                    (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                      (1 : ℝ) hT
                      (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t))) := by
  obtain ⟨ρ, C, hρ, hdata⟩ :=
    exists_timeDependentPrincipalOperatorH2_bounds (I := I) (M := M) hDim g
  refine ⟨ρ, C, hρ, ?_⟩
  intro R hR hRρ T hT f hball
  have hstate := lowRegularityState_ae_le (I := I) (M := M)
    g hT f hR hball
  obtain ⟨hmeas, hbound, _⟩ := hdata hR hRρ
    (lowRegularityStateL2 (I := I) (M := M)
      g hT f hR hball) hstate
  exact ⟨by
      simpa only [lowRegularityPrincipalSecondOrderActionTime] using hmeas,
    by
      simpa only [lowRegularityPrincipalSecondOrderActionTime] using hbound,
    lowRegularityPrincipalSecondOrderActionTime_ae (I := I) (M := M)
      g hT f hR hball⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Time/PrincipalAction.lean ======
