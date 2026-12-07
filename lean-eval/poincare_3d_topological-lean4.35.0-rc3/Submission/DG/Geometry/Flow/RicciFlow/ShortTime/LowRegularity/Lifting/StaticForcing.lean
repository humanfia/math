-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/SmallTimeBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/FixedPoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/StaticForcing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.L2
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.LowOrderOperators
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.ZeroState
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.TameForcing
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.SecondOrder
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder.ZeroOrderBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/SmallTimeBounds.lean ======
section


noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

def linearLiftTimeHorizon (c M : ℝ) : ℝ :=
  min 1 (min ((1 - c) / (2 * (c + 1))) ((1 - c) ^ 2 / (64 * (M + 1) ^ 2)))

theorem linearLiftTimeHorizon_le_one {c M : ℝ} : linearLiftTimeHorizon c M ≤ 1 :=
  min_le_left _ _

theorem linearLiftTimeHorizon_le_secondOrderCoefficient {c M : ℝ} :
    linearLiftTimeHorizon c M ≤ (1 - c) / (2 * (c + 1)) :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem linearLiftTimeHorizon_le_firstOrderAction {c M : ℝ} :
    linearLiftTimeHorizon c M ≤ (1 - c) ^ 2 / (64 * (M + 1) ^ 2) :=
  le_trans (min_le_right _ _) (min_le_right _ _)

theorem linearLiftTimeHorizon_pos {c M : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hM : 0 ≤ M) : 0 < linearLiftTimeHorizon c M := by
  have h1c : (0 : ℝ) < 1 - c := by linarith
  have hc : (0 : ℝ) < c + 1 := by linarith
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

theorem linearLiftTimeHorizon_mono {c c' M M' : ℝ} (hc0 : 0 ≤ c) (hc1' : c' < 1)
    (hM : 0 ≤ M) (hcc : c ≤ c') (hMM : M ≤ M') :
    linearLiftTimeHorizon c' M' ≤ linearLiftTimeHorizon c M := by
  have h1c' : (0 : ℝ) ≤ 1 - c' := by linarith
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  have hM1' : (0 : ℝ) < M' + 1 := by linarith
  refine min_le_min le_rfl (min_le_min ?_ ?_)
  · have hden : (0 : ℝ) < 2 * (c + 1) := by linarith
    have hden' : (0 : ℝ) < 2 * (c' + 1) := by linarith
    rw [div_le_div_iff₀ hden' hden]
    nlinarith
  · have hd : (0 : ℝ) < 64 * (M + 1) ^ 2 := by positivity
    have hd' : (0 : ℝ) < 64 * (M' + 1) ^ 2 := by positivity
    rw [div_le_div_iff₀ hd' hd]
    have h1 : (1 - c') ^ 2 ≤ (1 - c) ^ 2 := by nlinarith
    have h2 : 64 * (M + 1) ^ 2 ≤ 64 * (M' + 1) ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 hd.le (sq_nonneg _)

theorem lift_small_arith {c M T C N : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hM : 0 ≤ M)
    (hT : 0 < T) (hTle : T ≤ linearLiftTimeHorizon c M)
    (hCc : C ≤ c)
    (hN0 : 0 ≤ N) (hN : N ≤ M * Real.sqrt T) :
    C * (1 + T) + 2 * Real.sqrt (1 + T) * N < 1 := by
  have h1c : (0 : ℝ) < 1 - c := by linarith
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  have hT1 : T ≤ 1 := hTle.trans linearLiftTimeHorizon_le_one
  have hs0 : (0 : ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hTa : T ≤ (1 - c) / (2 * (c + 1)) := hTle.trans linearLiftTimeHorizon_le_secondOrderCoefficient
  have hcT : c * T ≤ (1 - c) / 2 := by
    have hden : (0 : ℝ) < 2 * (c + 1) := by linarith
    rw [le_div_iff₀ hden] at hTa
    nlinarith
  have hq : Real.sqrt (1 + T) ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show 1 + T ≤ (3 / 2 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  have hTb : T ≤ (1 - c) ^ 2 / (64 * (M + 1) ^ 2) :=
    hTle.trans linearLiftTimeHorizon_le_firstOrderAction
  have hsq : ((1 - c) / (8 * (M + 1))) ^ 2 = (1 - c) ^ 2 / (64 * (M + 1) ^ 2) := by
    rw [div_pow, mul_pow]
    norm_num
  have hs : Real.sqrt T ≤ (1 - c) / (8 * (M + 1)) := by
    have h := Real.sqrt_le_sqrt (hTb.trans_eq hsq.symm)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs' : Real.sqrt T * (8 * (M + 1)) ≤ 1 - c := by
    rw [← le_div_iff₀ (by linarith : (0 : ℝ) < 8 * (M + 1))]
    exact hs
  have hfirst : Real.sqrt (1 + T) * N ≤ 3 / 2 * (M * Real.sqrt T) :=
    mul_le_mul hq hN hN0 (by norm_num)
  have hthird : 3 * (M * Real.sqrt T) ≤ 3 * (1 - c) / 8 := by nlinarith
  have hCT : C * T ≤ c * T := mul_le_mul_of_nonneg_right hCc hT.le
  rw [show C * (1 + T) = C + C * T from by ring]
  linarith

theorem norm_toLp_le_bd {T : ℝ} {Z : Type*} [NormedAddCommGroup Z]
    {A : ℝ → Z} (hA : MemLp A 2 (timeMeasure T)) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ M) :
    ‖hA.toLp A‖ ≤ M * Real.sqrt T := by
  rw [Lp.norm_toLp]
  have hle := eLpNorm_le_of_ae_bound (μ := timeMeasure T) (p := 2) hA.aestronglyMeasurable hbd
  refine le_trans (ENNReal.toReal_mono ?_ hle) ?_
  · exact ENNReal.mul_ne_top
      (by rw [timeMeasure_univ]
          exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness))
      ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_mul, timeMeasure_univ,
      show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num,
      toReal_ofReal_rpow_half, ENNReal.toReal_ofReal hM]
    exact le_of_eq (mul_comm _ _)

theorem norm_le_of_affine {T L Z₀ K U V : ℝ} (hL : 0 ≤ L)
    (hU : U ≤ Real.sqrt T * K) (hV : V ≤ L * U + Real.sqrt T * Z₀) :
    V ≤ (L * K + Z₀) * Real.sqrt T := by
  nlinarith [mul_le_mul_of_nonneg_left hU hL]

theorem lift_small_toLp {T c M : ℝ} {Z : Type*} [NormedAddCommGroup Z]
    {A1 : ℝ → Z} (hA1 : MemLp A1 2 (timeMeasure T))
    {C2 : ℝ≥0} (hC2 : (C2 : ℝ) ≤ c)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hM : 0 ≤ M)
    (hT : 0 < T) (hTle : T ≤ linearLiftTimeHorizon c M)
    (hnorm : ‖hA1.toLp A1‖ ≤ M * Real.sqrt T) :
    (C2 : ℝ) * (1 + T) + 2 * Real.sqrt (1 + T) * ‖hA1.toLp A1‖ < 1 :=
  lift_small_arith hc0 hc1 hM hT hTle hC2 (norm_nonneg _) hnorm

theorem lift_small_of_bd {T c M : ℝ} {Z : Type*} [NormedAddCommGroup Z]
    {A1 : ℝ → Z} (hA1 : MemLp A1 2 (timeMeasure T))
    {C2 : ℝ≥0} (hC2 : (C2 : ℝ) ≤ c)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hM : 0 ≤ M)
    (hT : 0 < T) (hTle : T ≤ linearLiftTimeHorizon c M)
    (hbd : ∀ᵐ t ∂timeMeasure T, ‖A1 t‖ ≤ M) :
    (C2 : ℝ) * (1 + T) + 2 * Real.sqrt (1 + T) * ‖hA1.toLp A1‖ < 1 :=
  lift_small_toLp hA1 hC2 hc0 hc1 hM hT hTle (norm_toLp_le_bd hA1 hM hbd)

theorem lift_smallness {T c M : ℝ} {ZHi ZLo : Type*}
    [NormedAddCommGroup ZHi] [NormedAddCommGroup ZLo]
    {A1Hi : ℝ → ZHi} (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    {A1Lo : ℝ → ZLo} (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    {C2Hi C2Lo : ℝ≥0} (hC2Hi : (C2Hi : ℝ) ≤ c) (hC2Lo : (C2Lo : ℝ) ≤ c)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hM : 0 ≤ M)
    (hT : 0 < T) (hTle : T ≤ linearLiftTimeHorizon c M)
    (hHi : ‖hA1Hi.toLp A1Hi‖ ≤ M * Real.sqrt T)
    (hLo : ‖hA1Lo.toLp A1Lo‖ ≤ M * Real.sqrt T) :
    ((C2Hi : ℝ) * (1 + T) + 2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1) ∧
      ((C2Lo : ℝ) * (1 + T) +
        2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1) :=
  ⟨lift_small_toLp hA1Hi hC2Hi hc0 hc1 hM hT hTle hHi,
    lift_small_toLp hA1Lo hC2Lo hc0 hc1 hM hT hTle hLo⟩

theorem lift_small_two_bd {T c M : ℝ} {ZHi ZLo : Type*}
    [NormedAddCommGroup ZHi] [NormedAddCommGroup ZLo]
    {A1Hi : ℝ → ZHi} (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    {A1Lo : ℝ → ZLo} (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    {C2Hi C2Lo : ℝ≥0} (hC2Hi : (C2Hi : ℝ) ≤ c) (hC2Lo : (C2Lo : ℝ) ≤ c)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hM : 0 ≤ M)
    (hT : 0 < T) (hTle : T ≤ linearLiftTimeHorizon c M)
    (hHi : ∀ᵐ t ∂timeMeasure T, ‖A1Hi t‖ ≤ M)
    (hLo : ∀ᵐ t ∂timeMeasure T, ‖A1Lo t‖ ≤ M) :
    ((C2Hi : ℝ) * (1 + T) + 2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1) ∧
      ((C2Lo : ℝ) * (1 + T) +
        2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1) :=
  lift_smallness hA1Hi hA1Lo hC2Hi hC2Lo hc0 hc1 hM hT hTle
    (norm_toLp_le_bd hA1Hi hM hHi) (norm_toLp_le_bd hA1Lo hM hLo)

def affineLiftTimeHorizon (c Z : ℝ) : ℝ :=
  min 1 (min ((1 - c) / (4 * (c + 1))) ((1 - c) ^ 2 / (144 * (Z + 1) ^ 2)))

theorem affineLiftTimeHorizon_le_one {c Z : ℝ} : affineLiftTimeHorizon c Z ≤ 1 :=
  min_le_left _ _

theorem affineLiftTimeHorizon_pos {c Z : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hZ : 0 ≤ Z) : 0 < affineLiftTimeHorizon c Z := by
  have h1c : (0 : ℝ) < 1 - c := by linarith
  have hc : (0 : ℝ) < c + 1 := by linarith
  have hZ1 : (0 : ℝ) < Z + 1 := by linarith
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

theorem lift_aff_arith {c A Z T C V : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hZ : 0 ≤ Z)
    (hA : 6 * A < 1 - c)
    (hT : 0 < T) (hTle : T ≤ affineLiftTimeHorizon c Z)
    (hCc : C ≤ c) (hV0 : 0 ≤ V) (hV : V ≤ A + Real.sqrt T * Z) :
    C * (1 + T) + 2 * Real.sqrt (1 + T) * V < 1 := by
  have h1c : (0 : ℝ) < 1 - c := by linarith
  have hZ1 : (0 : ℝ) < Z + 1 := by linarith
  have hT1 : T ≤ 1 := hTle.trans affineLiftTimeHorizon_le_one
  have hs0 : (0 : ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hTa : T ≤ (1 - c) / (4 * (c + 1)) :=
    hTle.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcT : c * T ≤ (1 - c) / 4 := by
    have hden : (0 : ℝ) < 4 * (c + 1) := by linarith
    rw [le_div_iff₀ hden] at hTa
    nlinarith
  have hq : Real.sqrt (1 + T) ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show 1 + T ≤ (3 / 2 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  have hTb : T ≤ (1 - c) ^ 2 / (144 * (Z + 1) ^ 2) :=
    hTle.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsq : ((1 - c) / (12 * (Z + 1))) ^ 2 =
      (1 - c) ^ 2 / (144 * (Z + 1) ^ 2) := by
    rw [div_pow, mul_pow]
    norm_num
  have hs : Real.sqrt T ≤ (1 - c) / (12 * (Z + 1)) := by
    have h := Real.sqrt_le_sqrt (hTb.trans_eq hsq.symm)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs' : Real.sqrt T * (12 * (Z + 1)) ≤ 1 - c := by
    rw [← le_div_iff₀ (by linarith : (0 : ℝ) < 12 * (Z + 1))]
    exact hs
  have hzT : 3 * (Real.sqrt T * Z) ≤ (1 - c) / 4 := by nlinarith
  have hfirst : Real.sqrt (1 + T) * V ≤ 3 / 2 * V :=
    mul_le_mul_of_nonneg_right hq hV0
  have hCT : C * T ≤ c * T := mul_le_mul_of_nonneg_right hCc hT.le
  rw [show C * (1 + T) = C + C * T from by ring]
  linarith

theorem lift_aff_margin {c A Z T C V : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hZ : 0 ≤ Z)
    (hA : 6 * A ≤ (1 - c) / 2)
    (hT : 0 < T) (hTle : T ≤ affineLiftTimeHorizon c Z)
    (hCc : C ≤ c) (hV0 : 0 ≤ V) (hV : V ≤ A + Real.sqrt T * Z) :
    C * (1 + T) + 2 * Real.sqrt (1 + T) * V ≤ 1 - (1 - c) / 4 := by
  have h1c : (0 : ℝ) < 1 - c := by linarith
  have hZ1 : (0 : ℝ) < Z + 1 := by linarith
  have hT1 : T ≤ 1 := hTle.trans affineLiftTimeHorizon_le_one
  have hs0 : (0 : ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg _
  have hTa : T ≤ (1 - c) / (4 * (c + 1)) :=
    hTle.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcT : c * T ≤ (1 - c) / 4 := by
    have hden : (0 : ℝ) < 4 * (c + 1) := by linarith
    rw [le_div_iff₀ hden] at hTa
    nlinarith
  have hq : Real.sqrt (1 + T) ≤ 3 / 2 := by
    have h := Real.sqrt_le_sqrt (show 1 + T ≤ (3 / 2 : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  have hTb : T ≤ (1 - c) ^ 2 / (144 * (Z + 1) ^ 2) :=
    hTle.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsq : ((1 - c) / (12 * (Z + 1))) ^ 2 =
      (1 - c) ^ 2 / (144 * (Z + 1) ^ 2) := by
    rw [div_pow, mul_pow]
    norm_num
  have hs : Real.sqrt T ≤ (1 - c) / (12 * (Z + 1)) := by
    have h := Real.sqrt_le_sqrt (hTb.trans_eq hsq.symm)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs' : Real.sqrt T * (12 * (Z + 1)) ≤ 1 - c := by
    rw [← le_div_iff₀ (by linarith : (0 : ℝ) < 12 * (Z + 1))]
    exact hs
  have hzT : 3 * (Real.sqrt T * Z) ≤ (1 - c) / 4 := by nlinarith
  have hfirst : Real.sqrt (1 + T) * V ≤ 3 / 2 * V :=
    mul_le_mul_of_nonneg_right hq hV0
  have hCT : C * T ≤ c * T := mul_le_mul_of_nonneg_right hCc hT.le
  rw [show C * (1 + T) = C + C * T from by ring]
  linarith

theorem lift_small_aff {T c A Z : ℝ} {Y : Type*} [NormedAddCommGroup Y]
    {A1 : ℝ → Y} (hA1 : MemLp A1 2 (timeMeasure T))
    {C2 : ℝ≥0} (hC2 : (C2 : ℝ) ≤ c)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hZ : 0 ≤ Z)
    (hA : 6 * A < 1 - c)
    (hT : 0 < T) (hTle : T ≤ affineLiftTimeHorizon c Z)
    (hnorm : ‖hA1.toLp A1‖ ≤ A + Real.sqrt T * Z) :
    (C2 : ℝ) * (1 + T) + 2 * Real.sqrt (1 + T) * ‖hA1.toLp A1‖ < 1 :=
  lift_aff_arith hc0 hc1 hZ hA hT hTle hC2 (norm_nonneg _) hnorm

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/SmallTimeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/FixedPoint.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private abbrev metricH1 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private abbrev metricH2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev metricThirdOrderSobolev (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)

private noncomputable abbrev incl32 (g : SmoothRiemannianMetric I M) :
    metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
      metricH2 (I := I) (M := M) g :=
  tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (by norm_num)

private noncomputable abbrev incl21 (g : SmoothRiemannianMetric I M) :
    metricH2 (I := I) (M := M) g →L[ℝ]
      metricH1 (I := I) (M := M) g :=
  tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (by norm_num)

private theorem clm_apply_sub_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A B : X →L[ℝ] Y) (x y : X) :
    ‖A x - B y‖ ≤ ‖A - B‖ * ‖x‖ + ‖B‖ * ‖x - y‖ := by
  rw [show A x - B y = (A - B) x + B (x - y) by
    simp only [sub_apply, map_sub]
    module]
  exact (norm_add_le _ _).trans
    (add_le_add ((A - B).le_opNorm x) (B.le_opNorm (x - y)))

noncomputable def lowerScaleForce (g : SmoothRiemannianMetric I M) :
    metricH1 (I := I) (M := M) g :=
  incl21 (I := I) (M := M) g
    (zeroStateDeTurckRemainderH2 (I := I) (M := M) g g)

theorem lowerScaleForce_eq_ccTensorToHs (g : SmoothRiemannianMetric I M) :
    lowerScaleForce (I := I) (M := M) g =
      ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
        (deTurckSmoothRemainder (I := I) g g
          (0 : SmoothCcTensor g 0 2) (by norm_num)
          (gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g)) := by
  apply TensorHs.ext
  funext i
  simp only [lowerScaleForce, incl21, zeroStateDeTurckRemainderH2,
    tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]

noncomputable def lowerScaleN
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (u : metricThirdOrderSobolev (I := I) (M := M) g) :
    metricH1 (I := I) (M := M) g :=
  lowerScaleForce (I := I) (M := M) g +
    lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (incl32 (I := I) (M := M) g u)
      (lowRadialH3 (I := I) (M := M) g ρ u) +
    lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal u
      (lowRadialHs (I := I) (M := M) g ρ
        (incl32 (I := I) (M := M) g u))

noncomputable def lowerScaleA
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (u : metricThirdOrderSobolev (I := I) (M := M) g) :
    metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
      metricH1 (I := I) (M := M) g :=
  (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (incl32 (I := I) (M := M) g u)).comp
      (radialCLM (I := I) (M := M) g (by norm_num) ρ
        (incl32 (I := I) (M := M) g u)) +
    (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal u).comp
      ((radialCLM (I := I) (M := M) g (by norm_num) ρ
        (incl32 (I := I) (M := M) g u)).comp
          (incl32 (I := I) (M := M) g))

theorem lowerScaleN_frozen
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (u : metricThirdOrderSobolev (I := I) (M := M) g) :
    lowerScaleN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal u =
      lowerScaleForce (I := I) (M := M) g +
        lowerScaleA (I := I) (M := M) g hρ.le hδ0 hδ_le hreal u u := by
  simp only [lowerScaleN, lowerScaleA, add_apply,
    ContinuousLinearMap.comp_apply]
  rw [radialCLM_h3 (I := I) (M := M) g hρ,
    radialCLM_h2 (I := I) (M := M) g hρ.le]
  module

theorem lowerScaleA_le
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (u : metricThirdOrderSobolev (I := I) (M := M) g) :
    ‖lowerScaleA (I := I) (M := M) g hρ hδ0 hδ_le hreal u‖ ≤
      ‖lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g u)‖ +
      ‖lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal u‖ := by
  let R3 :=
    radialCLM (I := I) (M := M) g (show (0 : ℝ) ≤ 3 by norm_num) ρ
      (incl32 (I := I) (M := M) g u)
  let R2 :=
    radialCLM (I := I) (M := M) g (show (0 : ℝ) ≤ 2 by norm_num) ρ
      (incl32 (I := I) (M := M) g u)
  let J := incl32 (I := I) (M := M) g
  let A2 := lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    (incl32 (I := I) (M := M) g u)
  let A1 := lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal u
  have hR3 : ‖R3‖ ≤ 1 :=
    radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR2 : ‖R2‖ ≤ 1 :=
    radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hJ : ‖J‖ ≤ 1 :=
    tensorHsInclusion_opNorm_le_one (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (by norm_num)
  have hR2J : ‖R2.comp J‖ ≤ 1 := by
    calc
      ‖R2.comp J‖ ≤ ‖R2‖ * ‖J‖ :=
        ContinuousLinearMap.opNorm_comp_le R2 J
      _ ≤ 1 * 1 :=
        mul_le_mul hR2 hJ (norm_nonneg J) zero_le_one
      _ = 1 := one_mul 1
  change ‖A2.comp R3 + A1.comp (R2.comp J)‖ ≤ ‖A2‖ + ‖A1‖
  calc
    ‖A2.comp R3 + A1.comp (R2.comp J)‖ ≤
        ‖A2.comp R3‖ + ‖A1.comp (R2.comp J)‖ :=
      norm_add_le (A2.comp R3) (A1.comp (R2.comp J))
    _ ≤ ‖A2‖ * ‖R3‖ + ‖A1‖ * ‖R2.comp J‖ :=
      add_le_add
        (ContinuousLinearMap.opNorm_comp_le A2 R3)
        (ContinuousLinearMap.opNorm_comp_le A1 (R2.comp J))
    _ ≤ ‖A2‖ * 1 + ‖A1‖ * 1 :=
      add_le_add
        (mul_le_mul_of_nonneg_left hR3 (norm_nonneg A2))
        (mul_le_mul_of_nonneg_left hR2J (norm_nonneg A1))
    _ = ‖A2‖ + ‖A1‖ := by ring

theorem lowerScaleA_aemeas
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {u : Ω → metricThirdOrderSobolev (I := I) (M := M) g}
    (hu : AEStronglyMeasurable u μ)
    (hA2 : AEStronglyMeasurable
      (fun x => lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (incl32 (I := I) (M := M) g (u x))) μ)
    (hA1 : AEStronglyMeasurable
      (fun x => lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (u x)) μ) :
    AEStronglyMeasurable
      (fun x => lowerScaleA (I := I) (M := M)
        g hρ hδ0 hδ_le hreal (u x)) μ := by
  have hv :
      AEStronglyMeasurable
        (fun x => incl32 (I := I) (M := M) g (u x)) μ :=
    (incl32 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hR3 :
      AEStronglyMeasurable
        (fun x => radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
            (incl32 (I := I) (M := M) g (u x))) μ :=
    radialCLM_aemeas (I := I) (M := M) g (by norm_num) hv
  have hR2 :
      AEStronglyMeasurable
        (fun x => radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 2 by norm_num) ρ
            (incl32 (I := I) (M := M) g (u x))) μ :=
    radialCLM_aemeas (I := I) (M := M) g (by norm_num) hv
  have hJ :
      AEStronglyMeasurable
        (fun _ : Ω => incl32 (I := I) (M := M) g) μ :=
    aestronglyMeasurable_const
  have hR2J :
      AEStronglyMeasurable
        (fun x =>
          (radialCLM (I := I) (M := M) g
            (show (0 : ℝ) ≤ 2 by norm_num) ρ
              (incl32 (I := I) (M := M) g (u x))).comp
            (incl32 (I := I) (M := M) g)) μ :=
    (ContinuousLinearMap.compL ℝ
      (metricThirdOrderSobolev (I := I) (M := M) g)
      (metricH2 (I := I) (M := M) g)
      (metricH2 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR2 hJ
  have h2 :
      AEStronglyMeasurable
        (fun x =>
          (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
            (incl32 (I := I) (M := M) g (u x))).comp
            (radialCLM (I := I) (M := M) g
              (show (0 : ℝ) ≤ 3 by norm_num) ρ
                (incl32 (I := I) (M := M) g (u x)))) μ :=
    (ContinuousLinearMap.compL ℝ
      (metricThirdOrderSobolev (I := I) (M := M) g)
      (metricThirdOrderSobolev (I := I) (M := M) g)
      (metricH1 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hA2 hR3
  have h1 :
      AEStronglyMeasurable
        (fun x =>
          (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
            (u x)).comp
            ((radialCLM (I := I) (M := M) g
              (show (0 : ℝ) ≤ 2 by norm_num) ρ
                (incl32 (I := I) (M := M) g (u x))).comp
                  (incl32 (I := I) (M := M) g))) μ :=
    (ContinuousLinearMap.compL ℝ
      (metricThirdOrderSobolev (I := I) (M := M) g)
      (metricH2 (I := I) (M := M) g)
      (metricH1 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hA1 hR2J
  refine (h2.add h1).congr ?_
  exact Filter.Eventually.of_forall fun x => by
    unfold lowerScaleA
    congr 5

private theorem lowerScaleN_sub_eq
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (u v : metricThirdOrderSobolev (I := I) (M := M) g) :
    let A2 := lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    let A1 := lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    let Ru := lowRadialH3 (I := I) (M := M) g ρ u
    let Rv := lowRadialH3 (I := I) (M := M) g ρ v
    let Su := lowRadialHs (I := I) (M := M) g ρ
      (incl32 (I := I) (M := M) g u)
    let Sv := lowRadialHs (I := I) (M := M) g ρ
      (incl32 (I := I) (M := M) g v)
    lowerScaleN (I := I) (M := M) g hρ hδ0 hδ_le hreal u -
        lowerScaleN (I := I) (M := M) g hρ hδ0 hδ_le hreal v =
      (A2 (incl32 (I := I) (M := M) g u) -
          A2 (incl32 (I := I) (M := M) g v)) Ru +
        A2 (incl32 (I := I) (M := M) g v) (Ru - Rv) +
        (A1 u - A1 v) Su + A1 v (Su - Sv) := by
  dsimp only
  simp only [lowerScaleN, sub_apply, map_sub]
  module

private theorem lowerScaleN_sub_le
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (u v : metricThirdOrderSobolev (I := I) (M := M) g) :
    let A2 := lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    let A1 := lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    let Ru := lowRadialH3 (I := I) (M := M) g ρ u
    let Rv := lowRadialH3 (I := I) (M := M) g ρ v
    let Su := lowRadialHs (I := I) (M := M) g ρ
      (incl32 (I := I) (M := M) g u)
    let Sv := lowRadialHs (I := I) (M := M) g ρ
      (incl32 (I := I) (M := M) g v)
    ‖lowerScaleN (I := I) (M := M) g hρ hδ0 hδ_le hreal u -
        lowerScaleN (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤
      (‖A2 (incl32 (I := I) (M := M) g u) -
          A2 (incl32 (I := I) (M := M) g v)‖ * ‖Ru‖ +
        ‖A2 (incl32 (I := I) (M := M) g v)‖ * ‖Ru - Rv‖) +
      (‖A1 u - A1 v‖ * ‖Su‖ + ‖A1 v‖ * ‖Su - Sv‖) := by
  dsimp only
  rw [show
    lowerScaleN (I := I) (M := M) g hρ hδ0 hδ_le hreal u -
        lowerScaleN (I := I) (M := M) g hρ hδ0 hδ_le hreal v =
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (incl32 (I := I) (M := M) g u)
            (lowRadialH3 (I := I) (M := M) g ρ u) -
        lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (incl32 (I := I) (M := M) g v)
            (lowRadialH3 (I := I) (M := M) g ρ v)) +
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal u
          (lowRadialHs (I := I) (M := M) g ρ
            (incl32 (I := I) (M := M) g u)) -
        lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v
          (lowRadialHs (I := I) (M := M) g ρ
            (incl32 (I := I) (M := M) g v))) by
      simp only [lowerScaleN]
      module]
  exact (norm_add_le _ _).trans
    (add_le_add
      (clm_apply_sub_le
        (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (incl32 (I := I) (M := M) g u))
        (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (incl32 (I := I) (M := M) g v))
        (lowRadialH3 (I := I) (M := M) g ρ u)
        (lowRadialH3 (I := I) (M := M) g ρ v))
      (clm_apply_sub_le
        (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal u)
        (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v)
        (lowRadialHs (I := I) (M := M) g ρ
          (incl32 (I := I) (M := M) g u))
        (lowRadialHs (I := I) (M := M) g ρ
          (incl32 (I := I) (M := M) g v))))

private theorem lowerScaleN_radial_le
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (u v : metricThirdOrderSobolev (I := I) (M := M) g) :
    let A2 := lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
    let A1 := lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
    ‖lowerScaleN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal u -
        lowerScaleN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v‖ ≤
      (‖A2 (incl32 (I := I) (M := M) g u) -
          A2 (incl32 (I := I) (M := M) g v)‖ * ‖u‖ +
        ‖A2 (incl32 (I := I) (M := M) g v)‖ *
          (‖u - v‖ + (1 / ρ) * max ‖u‖ ‖v‖ *
            ‖incl32 (I := I) (M := M) g u -
              incl32 (I := I) (M := M) g v‖)) +
      (‖A1 u - A1 v‖ * ρ +
        ‖A1 v‖ * ‖incl32 (I := I) (M := M) g u -
          incl32 (I := I) (M := M) g v‖) := by
  dsimp only
  have htel := lowerScaleN_sub_le (I := I) (M := M)
    g hρ.le hδ0 hδ_le hreal u v
  dsimp only at htel
  have hRu := lowRadialH3_le (I := I) (M := M) g hρ u
  have hRsub := lowRadialH3_sub (I := I) (M := M) g hρ u v
  have hSu := lowRadialHs_norm (I := I) (M := M) g hρ.le
    (incl32 (I := I) (M := M) g u)
  have hSsub :=
    (lowRadialHs_lip (I := I) (M := M) g hρ.le).dist_le_mul
      (incl32 (I := I) (M := M) g u)
      (incl32 (I := I) (M := M) g v)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hSsub
  refine htel.trans ?_
  gcongr

noncomputable def lowerScaleNBall
    (g : SmoothRiemannianMetric I M)
    {ρ δ R : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
  lowerState (I := I) (M := M) g 1 R →
      metricH1 (I := I) (M := M) g :=
  fun u =>
    lowerScaleN (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (by
        have hu := u.1
        norm_num at hu ⊢
        exact hu)

@[simp] theorem lowerScaleN_zero
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    lowerScaleN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal 0 =
      lowerScaleForce (I := I) (M := M) g := by
  simp only [lowerScaleN, map_zero, lowRadialH3_zero (I := I) (M := M) g hρ,
    lowRadialHs_zero (I := I) (M := M) g hρ.le, add_zero]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/FixedPoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/StaticForcing.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Spectral.MetricRealization

section TimeConst

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

def timeConstL2 (T : ℝ) (x : X) : timeL2 X T :=
  (memLp_const (μ := timeMeasure T) (p := 2) x).toLp _

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
theorem timeConstL2_coeFn (T : ℝ) (x : X) :
    timeConstL2 T x =ᵐ[timeMeasure T] fun _ => x :=
  MemLp.coeFn_toLp _

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
theorem norm_timeConstL2_le (T : ℝ) (x : X) :
    ‖timeConstL2 T x‖ ≤ ‖x‖ * Real.sqrt T :=
  norm_toLp_le_bd (memLp_const (μ := timeMeasure T) (p := 2) x) (norm_nonneg x)
    (Filter.Eventually.of_forall fun _ => le_rfl)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem compLpL_timeConstL2 (L : X →L[ℝ] Y) (T : ℝ) (x : X) :
    L.compLpL 2 (timeMeasure T) (timeConstL2 T x) = timeConstL2 T (L x) := by
  refine Lp.ext ?_
  have h1 := L.coeFn_compLpL (p := 2) (μ := timeMeasure T) (timeConstL2 T x)
  have h2 := timeConstL2_coeFn (X := X) T x
  have h3 := timeConstL2_coeFn (X := Y) T (L x)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  rw [ht1, ht2, ht3]

end TimeConst

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem timeL2Inclusion_const {g : SmoothRiemannianMetric I M} {τ σ : ℝ}
    (hτσ : τ ≤ σ) (T : ℝ) (x : TensorHs (I := I) (M := M) g 0 2 σ) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2) hτσ
        (timeConstL2 T x) =
      timeConstL2 T
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hτσ x) :=
  compLpL_timeConstL2 _ T x

def staticForce (g₀ g_bg : SmoothRiemannianMetric I M) (σ : ℝ) :
    TensorHs (I := I) (M := M) g₀ 0 2 σ :=
  smoothCcToTensorHs (I := I) (M := M) g₀ σ
    (deTurckRHSSection (I := I) g_bg g₀)

theorem staticForce_incl (g₀ g_bg : SmoothRiemannianMetric I M) {τ σ : ℝ}
    (hτσ : τ ≤ σ) :
    tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2) hτσ
        (staticForce (I := I) (M := M) g₀ g_bg σ) =
      staticForce (I := I) (M := M) g₀ g_bg τ :=
  tensorHsInclusion_smoothCcToTensorHs (I := I) (M := M) g₀ hτσ _

theorem staticForce_congr (g₀ g_bg : SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a = b) :
    tensorHsCongr (I := I) (M := M) g₀ 0 2 hab
        (staticForce (I := I) (M := M) g₀ g_bg a) =
      staticForce (I := I) (M := M) g₀ g_bg b := by
  cases hab
  rfl

theorem staticForcing_eq_zeroStateDeTurckRemainderH2 (g₀ g_bg : SmoothRiemannianMetric I M) :
    zeroStateDeTurckRemainderH2 (I := I) (M := M) g₀ g_bg =
      staticForce (I := I) (M := M) g₀ g_bg (2 : ℝ) := by
  refine Eq.trans (congrArg (ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ))
    (deTurckRem_zero (I := I) (M := M) g₀ g_bg _ _)) ?_
  exact TensorHs.ext (funext fun _ => rfl)

theorem lowerScaleForce_eq_static (g : SmoothRiemannianMetric I M) :
    lowerScaleForce (I := I) (M := M) g =
      staticForce (I := I) (M := M) g g (1 : ℝ) := by
  refine Eq.trans (congrArg
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
    (staticForcing_eq_zeroStateDeTurckRemainderH2 (I := I) (M := M) g g)) ?_
  exact staticForce_incl (I := I) (M := M) g g _

theorem deTurckRemainderOnLowerState_zero_eq_staticForce (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal)) :
    deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩ =
      staticForce (I := I) (M := M) g₀ g_bg ((1 : ℕ) : ℝ) :=
  deTurckRemainderOnLowerState_zero_eq_deTurckRHS (I := I) (M := M) g₀ g_bg hR hδ hreal hcore

theorem deTurckRemainderOnLowerState_zero_h1_eq_staticForce (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal)) :
    tensorHsCongr (I := I) (M := M) g₀ 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal
          ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hR.le⟩) =
      staticForce (I := I) (M := M) g₀ g_bg (1 : ℝ) := by
  refine Eq.trans (congrArg
    (fun v => tensorHsCongr (I := I) (M := M) g₀ 0 2
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) v)
    (deTurckRemainderOnLowerState_zero_eq_staticForce (I := I) (M := M) g₀ g_bg hR hδ hreal hcore)) ?_
  exact staticForce_congr (I := I) (M := M) g₀ g_bg _

def liftForceHi (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ) :
    timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ)) T :=
  timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg (2 : ℝ))

def liftForceLo (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ) :
    timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (1 : ℝ)) T :=
  timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg (1 : ℝ))

theorem timeConst_static_incl (g₀ g_bg : SmoothRiemannianMetric I M) {τ σ : ℝ}
    (hτσ : τ ≤ σ) (T : ℝ) :
    timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2) hτσ
        (timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg σ)) =
      timeConstL2 T (staticForce (I := I) (M := M) g₀ g_bg τ) := by
  rw [timeL2Inclusion_const, staticForce_incl]

theorem lift_force_incl (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ) :
    timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (by norm_num : (1 : ℝ) ≤ (2 : ℝ))
        (liftForceHi (I := I) (M := M) g₀ g_bg T) =
      liftForceLo (I := I) (M := M) g₀ g_bg T :=
  timeConst_static_incl (I := I) (M := M) g₀ g_bg _ T

theorem norm_liftForceHi_le (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    {D : ℝ} (hD : ‖staticForce (I := I) (M := M) g₀ g_bg (2 : ℝ)‖ ≤ D) :
    ‖liftForceHi (I := I) (M := M) g₀ g_bg T‖ ≤ D * Real.sqrt T :=
  (norm_timeConstL2_le T _).trans
    (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg T))

theorem norm_liftForceLo_le (g₀ g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    {D : ℝ} (hD : ‖staticForce (I := I) (M := M) g₀ g_bg (1 : ℝ)‖ ≤ D) :
    ‖liftForceLo (I := I) (M := M) g₀ g_bg T‖ ≤ D * Real.sqrt T :=
  (norm_timeConstL2_le T _).trans
    (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg T))

theorem liftForceLo_lowerScale (g : SmoothRiemannianMetric I M) (T : ℝ) :
    liftForceLo (I := I) (M := M) g g T =
      timeConstL2 T (lowerScaleForce (I := I) (M := M) g) := by
  rw [liftForceLo, lowerScaleForce_eq_static]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Lifting/StaticForcing.lean ======
