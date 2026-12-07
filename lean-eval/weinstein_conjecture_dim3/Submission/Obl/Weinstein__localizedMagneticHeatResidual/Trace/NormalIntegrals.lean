-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/NormalIntegrals.lean.
-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/NormalIntegrals.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace.NormalVolume
import Submission.Obl.Weinstein__hessianSpectralWindows.ChartIntegrals

/-! # Integration of localized columns in normalized coordinates -/

noncomputable section

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__smallCurvaturePrimitive Submission.Obl.Weinstein__framedPrimitivePairing
open MeasureTheory Set Metric
open scoped Manifold ContDiff ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integral_normalDensity (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    {p : BoxSpace} (hp : p ∈ box) (s : Set BoxSpace) (v : BoxSpace → V) :
    (∫ z in normalPoint c f i p ⁻¹' s, normalDensity c f i p z • v (normalPoint c f i p z)) =
      ∫ q in s, f.boxDensity (c.chart i) q • v q := by
  let D := normalPoint c f i p
  let d := f.boxDensity (c.chart i)
  have hdp : 0 < d p := frame_boxDensity_pos f (c.smooth i) (box_in_double hp)
  have he : MeasurableEmbedding D :=
    ((normalChange c f i hp).toHomeomorph.trans (Homeomorph.addLeft p)).measurableEmbedding
  have h := (normalPoint_measure c f i hp).setIntegral_preimage_emb he (fun q => d q • v q) s
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hdp.le] at h
  calc
    _ = ∫ z in D ⁻¹' s, (d p)⁻¹ • (d (D z) • v (D z)) := by
      congr 1
      funext z
      rw [smul_smul, mul_comm]
      rfl
    _ = (d p)⁻¹ • (d p • ∫ q in s, d q • v q) := (integral_smul ..).trans (congrArg _ h)
    _ = _ := inv_smul_smul₀ hdp.ne' _

theorem physical_normal_integral [MeasurableSpace M] [BorelSpace M] [CompleteSpace V]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (i : Fin c.size)
    {p : BoxSpace} (hp : p ∈ box) {v : M → V} (hv : Integrable v g.vol)
    (hs : ∀ x, x ∉ c.chart i '' box → v x = 0) :
    (∫ z in normalPoint c g.frame i p ⁻¹' box,
      normalDensity c g.frame i p z • v (c.chart i (normalPoint c g.frame i p z))) =
      ∫ x, v x ∂g.vol :=
  (integral_normalDensity c g.frame i hp box (v ∘ c.chart i)).trans
    (Submission.Obl.Weinstein__hessianSpectralWindows.chart_weighted_integral g i hv hs).2

end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Trace
