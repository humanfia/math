-- Adapted from this LOT tree, o060 at f6e9829, TrialSpectralCounts.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialDegreeBand
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGap

/-! # Measuring the two ends of the frozen grading band at spectral thresholds -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open VariationHilbert GaugeInertia MorseIndex TrialForms Set Module
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

theorem compression_shift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : End ℝ V) (s : ℝ) (K : Submodule ℝ V) [FiniteDimensional ℝ K] :
    compression (A+s • LinearMap.id) K = compression A K + s • LinearMap.id := by
  ext1 v
  apply Subtype.ext
  change K.starProjection (A v + s • (v:V)) = K.starProjection (A v) + s • (v:V)
  rw [map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr v.property]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock

/-- Both endpoint counts use the same compressed unshifted Hessian at the
positive and negative defect thresholds. -/
theorem degree_band_thresholds (r δ : ℝ) (k : ℕ) (z : ℤ) :
    let W := spatialSpace D S k
    let T := transverseSpace D S (rawPhase g hu) k
    let ref := below (compression (D).op W) 0 - (if u.spinor = 0 then 0 else 1)
    let A := compression (operator g hu r 1) T
    degreeBand g r u k δ z ↔ ref - below A δ ≤ z ∧ z ≤ ref - below A (-δ) := by
  simpa only [shiftedOperator,compression_shift,CoulombGap.count_add_scalar,neg_neg] using
    degree_band_iff g hu r δ k z

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
