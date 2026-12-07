-- Adapted from this LOT tree, o060 at f6e9829, TrialDegreeBand.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialForms
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialInertia

/-! # The frozen trial grading interval as three finite spectral counts -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open VariationHilbert GaugeInertia MorseIndex TrialForms
open Set Module MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock

omit [I.Boundaryless] in
/-- On any finite smooth subspace the physical negative dimension equals
the negative spectral count of the orthogonally compressed shifted operator. -/
theorem compressed_dimension (r t σ : ℝ) (K : Submodule ℝ (Domain g)) [FiniteDimensional ℝ K] :
    (negativeDimension (K.map (field g) : Set (M → Variation)) (shiftedForm g r u t σ) : ℤ) =
      below (compression (shiftedOperator g hu r t σ) K) 0 := by
  let e := (field g).comp K.subtype
  have inj : Function.Injective e := (field_injective g).comp Subtype.val_injective
  have hr : (e.range : Set (M → Variation)) = (K.map (field g) : Set _) := by
    rw [show e.range = K.map (field g) by rw [LinearMap.range_comp,K.range_subtype]]
  rw [compression_count _ K (shifted_symmetric g hu r t σ)]
  exact_mod_cast TrialInertia.of_coordinates e inj _ hr _ ((energy (shiftedOperator g hu r t σ)).restrict K)
    (fun v => shifted_field g hu r t σ v.val)

/-- The interval in the observation is exactly the reference spatial index
minus the two endpoint transverse indices, with the single free-phase shift. -/
theorem degree_band_iff (r δ : ℝ) (k : ℕ) (z : ℤ) :
    let W := spatialSpace D S k
    let T := transverseSpace D S (rawPhase g hu) k
    let ref := below (compression (D).op W) 0 - (if u.spinor = 0 then 0 else 1)
    degreeBand g r u k δ z ↔ ref - below (compression (shiftedOperator g hu r 1 (-δ)) T) 0 ≤ z ∧
      z ≤ ref - below (compression (shiftedOperator g hu r 1 δ) T) 0 := by
  let W := spatialSpace D S k
  let T := transverseSpace D S (rawPhase g hu) k
  have base := compressed_dimension g hu r 0 0 W
  have lower := compressed_dimension g hu r 1 (-δ) T
  have upper := compressed_dimension g hu r 1 δ T
  dsimp only [W] at base
  rw [columns_image g hu r k] at base
  simp only [shiftedOperator,zero_smul,add_zero,reference_eq] at base
  dsimp only [T] at lower upper
  rw [transverse_image g hu r k] at lower upper
  dsimp only [degreeBand]
  rw [base,lower,upper]

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
