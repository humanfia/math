-- Adapted from this LOT tree, o070/x0182 at febcd2a, NativeHarmonicReadout.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TrialHarmonicObservation

/-! # Continuous harmonic measurements of native finite trajectories -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Filter MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S

open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard

local notation "Ω" => LinearMap.range (harmonicDomain g)
local notation "F" => physicalEquiv g
local notation "j" => spatialInclusion D S F

local instance harmonicFinite : FiniteDimensional ℝ Ω := by
  let := finite_harmonic g
  exact Module.Finite.range _

/-- A single measured harmonic coordinate for all the finite spatial windows. -/
def harmonicRead : SectionL2 g →L[ℝ] Ω := (includeWindow F Ω).adjoint

theorem harmonicRead_test (v : Domain g) :
    harmonicRead g (smoothAsLp g v) = (Ω).orthogonalProjectionOnto v := by
  apply ext_inner_right ℝ
  intro q
  have e := (Ω).starProjection_inner_eq_zero v q.val q.property
  rw [inner_sub_left] at e
  change ⟪(includeWindow F Ω).adjoint (smoothAsLp g v),q⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪smoothAsLp g v,F (q.val : L2 g)⟫ = _
  rw [←physicalEquiv_coe g v,(F).inner_map_map,Completion.inner_coe]
  exact sub_eq_zero.mp e

/-- The entire continuum harmonic space occurs at every cutoff, even zero. -/
theorem harmonic_in_every_window (n : ℕ) (q : Ω) :
    ∃ b : trialHarmonic g n, b.val.val = q.val := by
  obtain ⟨v,ev⟩ := q.property
  let w := harmonicDomain g v
  have zero : (D).op w = 0 := (trial_reference_hessian g w).trans (referenceHessian_harmonic g v)
  have band : w ∈ space D n := Submodule.subset_span ⟨(0:ℝ),by change |(0:ℝ)| ≤ n; simp,
    zero.trans (zero_smul ℝ w).symm⟩
  have scalar : S w = 0 := by
    apply field_injective g
    rfl
  have hw := (mem_spatialSpace D S n w).mpr ⟨band,scalar,by rw [zero,map_zero]⟩
  exact ⟨⟨⟨w,hw⟩,zero,fun _ => rfl⟩,ev⟩

/-- Compressing to a grading window leaves the harmonic readout exactly unchanged. -/
theorem native_harmonic_projection (n : ℕ) (d : C n) :
    (harmonicRead g (j n d)).val = ((trialHarmonic g n).orthogonalProjectionOnto d).val.val := by
  let k := (trialHarmonic g n).orthogonalProjectionOnto d
  obtain ⟨b,hb⟩ := native_harmonic_column g n k.val k.property
  have mem : k.val.val ∈ Ω := ⟨b,hb⟩
  have m : j n d = smoothAsLp g d.val := physicalEquiv_coe g _
  rw [m,harmonicRead_test]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero mem
  intro v hv
  obtain ⟨w,ew⟩ := harmonic_in_every_window g n ⟨v,hv⟩
  have eqn := (trialHarmonic g n).starProjection_inner_eq_zero d w.val w.property
  change ⟪d.val-k.val.val,w.val.val⟫ = 0 at eqn
  exact (congrArg (fun z : Domain g => ⟪d.val-k.val.val,z⟫) ew).symm.trans eqn

theorem native_height_read (n : ℕ) (d : C n) :
    trialHeight g n d = HarmonicPenalty.height (harmonicRead g (j n d)) := by
  have h := congrArg norm (native_harmonic_projection g n d)
  change Real.sqrt (1+‖((trialHarmonic g n).orthogonalProjectionOnto d).val.val‖^2) =
    Real.sqrt (1+‖(harmonicRead g (j n d)).val‖^2)
  rw [h]

theorem native_force_read (n : ℕ) (d : C n) :
    (harmonicGradient g n d).val = (HarmonicPenalty.force (harmonicRead g (j n d))).val := by
  change (trialHeight g n d)⁻¹ • ((trialHarmonic g n).orthogonalProjectionOnto d).val.val =
    (HarmonicPenalty.height (harmonicRead g (j n d)))⁻¹ • (harmonicRead g (j n d)).val
  rw [native_height_read,native_harmonic_projection]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
