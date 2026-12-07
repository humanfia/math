-- Adapted from this LOT tree, o070/x0183 at fb27250, TrialHarmonicObservation.lean.
-- Adapted from this LOT tree, o060/x0156 at 8b7f673, TrialHarmonicObservation.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ContinuumExactVelocity
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.HarmonicForce

/-! # One pointwise magnetic-force bound on every native harmonic window -/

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
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S

open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard

/-- Each native harmonic column is an actual smooth physical harmonic connection
with exactly the same measured norm. -/
theorem native_harmonic_column (n : ℕ) (v : C n) (hv : v ∈ trialHarmonic g n) :
    ∃ b : harmonicSpace g, harmonicDomain g b = v.val := by
  let B : C(M,Fin 3 → ℝ) := ⟨fun x => (field g v.val x).1,(field_smooth g v.val).continuous.fst⟩
  have sb : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B := formPart.contDiff.contMDiff.comp (field_smooth g v.val)
  have scalar := no_scalar g ((mem_spatialSpace D S n v.val).mp v.property).2.1
  have core : formDomain g B sb = v.val := by
    apply field_injective g
    funext x
    change ((field g v.val x).1,(0:Spinor),(0:ℝ)) = field g v.val x
    exact Prod.ext rfl (Prod.ext (hv.2 x).symm (scalar x).symm)
  have mem : B ∈ harmonicSpace g := (harmonic_iff_reference_zero g B sb).mpr (by
    rw [core,← trial_reference_hessian]
    exact hv.1)
  exact ⟨⟨B,mem⟩,core⟩

theorem native_harmonic_bound :
    ∃ B ≥ (0:ℝ), ∀ n (v : C n), v ∈ trialHarmonic g n → ∀ x i,
      |(field g v.val x).1 i| ≤ B*‖v‖ := by
  obtain ⟨B,hB,bound⟩ := HarmonicForce.pointwise_bound g
  refine ⟨B,hB,fun n v hv x i => ?_⟩
  obtain ⟨b,eqn⟩ := native_harmonic_column g n v hv
  have coord (j : Fin 3) : b.val x j = (field g v.val x).1 j :=
    congrArg (fun w : Domain g => (field g w x).1 j) eqn
  have cap := bound b x
  simp only [coord,eqn] at cap
  exact (Finset.single_le_sum (f := fun j => |(field g v.val x).1 j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)).trans cap

/-- The coefficient can be chosen before the cutoff. The normalized physical
gradient then has the prescribed magnetic bound on the full trial space. -/
theorem harmonic_coefficient {δ : ℝ} (hδ : 0 < δ) :
    ∃ b > (0:ℝ), ∀ n (d : C n) (μ : ℝ), |μ| ≤ b → ∀ x i,
      |(field g (μ • (harmonicGradient g n d).val) x).1 i| ≤ δ := by
  obtain ⟨B,hB,cap⟩ := native_harmonic_bound g
  let b := δ/(1+B)
  have pos : 0 < 1+B := by positivity
  refine ⟨b,div_pos hδ pos,fun n d μ hμ x i => ?_⟩
  have mem : harmonicGradient g n d ∈ trialHarmonic g n :=
    (HarmonicPenalty.force ((trialHarmonic g n).orthogonalProjectionOnto d)).property
  have ub := (cap n _ mem x i).trans ((mul_le_mul_of_nonneg_left (harmonic_norm g n d) hB).trans_eq (mul_one _))
  change |μ * (field g (harmonicGradient g n d).val x).1 i| ≤ δ
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (ub.trans (by linarith : B ≤ 1+B)) (abs_nonneg μ)).trans
    ((le_div_iff₀ pos).mp hμ)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
