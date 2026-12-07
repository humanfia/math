-- Adapted from this LOT tree, o070/x0183 at fb27250, SampleTrajectory.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, SampleTrajectory.lean.
-- Adapted from this LOT tree, o060/x0156 at e7784ef, SampleTrajectory.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredSlab

/-! # Measured temporal slabs for the sampled finite flow -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)


local notation "X" => exactSpace D S

open CappedProfile Submission.Lib.FiniteMorseApproximation

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)

local notation "U" => sampledFamily g h r L η n hR
local notation "a₀" => coefficients r L η

/-- The physical orbit starting at time zero on the ordered sample ramp. -/
def samplePath (t : unitInterval) (p q : Q) (x : C n) (u : ℝ) : C n :=
  ((U).ramps.ramp (t,sampleTime r hr p) (t,sampleTime r hr q)).evolve () 0 u x

theorem smooth_samplePath (t : unitInterval) (p q : Q) (x : C n) :
    ContDiff ℝ ∞ (samplePath g h r hr L η n hR t p q x) := by
  let b : Parameter := (t,sampleTime r hr p)
  let c : Parameter := (t,sampleTime r hr q)
  let f := downward (trialPhaseOperator g n) (familyGradient g h n)
  have hf : ContDiff ℝ ∞ f := smooth_downward _ (smooth_familyGradient g h n)
  have hf' : ContDiff ℝ ∞ (fun z : ℝ × C n => RegularizedFlow.truncated f R hR
      (blend (a₀ b) (a₀ c) z.1,z.2)) :=
    (RegularizedFlow.smooth_truncated hf hR).comp (((blend_smooth _ _).comp contDiff_fst).prodMk contDiff_snd)
  exact RegularizedFlow.path_smooth hf' ((U).derivative b c 0 x)

def rampGradient (μ : ℝ) (ρ : ℝ → ℝ) (d : ℝ → C n) (u : ℝ) : C n :=
  physicalGradient g h n (ρ u,d u) + μ • harmonicGradient g n (d u)

theorem smooth_rampGradient (μ : ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {d : ℝ → C n} (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (rampGradient g h n μ ρ d) :=
  ((smooth_physicalGradient g h n).comp (hρ.prodMk hd)).add ((contDiff_const (c := μ)).smul ((smooth_harmonic g n).comp hd))

private theorem smooth_scalar_curve {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (K : V →L[ℝ] W →L[ℝ] V) {d v : ℝ → V} (hd : ContDiff ℝ ∞ d) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun u => scalar (K (d u)) (v u)) := by
  let adj : (W →L[ℝ] V) →L[ℝ] (V →L[ℝ] W) := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ (fun u => K (d u)) := K.contDiff.comp hd
  have ha : ContDiff ℝ ∞ (fun u => (K (d u)).adjoint) := adj.contDiff.comp hL
  exact (ha.clm_apply hv).neg

theorem smooth_trial_scalar {d v : ℝ → C n} (hd : ContDiff ℝ ∞ d) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun u => scalar (trialPhaseOperator g n (d u)) (v u)) :=
  smooth_scalar_curve (trialPhaseOperator g n) hd hv

open scoped Interval

/-- The physical slab comparison on the prescribed finite ramp, conditional only on
the confinement and size estimates for the orbit in question. -/
theorem sample_slab (m : ℕ) (K : ℝ) (t : unitInterval) (p q : Q) (x : C n) :
    let ρ := blend (r p) (r q)
    let μ := η * Real.exp (L*((t:ℝ)-1))
    let d := samplePath g h r hr L η n hR t p q x
    let v := rampGradient g h n μ ρ d
    let T := (m:ℝ)+1
    (∀ u, ‖d u‖ ≤ R) →
    (∀ u ∈ Icc (-T) T, ∀ y, realPair (field g (d u).val y).2.1 (field g (d u).val y).2.1 ≤ K) →
    (∫ u in -T..T, ‖velocityDomain g n (d u) (v u)‖^2) ≤ K →
    (∀ u ∈ Icc (-T) T,
      ‖monopoleResidual g h₀ 0 (G (d u).val,ρ u)-smoothAsLp g (velocityDomain g n (d u) (v u))‖^2 ≤
        accuracy m/(2*T)) →
    ∃ b ∈ slabGains g h ρ K m, rampAction g h n μ (ρ 1) (d 1) ≤ rampAction g h n μ (ρ 0) (d 0)+b := by
  intro ρ μ d v T inside spin budget defect
  let z := fun u => scalar (trialPhaseOperator g n (d u)) (v u)
  have hd := smooth_samplePath g h r hr L η n hR t p q x
  have hv := smooth_rampGradient g h n μ (blend_smooth (r p) (r q)) hd
  exact realized_slab g h n m ρ (blend_smooth _ _) d v z hd hv.continuous
    (smooth_scalar_curve (trialPhaseOperator g n) hd hv) (fun _ => rfl)
    (fun u => sample_derivative g h r L η n hR hr t p q 0 x u (inside u)) K
    (fun u => rampAction g h n μ (ρ u) (d u))
    (fun u _ => sample_action_derivative g h r hr L η n hR t p q 0 x u (inside u))
    spin budget defect

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
