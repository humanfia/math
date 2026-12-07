-- Adapted from this LOT tree, o070/x0183 at fb27250, MeasuredSlab.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, MeasuredSlab.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, MeasuredSlab.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TemporalGain
import Submission.Lib.FiniteMorseApproximation.Measurements

/-! # A finite temporal witness for the frozen slab-gain measurement -/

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


open Submission.Lib.FiniteMorseApproximation
open scoped Interval

/-- An actual physical finite orbit supplies a single smooth temporal witness
for the spinor bound, kinetic cost, residual tolerance, and action gain. -/
theorem realized_slab (n m : ℕ) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (d v : ℝ → C n) (z : ℝ → X n) (hd : ContDiff ℝ ∞ d) (cv : Continuous v) (hz : ContDiff ℝ ∞ z)
    (scalar_eq : ∀ t, z t = scalar (trialPhaseOperator g n (d t)) (v t))
    (dx : ∀ t, HasDerivAt d (-tangent (trialPhaseOperator g n (d t)) (v t)) t)
    (K : ℝ) (A : ℝ → ℝ)
    (der : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt A
      (deriv ρ t / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (d t).val)) -
        (‖v t‖^2+‖z t‖^2)) t)
    (spin : ∀ t ∈ Icc (-((m:ℝ)+1)) ((m:ℝ)+1), ∀ p,
      realPair (field g (d t).val p).2.1 (field g (d t).val p).2.1 ≤ K)
    (budget : (∫ t in -((m:ℝ)+1)..((m:ℝ)+1), ‖velocityDomain g n (d t) (v t)‖^2) ≤ K)
    (defect : ∀ t ∈ Icc (-((m:ℝ)+1)) ((m:ℝ)+1),
      ‖monopoleResidual g h₀ 0 (G (d t).val,ρ t)-smoothAsLp g (velocityDomain g n (d t) (v t))‖^2 ≤
        accuracy m/(2*((m:ℝ)+1))) :
    ∃ b ∈ slabGains g h ρ K m, A 1 ≤ A 0+b := by
  let T := (m:ℝ)+1
  have hT : 0 < T := by dsimp only [T]; positivity
  have ord : -T ≤ T := neg_le_self hT.le
  obtain ⟨Q,u,eqn,kin⟩ := trajectory_kinetic g h n d v z hd hz scalar_eq dx
  refine ⟨u.gain g ρ,?_,temporal_gain_bound g h n ρ hρ d v z cv hz.continuous scalar_eq dx Q u eqn A der⟩
  refine ⟨u.B,u.Φ,u.smoothB,u.smoothΦ,?_,?_,?_,rfl⟩
  · intro t ht p
    have spinor := congrArg (fun w : Variation => w.2.1) (congrFun eqn (t,p))
    change Q.rotate u.Φ (t,p) = (field g (d t).val p).2.1 at spinor
    rw [← Q.rotate_length u.Φ (t,p),spinor]
    exact spin t ht p
  · change (∫ t in -T..T, ∫ p, u.kinetic (t,p) ∂g.vol) ≤ K
    simpa only [kin] using budget
  · let f := SlabApproximation.density g (SlabApproximation.defect g h ρ u)
    have cf : Continuous f := SlabApproximation.density_cont g (SlabApproximation.defect_cont g h hρ.continuous u)
    change (∫ t in -T..T, f t) ≤ accuracy m
    have mono := intervalIntegral.integral_mono_on (μ := volume) (a := -T) (b := T) ord
      (cf.intervalIntegrable ..) (f := f) (g := fun _ => accuracy m / (2*T)) (intervalIntegrable_const)
      (fun t ht => (temporal_defect_bound g h n ρ d z (v t) t (scalar_eq t) (dx t) Q u eqn).trans (defect t ht))
    rw [intervalIntegral.integral_const,smul_eq_mul] at mono
    have factor : (T - -T)*(accuracy m / (2*T)) = accuracy m := by
      field_simp [hT.ne']
      ring
    simpa only [factor] using mono

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
