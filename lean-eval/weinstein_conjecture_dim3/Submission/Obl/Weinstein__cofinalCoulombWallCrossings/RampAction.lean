-- Adapted from this LOT tree, o070/x0183 at fb27250, RampAction.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, RampAction.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, RampAction.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialMeasurement
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SampledFlow
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.DrivenWork

/-! # Physical work along the prescribed sampled ramps -/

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
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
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


open CappedProfile ActionConfinement Submission.Lib.MonopoleCurve
open scoped Gradient

/-- The calibrated energy at a fixed harmonic coefficient. -/
def rampAction (n : ℕ) (μ s : ℝ) (x : C n) : ℝ :=
  familyAction g h n (1,s,μ) x + referenceOffset g h s

theorem smooth_rampAction (n : ℕ) (μ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (rampAction g h n μ)) := by
  have hs : ContDiff ℝ ∞ (fun w : ℝ × C n => (((1:ℝ),w.1,μ),w.2)) :=
    (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd
  have hc : ContDiff ℝ ∞ (fun w : ℝ × C n => referenceOffset g h w.1) := by
    unfold referenceOffset
    fun_prop
  exact ((smooth_familyAction g h n).comp hs).add hc

/-- The derivative in the coupling measures the physical contact energy
for the very same connection that occurs in the monopole equation. -/
theorem coupling_work (n : ℕ) (μ : ℝ) (x : C n) {ρ : ℝ → ℝ} {v t : ℝ} (dr : HasDerivAt ρ v t) :
    HasDerivAt (fun u => rampAction g h n μ (ρ u) x)
      (v / 2 * pairing g a (frameExterior g.frame (h+connectionForm g x.val))) t := by
  let w := fieldConfig g h 1 x.val
  have sp := no_scalar g ((mem_spatialSpace D S n x.val).mp x.property).2.1
  have eqn (s : ℝ) : rampAction g h n μ s x =
      (charge g h w - s * energy g 0 w)/2 + diracTerm g h x.val/2 + μ*trialHeight g n x := by
    have val := calibrated_action g h s x.val sp w rfl (fieldConfig_curvature g h 1 x.val)
    unfold rampAction familyAction
    simp only [sub_self,zero_mul,zero_add,one_mul]
    change CoulombAction.action g h₀ 0 s (G x.val) + μ*trialHeight g n x + referenceOffset g h s = _
    unfold criticalValue at val
    linarith only [val]
  simp_rw [eqn]
  apply (((((hasDerivAt_const t (charge g h w)).sub (dr.mul_const (energy g 0 w))).div_const 2).add_const
    (diracTerm g h x.val/2)).add_const (μ*trialHeight g n x)).congr_deriv
  change (0-v*(0 - pairing g a (frameExterior g.frame (h+connectionForm g x.val))))/2 = _
  ring

theorem rampAction_gradient (n : ℕ) (s μ : ℝ) (x : C n) :
    HasGradientAt (rampAction g h n μ s)
      (physicalGradient g h n (s,x)+μ • harmonicGradient g n x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have grad := (family_gradient g h n (1,s,μ) x).hasFDerivAt.add_const (referenceOffset g h s)
  rw [sampled_gradient] at grad
  exact grad

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)

local notation "U" => sampledFamily g h r L η n hR

/-- On a sample path the total action derivative is the contact-curvature
work minus the corrected physical and scalar dissipation. -/
theorem sample_action_derivative (t : unitInterval) (p q : Q) (s : ℝ) (x : C n) (u : ℝ) :
    let ρ := blend (r p) (r q)
    let μ := η * Real.exp (L*((t:ℝ)-1))
    let y := fun z => ((U).ramps.ramp (t,sampleTime r hr p) (t,sampleTime r hr q)).evolve () s z x
    let grad := physicalGradient g h n (ρ u,y u) + μ • harmonicGradient g n (y u)
    ‖y u‖ ≤ R → HasDerivAt (fun z => rampAction g h n μ (ρ z) (y z))
      (deriv ρ u / 2 * pairing g a (frameExterior g.frame (h+connectionForm g (y u).val)) -
        (‖grad‖^2 + ‖scalar (trialPhaseOperator g n (y u)) grad‖^2)) u := by
  intro ρ μ y grad inc
  have dr : HasDerivAt ρ (deriv ρ u) u := ((blend_smooth (r p) (r q)).differentiable (by simp) u).hasDerivAt
  exact driven_derivative ((smooth_rampAction g h n μ).differentiable (by simp))
    (trialPhaseOperator g n (y u)) dr (sample_derivative g h r L η n hR hr t p q s x u inc)
    (rampAction_gradient g h n (ρ u) μ (y u)) (coupling_work g h n μ (y u) dr)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
