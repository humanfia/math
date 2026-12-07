-- Adapted from this LOT tree, o070/x0171 at fc0550e, GalerkinRampEquation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinCoordinates

/-! The cap-multiplied ODE and the physical derivative of the entire endpoint action. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex MeasureTheory Module Set CappedProfile HarmonicWall
open scoped Manifold ContDiff Gradient RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 260000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) {Q : Type*} [Fintype Q] (r : Q → ℝ) (L η : ℝ) (n : ℕ)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "j" => spatialOrtho g n
local notation "fc" => wallCoordinates g n
local notation "samples" => coefficients r L η
local notation "Ht" => trialHeight g n

variable {A R κ : ℝ} (p : Transition A R κ) (m : spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n → ℝ) (hm : ContDiff ℝ ∞ m)
local notation "action" => FlowCoordinates.action (wallBase g h r n p m) (wallHeight g η n) L

-- Adapted from this LOT tree, o070/x0171, StabilizedIsolation.lean at 343d6cf.
private theorem wall_action_raw (i : Parameter) :
    action i = fun x => liftedAction p (fun d => familyAction g h n (samples i) d + m d) Ht x +
      sampleOffset g h r i.2 := by
  funext x
  unfold FlowCoordinates.action wallBase wallHeight liftedAction familyAction CappedProfile.coefficients
  ring

def drivenSpatialGradient (q : Driver) (s : ℝ) (d : C n) : C n :=
  correctedGradient g h n m (q,d) + ((s+2)*deriv p.k (Ht d)) • harmonicGradient g n d

include hm in
theorem native_blend_gradient (i k : Parameter) (t s : ℝ) (d : C n) :
    HasGradientAt (fun v => blend (action i (WithLp.toLp 2 (s,v))) (action k (WithLp.toLp 2 (s,v))) t)
      (drivenSpatialGradient g h n p m (blend (samples i) (samples k) t) s d) d := by
  let q := blend (samples i) (samples k) t
  let c := blend (sampleOffset g h r i.2) (sampleOffset g h r k.2) t
  let f (v : C n) := familyAction g h n q v + m v + c
  have db := correction_gradient (family_gradient g h n q d) (hm.differentiable (by simp) d)
  have df : HasGradientAt f (correctedGradient g h n m (q,d)) d := db.hasFDerivAt.add_const c
  have grad := wall_slice_gradient p s df (gradient_trialHeight g n d)
  apply grad.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro v
  simp only [wall_action_raw]
  change blend (familyAction g h n (samples i) v + m v + potential A (p.k (Ht v)) s + sampleOffset g h r i.2)
    (familyAction g h n (samples k) v + m v + potential A (p.k (Ht v)) s + sampleOffset g h r k.2) t =
    familyAction g h n q v + m v + c + potential A (p.k (Ht v)) s
  rw [show familyAction g h n q v = _ from familyAction_blend g h n (samples i) (samples k) t v]
  simp only [c,blend,smul_eq_mul]
  ring

variable {B : ℝ} (hB : 0 ≤ B)
local notation "U" => wallFamily g h r L η n p m hm hB

theorem global_wall_equation (i k : Parameter) (s : ℝ) (x : Lifted (C n)) (t : ℝ) :
    let path := fun u => ((U).ramps.ramp i k).evolve () s u x
    let y := path t
    let w := drivenSpatialGradient g h n p m (blend (samples i) (samples k) t) y.fst y.snd
    let cap := RegularizedFlow.cutoff B hB y
    HasDerivAt (fun u => (path u).fst) (-cap*(A*(y.fst^2-1)+p.k (Ht y.snd))) t ∧
    HasDerivAt (fun u => (path u).snd) (-cap • tangent (trialPhaseOperator g n y.snd) w) t := by
  intro path y w cap
  let q := blend (samples i) (samples k) t
  let F := HarmonicWall.field p (trialPhaseOperator g n) (correctedGradient g h n m) Ht (harmonicGradient g n) (q,y)
  have native : HasDerivAt path (cap • F) t := (U).derivative i k s x t
  have dr := downward_components p (trialPhaseOperator g n y.snd) Ht y
    (correctedGradient g h n m (q,y.snd)) (harmonicGradient g n y.snd)
  have fs : F.fst = HarmonicWall.velocity A (p.k (Ht y.snd)) y.fst := dr.1
  have fv : F.snd = -tangent (trialPhaseOperator g n y.snd) w := dr.2
  constructor
  · apply ((WithLp.fstL 2 ℝ ℝ (C n)).hasFDerivAt.comp_hasDerivAt t native).congr_deriv
    change cap * F.fst = _
    rw [fs]
    unfold HarmonicWall.velocity
    ring
  · apply ((WithLp.sndL 2 ℝ ℝ (C n)).hasFDerivAt.comp_hasDerivAt t native).congr_deriv
    change cap • F.snd = _
    rw [fv,smul_neg,neg_smul]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
