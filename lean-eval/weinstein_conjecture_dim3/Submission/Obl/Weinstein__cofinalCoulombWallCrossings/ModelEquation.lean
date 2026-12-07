-- Adapted from this LOT tree, o074/x0186 at 7b8c284, ModelEquation.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ModelCoordinates
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinRampEquation
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.GalerkinRampTransport

/-! The native equation for the two-time maps of an arbitrary presented model. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FiniteMorseApproximation
open Submission.Lib.CoulombGalerkin (Wall Model)
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
open CappedProfile MorseIndex HarmonicWall
open scoped Manifold ContDiff Gradient RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M}
  {g : Background a c} {n : ℕ} {h : OneForm I (M := M)} {F : Finset ℚ}
  {L η A U κ D B : ℝ} {K : Wall A U κ} (P : Model g h F L η K D B n)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "p" => modelTransition K
local notation "e" => modelCoordinates P
local notation "j" => spatialCoordinates P.window
local notation "m" => modelCorrection P
local notation "drv" => CappedProfile.coefficients rs L η
local notation "vf" => HarmonicWall.field p (trialPhaseOperator g n) (correctedGradient g h n m)
  (trialHeight g n) (harmonicGradient g n)

def modelPath (i k : Parameter) (s : ℝ) (x : P.family.Space) (t : ℝ) : Lifted (C n) :=
  (e).symm ((P.family.ramps.ramp i k).evolve () s t x)

theorem modelPath_start (i k : Parameter) (s : ℝ) (x : P.family.Space) :
    modelPath P i k s x s = (e).symm x := by rw [modelPath,(P.family.ramps.ramp i k).refl]

theorem modelCorrection_small {b : ℝ} (sm : P.Small g b) (d : C n) (hd : ‖windowGraph g n d‖ ≤ B) :
    |m d| ≤ b ∧ ‖∇ m d‖ ≤ b ∧ ‖fderiv ℝ (∇ m) d‖ ≤ b := by
  have src := sm (j d) ((model_graph P.window d).trans_le hd)
  have eqn : m = P.morse ∘ ((j).symm).symm := rfl
  have dj := isometric_gradient (j).symm P.morse (P.morse_smooth.differentiable (by simp)) (j d)
  have d2 := isometric_morse_derivative (j).symm P.morse P.morse_smooth (j d)
  rw [← eqn,(j).symm_apply_apply] at dj d2
  rw [dj,(j).symm.norm_map]
  exact ⟨src.1,src.2.1,d2.trans src.2.2⟩

set_option maxHeartbeats 900000 in
theorem modelPath_derivative (i k : Parameter) (s : ℝ) (x : P.family.Space) (t : ℝ) :
    let y := modelPath P i k s x
    HasDerivAt y (P.cap (e (y t)) • vf (blend (drv i) (drv k) t,y t)) t := by
  intro y
  let path := fun u => (P.family.ramps.ramp i k).evolve () s u x
  have rep (u : ℝ) : e (y u) = path u := (e).apply_symm_apply _
  have coord (u : ℝ) : P.coord (path u) = ((y u).fst,j (y u).snd) := by
    rw [← rep,coord_native]
  have coord' (u : ℝ) : P.coord ((P.family.ramps.ramp i k).evolve () s u x) =
      ((y u).fst,j (y u).snd) := coord u
  let f := fun v => Submission.Lib.CoulombGalerkin.ramp
    (P.family.action L i (P.coord.symm ((y t).fst,v)))
    (P.family.action L k (P.coord.symm ((y t).fst,v))) t
  let q := blend (drv i) (drv k) t
  let w := drivenSpatialGradient g h n p m q (y t).fst (y t).snd
  have native (l : Parameter) (d : C n) :
      P.family.action L l (P.coord.symm ((y t).fst,j d)) =
        FlowCoordinates.action (wallBase g h rs n p m) (wallHeight g η n) L l (WithLp.toLp 2 ((y t).fst,d)) :=
    model_action P l (WithLp.toLp 2 ((y t).fst,d))
  have grad : ∇ f (j (y t).snd) = j w := by
    apply gradient_in_ortho_coordinates
    have df := native_blend_gradient g h rs L η n p m (modelCorrection_smooth P) i k t (y t).fst (y t).snd
    apply df.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun d => congrArg₂ (fun a b : ℝ => blend a b t) (native i d) (native k d)
  let cap := P.cap (e (y t))
  let v := vf (q,y t)
  have c := downward_components p (trialPhaseOperator g n (y t).snd) (trialHeight g n) (y t)
    (correctedGradient g h n m (q,(y t).snd)) (harmonicGradient g n (y t).snd)
  have cv₁ : v.fst = HarmonicWall.velocity A (K.profile (trialHeight g n (y t).snd)) (y t).fst := c.1
  have cv₂ : v.snd = -tangent (trialPhaseOperator g n (y t).snd) w := c.2
  obtain ⟨ds,dd⟩ := P.ode i k s x t
  change HasDerivAt (fun u => (P.coord (path u)).1) _ t at ds
  change HasDerivAt (fun u => (P.coord (path u)).2) _ t at dd
  dsimp only at ds dd
  change HasDerivAt (fun u => (P.coord (path u)).1)
    (-P.cap (path t)*(A*((P.coord (path t)).1^2-1)+K.profile (P.window.height (P.coord (path t)).2))) t at ds
  simp only [coord] at ds
  rw [model_height,← rep t] at ds
  have ds' : HasDerivAt (fun u => (y u).fst) (cap • v).fst t := by
    apply ds.congr_deriv
    change -cap * _ = cap * v.fst
    rw [cv₁,HarmonicWall.velocity,neg_mul,mul_neg]
  change HasDerivAt (fun u => (P.coord (path u)).2) (-P.cap (path t) • _) t at dd
  simp only [coord,coord'] at dd
  change HasDerivAt (fun u => j (y u).snd)
    (-P.cap (path t) • (∇ f (j (y t).snd) + P.window.phaseMap (j (y t).snd)
      ((P.window.phaseMap (j (y t).snd)).adjoint (∇ f (j (y t).snd))))) t at dd
  rw [grad,← tangent_in_ortho_coordinates j (exactCoordinates P.window) _ _
    (model_phase P.window (y t).snd),← map_smul,← rep t] at dd
  have dd' := (j).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t dd
  change HasDerivAt (fun u => (j).symm (j (y u).snd)) ((j).symm (j (-cap • tangent _ w))) t at dd'
  simp only [(j).symm_apply_apply] at dd'
  have dv : HasDerivAt (fun u => (y u).snd) (cap • v).snd t := by
    apply dd'.congr_deriv
    change _ = cap • v.snd
    rw [cv₂,smul_neg,neg_smul]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (C n)).symm.hasFDerivAt.comp_hasDerivAt t (ds'.prodMk dv)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
