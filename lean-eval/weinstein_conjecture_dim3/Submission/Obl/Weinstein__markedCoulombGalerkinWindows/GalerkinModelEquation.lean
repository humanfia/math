-- Adapted from this LOT tree, o070/x0184 at b2144f6, GalerkinModelEquation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinRampEquation

/-! The two global ramp equations for the represented, marked Coulomb block. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex CappedProfile HarmonicWall Module
open scoped Manifold ContDiff Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q)
  (L η : ℝ) (n : ℕ) {A R κ : ℝ} (p : Transition A R κ)
  (b : ℝ × InvariantMorse.Coeff (realModes g n) (complexModes g n)) (B outer : ℝ)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "j" => spatialOrtho g n
local notation "fc" => wallCoordinates g n
local notation "vcoord" => presentedCoordinates g n
local notation "P" => markedBlockFamily g h r hr L η n p b B outer
local notation "W" => presentedWindow g n
local notation "m" => physicalMorse g n b
local notation "drive" => coefficients r L η
local notation "naction" => FlowCoordinates.action (wallBase g h r n p m) (wallHeight g η n) L
local notation "U" => wallFamily g h r L η n p m (smooth_physicalMorse g n b) (graphCut_nonneg B)

set_option maxHeartbeats 1000000 in
/-- The marked finite family satisfies the two global equations in the shared window.
The action derivative is taken along the spatial slice at the current scalar coordinate. -/
theorem presented_ramp_ode
    (i k : Parameter) (s : ℝ) (x : (P).Space) (t : ℝ) :
    let path := fun u => ((P).ramps.ramp i k).evolve () s u x
    let y := vcoord (path t)
    let J := (W).phaseMap y.2
    let w : CoulombGalerkin.Modes (W).spatialRank := gradient (fun v => CoulombGalerkin.ramp ((P).action L i ((vcoord).symm (y.1,v)))
      ((P).action L k ((vcoord).symm (y.1,v))) t) y.2
    HasDerivAt (fun u => (vcoord (path u)).1)
      (-(presentedCap g n B (path t)) * (A*(y.1^2-1) + p.k ((W).height y.2))) t ∧
    HasDerivAt (fun u => (vcoord (path u)).2)
      (-(presentedCap g n B (path t)) • (w + J (J.adjoint w))) t := by
  intro path y J w
  let X := fun v => ((U).ramps.ramp i k).evolve () s v ((fc).symm x)
  have coords (v : ℝ) : vcoord (path v) = ((X v).fst,j (X v).snd) :=
    presentedCoordinates_apply g n (X v)
  have cut := presentedCap_apply g n B (X t)
  change presentedCap g n B (path t) = _ at cut
  let F := fun v : CoulombGalerkin.Modes (finrank ℝ (C n)) =>
    CoulombGalerkin.ramp ((P).action L i ((vcoord).symm ((X t).fst,v)))
      ((P).action L k ((vcoord).symm ((X t).fst,v))) t
  have act (i : Parameter) (z : ℝ) (d : C n) :
      (P).action L i ((vcoord).symm (z,j d)) = naction i (WithLp.toLp 2 (z,d)) := by
    rw [presentedCoordinates_symm,(j).symm_apply_apply]
    apply FlowCoordinates.coordinate_action
  let nativeAction := fun d : C n => blend (naction i (WithLp.toLp 2 ((X t).fst,d)))
    (naction k (WithLp.toLp 2 ((X t).fst,d))) t
  have acted : F = nativeAction ∘ (j).symm := by
    funext v
    obtain ⟨d,rfl⟩ := (j).surjective v
    simp only [F,nativeAction,act,galerkin_ramp,Function.comp_apply,(j).symm_apply_apply]
  let v := drivenSpatialGradient g h n p m (blend (drive i) (drive k) t) (X t).fst (X t).snd
  have grad : gradient F (j (X t).snd) = j v := by
    rw [acted]
    exact (isometric_gradient_at (j) (native_blend_gradient g h r L η n p m
      (smooth_physicalMorse g n b) i k t (X t).fst (X t).snd)).gradient
  have native := global_wall_equation g h r L η n p m (smooth_physicalMorse g n b)
    (graphCut_nonneg B) i k s ((fc).symm x) t
  dsimp only [w,J,y]
  simp only [coords,cut,presented_height]
  refine ⟨native.1,?_⟩
  apply ((j).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t native.2).congr_deriv
  change j ((-RegularizedFlow.cutoff (|B|+2) (graphCut_nonneg B) (X t)) •
    tangent (trialPhaseOperator g n (X t).snd) v) =
    _ • (gradient F (j (X t).snd) + (coordinatePhase g n (j (X t).snd))
      ((coordinatePhase g n (j (X t).snd)).adjoint (gradient F (j (X t).snd))))
  rw [map_smul,grad,coordinate_tangent]
  rfl


end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
