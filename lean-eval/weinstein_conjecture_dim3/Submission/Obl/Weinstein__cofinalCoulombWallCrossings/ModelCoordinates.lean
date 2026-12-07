-- Adapted from this LOT tree, o074/x0186 at 7b8c284, ModelCoordinates.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WindowComparison
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinWindow
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinActionFormula
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.StabilizedCost

/-! Pull a presented model back to the scalar and spatial Hilbert coordinates. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation
open Submission.Lib.CoulombGalerkin (Window Modes Model Wall)
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
open MorseIndex HarmonicWall CappedProfile Set
open scoped Manifold ContDiff Gradient RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M}
  {g : Background a c} {n : ℕ}

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "X" => exactSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)

def spatialCoordinates (W : Window g n) : C n ≃ₗᵢ[ℝ] Modes W.spatialRank :=
  (spatialOrtho g n).trans (compareWindows (presentedWindow g n) W).spatial

def exactCoordinates (W : Window g n) : X n ≃ₗᵢ[ℝ] Modes W.exactRank :=
  (exactOrtho g n).trans (compareWindows (presentedWindow g n) W).exactModes

variable (W : Window g n)

theorem model_field (d : C n) : W.field (spatialCoordinates W d) = field g d.val := by
  change W.field ((compareWindows (presentedWindow g n) W).spatial (spatialOrtho g n d)) = _
  refine ((compareWindows (presentedWindow g n) W).field_eq (spatialOrtho g n d)).trans ?_
  change field g ((spatialOrtho g n).symm (spatialOrtho g n d)).val = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem model_graph (d : C n) : W.graphNorm (spatialCoordinates W d) = ‖windowGraph g n d‖ :=
  ((compareWindows (presentedWindow g n) W).graph _).trans (presented_graph g n d)

theorem model_height (d : C n) : W.height (spatialCoordinates W d) = trialHeight g n d :=
  ((compareWindows (presentedWindow g n) W).height _).trans (presented_height g n d)

theorem model_phase (d : C n) (u : X n) :
    W.phaseMap (spatialCoordinates W d) (exactCoordinates W u) =
      spatialCoordinates W (trialPhaseOperator g n d u) := by
  let l := compareWindows (presentedWindow g n) W
  change W.phaseMap (l.spatial (spatialOrtho g n d)) (l.exactModes (exactOrtho g n u)) = l.spatial _
  refine (l.phase (spatialOrtho g n d) (exactOrtho g n u)).trans ?_
  apply congrArg (compareWindows (presentedWindow g n) W).spatial
  change spatialOrtho g n (trialPhaseOperator g n ((spatialOrtho g n).symm (spatialOrtho g n d))
    ((exactOrtho g n).symm (exactOrtho g n u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  rfl

variable {h : OneForm I (M := M)} {F : Finset ℚ} {L η A U κ D B : ℝ} {K : Wall A U κ}
  (P : Model g h F L η K D B n)

def modelTransition (K : Wall A U κ) : Transition A U κ :=
  ⟨K.outer,K.outer_gt,K.profile,K.smooth,K.inner_value,K.outer_value,K.range,K.slope,K.curvature⟩

def modelCoordinates : Lifted (C n) ≃L[ℝ] P.family.Space :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (C n)).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (spatialCoordinates P.window).toContinuousLinearEquiv)).trans
    P.coord.symm

local notation "e" => modelCoordinates P
local notation "j" => spatialCoordinates P.window
local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "p" => modelTransition K

theorem coord_native (x : Lifted (C n)) : P.coord (e x) = (x.fst,j x.snd) :=
  P.coord.apply_symm_apply _

def modelCorrection : C n → ℝ := fun d => P.morse (j d)

theorem modelCorrection_smooth : ContDiff ℝ ∞ (modelCorrection P) :=
  P.morse_smooth.comp (j).toContinuousLinearEquiv.contDiff

theorem model_block (x : Lifted (C n)) : e x ∈ P.family.block ↔
    x ∈ graphBlock g n B (K.outer+D) := by
  rw [P.block,coord_native]
  change _ ↔ ‖windowGraph g n x.snd‖ ≤ B ∧ trialHeight g n x.snd ≤ K.outer+D ∧ _
  rw [model_graph,model_height]
  rfl

theorem model_base (i : unitInterval) (x : Lifted (C n)) :
    P.family.base i (e x) = wallBase g h rs n p (modelCorrection P) i x := by
  rw [P.base,coord_native]
  dsimp only
  rw [model_field,model_height,← galerkin_base]
  change _ = familyAction g h n _ x.snd + modelCorrection P x.snd + sampleOffset g h rs i +
    K.potential x.fst (trialHeight g n x.snd)
  unfold modelCorrection
  ring

theorem model_penalty_height (x : Lifted (C n)) :
    P.family.height (e x) = wallHeight g η n x := by
  rw [P.height,coord_native]
  exact congrArg (η * ·) (model_height P.window x.snd)

theorem model_action (i : Parameter) (x : Lifted (C n)) :
    P.family.action L i (e x) = FlowCoordinates.action
      (wallBase g h rs n p (modelCorrection P)) (wallHeight g η n) L i x := by
  simp only [Family.action,Family.penalty,model_base,model_penalty_height,FlowCoordinates.action]

theorem model_rotate (z : ℂ) (hz : ‖z‖ = 1) (x : Lifted (C n)) :
    rotate z (e x) = e (liftCircle (trialCircle g n z (unit_star hz)) x) := by
  obtain ⟨s,body⟩ := P.coord_rotate z hz (e x)
  rw [coord_native P x] at s body
  apply P.coord.injective
  rw [coord_native]
  apply Prod.ext
  · exact s
  have inj : Function.Injective P.window.field := by
    intro v w hv
    apply ext_inner_right ℝ
    intro u
    rw [P.window.field_metric v,P.window.field_metric w,hv]
  apply inj
  funext y
  change P.window.field _ y = P.window.field (j (trialCircle g n z (unit_star hz) x.snd)) y
  rw [body,model_field,model_field]
  change _ = field g (spinRotation g z x.snd.val) y
  rw [spinRotation_field,no_scalar g ((mem_spatialSpace ..).mp x.snd.property).2.1]

theorem modelCorrection_invariant (z : ℂ) (hz : ‖z‖ = 1) (d : C n) :
    modelCorrection P (trialRotation g n z d) = modelCorrection P d := by
  let x : Lifted (C n) := WithLp.toLp 2 (0,d)
  have hi := P.morse_invariant z hz (e x)
  rw [model_rotate P z hz x,coord_native,coord_native] at hi
  exact hi

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
