-- Adapted from this LOT tree, o070/x0171 at 343d6cf, GalerkinCoordinates.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinGradient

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

/-- Split a represented state into the stabilizing scalar and the orthonormal spatial coordinates. -/
def presentedCoordinates :
    State (realModes g n+1) (complexModes g n) ≃L[ℝ] ℝ × Submission.Lib.CoulombGalerkin.Modes (finrank ℝ (C n)) :=
  (fc).symm.trans ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (C n)).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (j).toContinuousLinearEquiv))

theorem presentedCoordinates_apply (x : Lifted (C n)) :
    presentedCoordinates g n (fc x) = (x.fst,j x.snd) := by
  unfold presentedCoordinates
  rw [ContinuousLinearEquiv.trans_apply,(fc).symm_apply_apply]
  rfl

theorem presentedCoordinates_symm (s : ℝ) (v : Submission.Lib.CoulombGalerkin.Modes (finrank ℝ (C n))) :
    (presentedCoordinates g n).symm (s,v) = fc (WithLp.toLp 2 (s,(j).symm v)) := by
  apply (presentedCoordinates g n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,presentedCoordinates_apply]
  exact Prod.ext rfl ((j).apply_symm_apply v).symm

theorem presented_field_apply [ConnectedSpace M] (d : C n) :
    (presentedWindow g n).field (j d) = field g d.val := by
  change field g ((j).symm (j d)).val = _
  rw [(j).symm_apply_apply]

theorem coordinatePhase_native (d : C n)
    (u : exactSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n) :
    coordinatePhase g n (j d) (exactOrtho g n u) = j (trialPhaseOperator g n d u) := by
  change j (trialPhaseOperator g n ((j).symm (j d)) ((exactOrtho g n).symm (exactOrtho g n u))) = _
  rw [(j).symm_apply_apply,(exactOrtho g n).symm_apply_apply]

theorem coordinatePhase_adjoint (d w : C n) :
    (coordinatePhase g n (j d)).adjoint (j w) = exactOrtho g n ((trialPhaseOperator g n d).adjoint w) := by
  apply ext_inner_right ℝ
  intro z
  obtain ⟨u,rfl⟩ := (exactOrtho g n).surjective z
  rw [ContinuousLinearMap.adjoint_inner_left,coordinatePhase_native,
    (j).inner_map_map,(exactOrtho g n).inner_map_map,ContinuousLinearMap.adjoint_inner_left]

theorem coordinate_tangent (d w : C n) :
    j (tangent (trialPhaseOperator g n d) w) = j w +
      coordinatePhase g n (j d) ((coordinatePhase g n (j d)).adjoint (j w)) := by
  rw [coordinatePhase_adjoint,coordinatePhase_native,tangent,scalar,map_neg,sub_neg_eq_add,map_add]

def presentedCap (B : ℝ) : State (realModes g n+1) (complexModes g n) → ℝ :=
  RegularizedFlow.cutoff (|B|+2) (graphCut_nonneg B) ∘ (fc).symm

theorem presentedCap_apply (B : ℝ) (x : Lifted (C n)) :
    presentedCap g n B (fc x) = RegularizedFlow.cutoff (|B|+2) (graphCut_nonneg B) x := by
  simp only [presentedCap,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem presentedCap_smooth (B : ℝ) : ContDiff ℝ ∞ (presentedCap g n B) :=
  (RegularizedFlow.smooth_cutoff (graphCut_nonneg B)).comp (fc).symm.contDiff

theorem presentedCap_rotate (B : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (y : State (realModes g n+1) (complexModes g n)) :
    presentedCap g n B (rotate z y) = presentedCap g n B y := by
  obtain ⟨x,rfl⟩ := (fc).surjective y
  rw [← wallCoordinates_rotate g n z hz, presentedCap_apply,presentedCap_apply]
  unfold RegularizedFlow.cutoff
  rw [(liftCircle (trialCircle g n z (unit_star hz))).norm_map]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
