-- Adapted from this LOT tree, o070/x0171 at 03f854d, GalerkinModel.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinModelEquation

/-! The entire physical realization of a regular marked Galerkin family. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Lib
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex InvariantMorse MeasureTheory Module Set CappedProfile HarmonicWall
open scoped Manifold ContDiff Gradient RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1200000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) {F : Finset ℚ} (hr : ∀ q : ↥F, 1 ≤ (q.val : ℝ))
  (L η : ℝ) (n : ℕ) {A R κ : ℝ} (p : Transition A R κ)
  (b : ℝ × Coeff (realModes g n) (complexModes g n)) (D B : ℝ)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "j" => spatialOrtho g n
local notation "c₀" => presentedCoordinates g n
local notation "fc" => wallCoordinates g n
local notation "W" => presentedWindow g n
local notation "capFn" => presentedCap g n B
local notation "rs" => (fun q : ↥F => ((Subtype.val q : ℚ) : ℝ))
local notation "P" => markedBlockFamily g h rs hr L η n p b B (p.outer+D)

def presentedWallBound {A R κ Γ : ℝ} (p : Transition A R κ) (hκ : κ ≤ Γ) : CoulombGalerkin.Wall A R Γ :=
  ⟨p.outer,p.outer_gt,p.k,p.smooth,p.inner_eq,p.outer_eq,p.range,
    fun t => ⟨(p.slope t).1,(p.slope t).2.trans hκ⟩,fun t => (p.curvature t).trans hκ⟩

def presentedModel {Γ : ℝ} (hκ : κ ≤ Γ) :
    CoulombGalerkin.Model g h F L η (presentedWallBound p hκ) D B n where
  window := W
  family := P
  coord := c₀
  coord_rotate := by
    intro z hz y
    obtain ⟨x,rfl⟩ := (fc).surjective y
    erw [← wallCoordinates_rotate g n z hz x,presentedCoordinates_apply,presentedCoordinates_apply]
    refine ⟨rfl,fun w => ?_⟩
    erw [presented_field_apply,presented_field_apply]
    change field g (spinRotation g z x.snd.val) w = _
    erw [spinRotation_field,no_scalar g ((mem_spatialSpace _ _ _ _).mp x.snd.property).2.1 w]
  reference := native_reference_index g n
  sample := fun _ => rfl
  morse := physicalMorse g n b ∘ (j).symm
  morse_smooth := (smooth_physicalMorse g n b).comp (j).symm.contDiff
  morse_invariant := by
    intro z hz y
    obtain ⟨x,rfl⟩ := (fc).surjective y
    erw [← wallCoordinates_rotate g n z hz x,presentedCoordinates_apply,presentedCoordinates_apply]
    change physicalMorse g n b ((j).symm (j (trialRotation g n z x.snd))) = physicalMorse g n b ((j).symm (j x.snd))
    rw [(j).symm_apply_apply,(j).symm_apply_apply]
    exact physicalMorse_rotate g n b z hz x.snd
  base := by
    intro i y
    obtain ⟨x,rfl⟩ := (fc).surjective y
    erw [presentedCoordinates_apply g n x,presented_field_apply,presented_height]
    change wallBase g h rs n p (physicalMorse g n b) i ((fc).symm (fc x)) = _
    erw [(fc).symm_apply_apply]
    simp only [wallBase,liftedAction]
    erw [← galerkin_base g h n F i x.snd]
    change _ + _ + _ + HarmonicWall.potential A _ _ = (_+_) + physicalMorse g n b ((j).symm (j x.snd)) + HarmonicWall.potential A _ _
    rw [(j).symm_apply_apply,show (presentedWallBound p hκ).profile = p.k from rfl]
    ring
  height := by
    intro y
    obtain ⟨x,rfl⟩ := (fc).surjective y
    erw [presentedCoordinates_apply g n x,presented_height]
    change η * trialHeight g n ((fc).symm (fc x)).snd = _
    erw [(fc).symm_apply_apply]
  block := by
    intro y
    obtain ⟨x,rfl⟩ := (fc).surjective y
    erw [presentedCoordinates_apply g n x,presented_height,presented_graph]
    exact (fc).injective.mem_set_image
  cap := capFn
  cap_smooth := presentedCap_smooth g n B
  cap_block := by
    rintro _ ⟨x,hx,rfl⟩
    erw [presentedCap_apply]
    exact RegularizedFlow.cutoff_one (graphCut_nonneg B) (graphBlock_bound g n hx)
  cap_invariant := presentedCap_rotate g n B
  ode := presented_ramp_ode g h rs hr L η n p b B (p.outer+D)

theorem presentedModel_small {Γ ε : ℝ} (hκ : κ ≤ Γ)
    (small : smallOnGraph g n b B ε) :
    (presentedModel g h hr L η n p b D B hκ).Small g ε := by
  intro v hv
  obtain ⟨d,rfl⟩ := (j).surjective v
  change (W).graphNorm (j d) ≤ B at hv
  rw [presented_graph] at hv
  obtain ⟨mv,mg,mh⟩ := small d hv
  change |physicalMorse g n b ((j).symm (j d))| ≤ ε ∧ ‖∇ (physicalMorse g n b ∘ (j).symm) (j d)‖ ≤ ε ∧
    ‖fderiv ℝ (∇ (physicalMorse g n b ∘ (j).symm)) (j d)‖ ≤ ε
  rw [(j).symm_apply_apply,isometric_gradient j _ ((smooth_physicalMorse g n b).differentiable (by simp)),(j).norm_map]
  exact ⟨mv,mg,(isometric_morse_derivative j _ (smooth_physicalMorse g n b) d).trans mh⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
