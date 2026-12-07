-- Adapted from this LOT tree, o074/x0186 at 7b8c284, ModelFlow.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ModelEquation
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SolutionComparison
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CompareFamilies

/-! Compare a presented ramp with the native capped ramp on surviving intervals. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FiniteMorseApproximation Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Lib.CoulombGalerkin (Wall Model)
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
open CappedProfile MorseIndex HarmonicWall RegularizedFlow Set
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
local notation "m" => modelCorrection P
local notation "drv" => CappedProfile.coefficients rs L η
local notation "vf" => HarmonicWall.field p (trialPhaseOperator g n) (correctedGradient g h n m)
  (trialHeight g n) (harmonicGradient g n)

def modelVector (i k : Parameter) (z : ℝ × Lifted (C n)) : Lifted (C n) :=
  vf (blend (drv i) (drv k) z.1,z.2)

theorem smooth_modelVector (i k : Parameter) : ContDiff ℝ ∞ (modelVector P i k) :=
  (smooth_field p _ (smooth_correctedGradient g h n m (modelCorrection_smooth P))
    (smooth_trialHeight g n) (smooth_harmonic g n)).comp
      (((blend_smooth (drv i) (drv k)).comp contDiff_fst).prodMk contDiff_snd)

theorem smooth_modelPath_field (i k : Parameter) :
    ContDiff ℝ ∞ (fun z : ℝ × Lifted (C n) => P.cap (e z.2) • modelVector P i k z) :=
  (P.cap_smooth.comp ((e).contDiff.comp contDiff_snd)).smul (smooth_modelVector P i k)

theorem modelVector_rotates (i k : Parameter) (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) (y : Lifted (C n)) :
    let T := liftCircle (trialCircle g n z (unit_star hz))
    modelVector P i k (t,T y) = T (modelVector P i k (t,y)) := by
  intro T
  let J := trialCircle g n z (unit_star hz)
  have mg (v : C n) : ∇ m (J v) = J (∇ m v) :=
    invariant_gradient J ((modelCorrection_smooth P).differentiable (by simp))
      (modelCorrection_invariant P z hz) v
  have cg (q : Driver) (v : C n) :
      correctedGradient g h n m (q,J v) = J (correctedGradient g h n m (q,v)) := by
    unfold correctedGradient
    rw [show familyGradient g h n (q,J v) = _ from familyGradient_rotate g h n z (unit_star hz) q v,
      mg,map_add]
  have hR := norm_nonneg y
  have eqn := lifted_field_equivariant p J (trialPhaseOperator g n) (correctedGradient g h n m)
    (trialHeight g n) (harmonicGradient g n) (trialPhaseOperator_rotate g n z (unit_star hz))
    cg (trialHeight_rotate g n z (unit_star hz)) (harmonicGradient_rotate g n z (unit_star hz))
    hR (blend (drv i) (drv k) t) y
  change cutoff ‖y‖ hR (T y) • modelVector P i k (t,T y) =
    T (cutoff ‖y‖ hR y • modelVector P i k (t,y)) at eqn
  rwa [cutoff_one hR (T.norm_map y).le,cutoff_one hR le_rfl,one_smul,one_smul] at eqn

set_option maxHeartbeats 600000 in
theorem model_equivariant (i k : Parameter) (s t : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (x : P.family.Space) :
    (P.family.ramps.ramp i k).evolve () s t (rotate z x) =
      rotate z ((P.family.ramps.ramp i k).evolve () s t x) := by
  let T := liftCircle (trialCircle g n z (unit_star hz))
  let f := modelPath P i k s (rotate z x)
  let y := modelPath P i k s x
  have hrot (v : Lifted (C n)) : e (T v) = rotate z (e v) := (model_rotate P z hz v).symm
  have eqn : f = fun u => T (y u) := by
    apply eq_of_smooth_ode (smooth_modelPath_field P i k) (s := s)
    · change modelPath _ _ _ _ _ _ = T (modelPath _ _ _ _ _ _)
      rw [modelPath_start,modelPath_start]
      apply (e).injective
      rw [(e).apply_symm_apply,hrot,(e).apply_symm_apply]
    · exact modelPath_derivative P i k s (rotate z x)
    · intro u
      apply (T.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt u (modelPath_derivative P i k s x u)).congr_deriv
      change T (P.cap (e (y u)) • modelVector P i k (u,y u)) =
        P.cap (e (T (y u))) • modelVector P i k (u,T (y u))
      rw [map_smul,hrot,P.cap_invariant z hz,modelVector_rotates P i k z hz]
  have eqAt := congrArg (fun v => e v) (congrFun eqn t)
  change e ((e).symm _) = e (T ((e).symm _)) at eqAt
  rwa [(e).apply_symm_apply,hrot,(e).apply_symm_apply] at eqAt

theorem graphCap_nonneg (B : ℝ) : 0 ≤ |B|+2 := by positivity
local notation "N" => graphBlock g n B (K.outer+D)
local notation "WF" => wallFamily g h rs L η n p m (modelCorrection_smooth P) (graphCap_nonneg B)

set_option maxHeartbeats 600000 in
theorem model_compare_interval (i k : Parameter) (a b s : ℝ) (hs : s ∈ Icc a b) (x : P.family.Space) :
    let f := modelPath P i k s x
    let y := fun t => ((WF).ramps.ramp i k).evolve () s t ((e).symm x)
    ((∀ t ∈ Icc a b, f t ∈ N) ∨ (∀ t ∈ Icc a b, y t ∈ N)) → EqOn f y (Icc a b) := by
  intro f y stay
  let cap := cutoff (V := Lifted (C n)) (|B|+2) (graphCap_nonneg B)
  have df (t : ℝ) : HasDerivAt f (P.cap (e (f t)) • modelVector P i k (t,f t)) t :=
    modelPath_derivative P i k s x t
  have dy (t : ℝ) : HasDerivAt y (cap (y t) • modelVector P i k (t,y t)) t :=
    (WF).derivative i k s ((e).symm x) t
  have start : f s = y s := (modelPath_start P i k s x).trans (((WF).ramps.ramp i k).refl () s _).symm
  have caps (w : Lifted (C n)) (hw : w ∈ N) : P.cap (e w) = cap w :=
    (P.cap_block _ ((model_block P w).mpr hw)).trans
      (cutoff_one (graphCap_nonneg B) (graphBlock_bound g n hw)).symm
  rcases stay with hf | hy
  · apply eqOn_of_smooth_ode (((smooth_cutoff (V := Lifted (C n)) (graphCap_nonneg B)).comp
      contDiff_snd).smul (smooth_modelVector P i k)) hs start _ (fun t _ => dy t)
    intro t ht
    exact (df t).congr_deriv (congrArg (· • modelVector P i k (t,f t)) (caps _ (hf t ht)))
  · apply eqOn_of_smooth_ode (smooth_modelPath_field P i k) hs start (fun t _ => df t)
    intro t ht
    exact (dy t).congr_deriv (congrArg (· • modelVector P i k (t,y t)) (caps _ (hy t ht)).symm)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
