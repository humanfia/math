-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedFixed.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedRegularity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ReferenceParity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ReferenceValue

/-! Classification, calibration and parity of the marked fixed critical orbit
for the simultaneous invariant Morse perturbation. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Module MorseIndex InvariantMorse
open scoped Manifold ContDiff RealInnerProductSpace Topology Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "K" => trialHarmonic g
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)
local notation "R" => fun n : ℕ => (Fin (realModes g n) → ℝ)
local notation "A" => fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n)

set_option maxHeartbeats 1200000

theorem marked_critical (h : OneForm I (M := M)) (n : ℕ) (r μ : ℝ) (d : C n) :
    critical (markedAction g h n r μ) (coordinates g n d) ↔
      physicalGradient g h n (r,d) + μ • harmonicGradient g n d = 0 := by
  let e := coordinates g n
  let q := fun d : C n => physicalGradient g h n (r,d) + μ • harmonicGradient g n d
  have hg (x : C n) : HasGradientAt (fun y => physicalAction g h n (r,y) + μ*trialHeight g n y) (q x) x := by
    have values : familyAction g h n (1,r,μ) = fun y => physicalAction g h n (r,y) + μ*trialHeight g n y := by
      funext y
      simp [familyAction]
    rw [← values]
    simpa only [q,sampled_gradient] using family_gradient g h n (1,r,μ) x
  have hd := ((hg (e.symm (e d))).hasFDerivAt.comp (e d) e.symm.hasFDerivAt).fderiv
  change fderiv ℝ (markedAction g h n r μ) (e d) = (innerSL ℝ (q (e.symm (e d)))).comp e.symm.toContinuousLinearMap at hd
  rw [e.symm_apply_apply] at hd
  change fderiv ℝ (markedAction g h n r μ) (e d) = 0 ↔ q d = 0
  rw [hd]
  constructor
  · intro zero
    have val := congrArg (fun v : X n →L[ℝ] ℝ => v (e (q d))) zero
    change ⟪q d,e.symm (e (q d))⟫ = 0 at val
    rw [e.symm_apply_apply] at val
    exact inner_self_eq_zero.mp val
  · intro zero
    rw [zero,map_zero,ContinuousLinearMap.zero_comp]

def correctedMark (h : OneForm I (M := M)) (n : ℕ) (r μ : ℝ) (b : A n) (x : X n) : ℝ :=
  markedAction g h n r μ x + SimultaneousMorse.correction b x

theorem smooth_mark (h : OneForm I (M := M)) (n : ℕ) (r μ : ℝ) : ContDiff ℝ ∞ (markedAction g h n r μ) := by
  let e := (coordinates g n).symm
  have hH : ContDiff ℝ ∞ (trialHeight g n) := HarmonicPenalty.smooth_height.comp (K n).orthogonalProjectionOnto.contDiff
  exact ((smooth_physicalAction g h n).comp (contDiff_const.prodMk e.contDiff)).add
    (contDiff_const.mul (hH.comp e.contDiff))

theorem smooth_correctedMark (h : OneForm I (M := M)) (n : ℕ) (r μ : ℝ) (b : A n) :
    ContDiff ℝ ∞ (correctedMark g h n r μ b) :=
  (smooth_mark g h n r μ).add (SimultaneousMorse.smooth_correction.comp (contDiff_const.prodMk contDiff_id))

theorem fixed_marked_iff (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n) (r μ : ℝ) (hμ : 0 < μ)
    (b : A n) (u : R n) :
    critical (correctedMark g h n r μ b) (u,0) ↔ realColumn g n u = fixedCenter g hn r := by
  let d := realColumn g n u
  have he : coordinates g n d = (u,0) := realColumn_coordinates g n u
  have fixed : d ∈ connectionTrial g n := (coordinates_fixed g n d).mp (congrArg Prod.snd he)
  have sm : ContDiff ℝ ∞ (SimultaneousMorse.correction b) :=
    SimultaneousMorse.smooth_correction.comp (contDiff_const.prodMk contDiff_id)
  have eqn := ((smooth_mark g h n r μ).differentiable (by simp) (u,0)).hasFDerivAt.add
    ((sm.differentiable (by simp) (u,0)).hasFDerivAt)
  have hz := (SimultaneousMorse.fixed_data b u).2
  have der : fderiv ℝ (correctedMark g h n r μ b) (u,0) = fderiv ℝ (markedAction g h n r μ) (u,0) := by
    change fderiv ℝ (markedAction g h n r μ + SimultaneousMorse.correction b) (u,0) = _
    simpa only [hz,add_zero] using eqn.fderiv
  change fderiv ℝ (correctedMark g h n r μ b) (u,0) = 0 ↔ _
  rw [der,← he]
  exact (marked_critical g h n r μ d).trans (fixed_stationary_iff g h hn r μ hμ d fixed)

theorem correctedMark_fixed_parity (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n) (r μ : ℝ) (hμ : 0 ≤ μ)
    (b : A n) (u : R n) (center : realColumn g n u = fixedCenter g hn r) :
    ((referenceIndex g n : ℤ) - index (correctedMark g h n r μ b) (u,0)) % 2 = 0 := by
  refine reference_parity g n _ (smooth_correctedMark g h n r μ b) ?_ u μ hμ ?_
  · intro z hz x
    unfold correctedMark
    rw [marked_rotate g h n r μ z hz,SimultaneousMorse.invariant b z hz]
  · intro v
    let L := realColumn g n
    have val : (fun y : R n => correctedMark g h n r μ b (y,0)) =
        fun y => physicalAction g h n (r,L y) + μ*trialHeight g n (L y) := by
      funext y
      simp only [correctedMark,(SimultaneousMorse.fixed_data b y).1,add_zero]
      rfl
    rw [val]
    have mem (y : R n) : L y ∈ connectionTrial g n := (realColumn_range g n) ▸ L.toLinearMap.mem_range_self y
    exact (penalized_fixed_hessian g h hn r μ L mem u center v v).trans
      (congrArg (fun s : ℝ => ⟪spatialOperator g n (L v),L v⟫ + μ*s) (real_inner_self_eq_norm_sq _))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
