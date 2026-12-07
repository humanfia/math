-- Adapted from this LOT tree, o070/x0171 at deb4397, GraphBlock.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallFamilyRotation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallIsolation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ReferenceValue

/-! The compact block cut out by the reference graph norm, the harmonic
height and the extra scalar. Its raw graph bound precedes the spectral cutoff. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex HarmonicWall UniformSpace Set
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "C" => spatialSpace D (onSmooth g scalarBlock)

set_option maxHeartbeats 1000000

def windowGraph (n : ℕ) : C n →L[ℝ] GraphHilbert.Space (D).op :=
  ((GraphHilbert.testGraph (D).op).comp (C n).subtype).toContinuousLinearMap

theorem windowGraph_norm (n : ℕ) (d : C n) : ‖windowGraph g n d‖^2 = ‖d‖^2 + ‖(D).op d.val‖^2 := by
  rw [GraphHilbert.completed_norm_sq]
  change ‖GraphHilbert.inclusion (D).op (GraphHilbert.testGraph (D).op d.val)‖^2 + ‖GraphHilbert.action (D).op (GraphHilbert.testGraph (D).op d.val)‖^2 = _
  rw [GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,Completion.norm_coe,Completion.norm_coe]
  rfl

theorem windowGraph_dominates (n : ℕ) (d : C n) : ‖d‖ ≤ ‖windowGraph g n d‖ :=
  le_of_sq_le_sq (by rw [windowGraph_norm]; linarith only [sq_nonneg ‖(D).op d.val‖]) (norm_nonneg _)

theorem windowGraph_rotates (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (d : C n) :
    ‖windowGraph g n (trialCircle g n z (unit_star hz) d)‖ = ‖windowGraph g n d‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [windowGraph_norm,windowGraph_norm,(trialCircle g n z (unit_star hz)).norm_map]
  change _ + ‖(D).op (spinRotation g z d.val)‖^2 = _
  rw [reference_commutes]
  have innerEq := spinRotation_inner g z (unit_star hz) ((D).op d.val) ((D).op d.val)
  simpa only [real_inner_self_eq_norm_sq] using congrArg (fun a : ℝ => ‖d‖^2+a) innerEq

def graphRegion (n : ℕ) (radius : ℝ) : Set (Lifted (C n)) := {x | ‖windowGraph g n x.snd‖ ≤ radius}

def graphBlock (n : ℕ) (radius outer : ℝ) : Set (Lifted (C n)) :=
  block (graphRegion g n radius) (fun x => trialHeight g n x.snd) (fun x => x.fst) outer

theorem graphBlock_bound (n : ℕ) {radius outer : ℝ} {x : Lifted (C n)} (hx : x ∈ graphBlock g n radius outer) :
    ‖x‖ ≤ |radius| + 2 := by
  have hd : ‖x.snd‖ ≤ |radius| := (windowGraph_dominates g n x.snd).trans (hx.1.trans (le_abs_self radius))
  have hs : ‖x.fst‖ ≤ 2 := (abs_le.mpr hx.2.2 : |x.fst| ≤ 2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2,pow_le_pow_left₀ (norm_nonneg _) hs 2,abs_nonneg radius]

theorem graphBlock_compact (n : ℕ) (radius outer : ℝ) : IsCompact (graphBlock g n radius outer) := by
  let S := WithLp.sndL 2 ℝ ℝ (C n)
  let T := WithLp.fstL 2 ℝ ℝ (C n)
  have base : IsClosed (graphRegion g n radius) :=
    isClosed_le ((windowGraph g n).continuous.comp S.continuous).norm continuous_const
  have closed : IsClosed (graphBlock g n radius outer) := base.inter
    ((isClosed_Iic.preimage ((smooth_trialHeight g n).continuous.comp S.continuous)).inter
      (isClosed_Icc.preimage T.continuous))
  apply (isCompact_closedBall (0 : Lifted (C n)) (|radius| + 2)).of_isClosed_subset closed
  intro x hx
  simpa using graphBlock_bound g n hx

theorem graphBlock_rotate (n : ℕ) (radius outer : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (x : Lifted (C n))
    (hx : x ∈ graphBlock g n radius outer) :
    liftCircle (trialCircle g n z (unit_star hz)) x ∈ graphBlock g n radius outer := by
  refine ⟨?_,?_,hx.2.2⟩
  · change ‖windowGraph g n (trialCircle g n z (unit_star hz) x.snd)‖ ≤ radius
    rw [windowGraph_rotates g n z hz]
    exact hx.1
  · change trialHeight g n (trialCircle g n z (unit_star hz) x.snd) ≤ outer
    rw [trialHeight_rotate]
    exact hx.2.1

theorem graphRegion_inner (n : ℕ) (radius : ℝ) {x : Lifted (C n)} (hx : ‖windowGraph g n x.snd‖ < radius) :
    x ∈ interior (graphRegion g n radius) := by
  let T := WithLp.sndL 2 ℝ ℝ (C n)
  let U := {y : Lifted (C n) | ‖windowGraph g n y.snd‖ < radius}
  have op : IsOpen U := isOpen_lt ((windowGraph g n).continuous.comp T.continuous).norm continuous_const
  have sub : U ⊆ graphRegion g n radius := fun _ hy => (le_of_lt hy : _ ≤ radius)
  exact interior_maximal sub op hx

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
